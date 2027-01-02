"""Independent Backward Weakest Precondition (WP) Verification Condition Generator
and Dual-Frontend Cross-Check Plugin (`wp-cross-check`).

Unlike `verifier.py` (which uses forward symbolic execution with path splitting),
this module computes Dijkstra-style backward weakest preconditions `wp(stmt, Q)`
directly from the AST. Sending these independently constructed SMT-LIB2 queries to
`cvc5` (with optional Alethe proof checking) eliminates the single-frontend trust gap
where both Z3 and cvc5 previously judged formulas from the same symbolic executor.
"""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path
from typing import Any, Optional

import z3

from zeta.anticheat import check_forbidden
from zeta.ast_nodes import (
    INT_BOUNDS,
    SIGNED_FIXED_INT_TYPES,
    ArrayLit,
    ArrayType,
    AssertStmt,
    AssignStmt,
    BinOp,
    BoolLit,
    CallExpr,
    CastExpr,
    EnumDecl,
    EnumLit,
    Expr,
    ExprStmt,
    FieldExpr,
    FnDecl,
    IfExpr,
    IfStmt,
    IndexExpr,
    IntLit,
    LetStmt,
    MapLit,
    MapType,
    MatchExpr,
    PrimitiveType,
    Program,
    ReturnStmt,
    SpecFnDecl,
    Stmt,
    StructDecl,
    StructLit,
    StructType,
    TypeNode,
    UnaryOp,
    VarExpr,
    WhileStmt,
    is_fixed_int_type,
)
from zeta.plugins import Budget, Finding, PluginContext, PluginOutput, _execute
from zeta.smt2 import NotPrintable, Query, digest, script
from zeta.typecheck import TypeCheckError, typecheck_program
from zeta.verifier import (
    Z3TypeRegistry,
    _abstract_mod_expr,
    _contains_mod,
    _contains_quantifier,
    _expr_type,
    eval_spec_expr,
    z3_trunc_div,
    z3_trunc_rem,
)

WP_TRIES_MS = [500, 4_000, 20_000]
_BOOT = "import sys; sys.path.insert(0, sys.argv[1]); from zeta.smt_worker import main; main()"


class WPUnsupported(Exception):
    """Raised when a construct cannot be translated by the WP generator."""


def _flatten_and(expr: z3.BoolRef) -> list[z3.BoolRef]:
    """Decompose conjunctions (including under positive `Implies`) into atomic proof obligations.

    Uses the exact logical equivalence `Implies(H, And(A, B)) <=> And(Implies(H, A), Implies(H, B))`
    so cvc5 proves each obligation cleanly without mixing unrelated quantifiers and nonlinear terms.
    """
    if z3.is_and(expr):
        out: list[z3.BoolRef] = []
        for ch in expr.children():
            out.extend(_flatten_and(ch))
        return out
    if z3.is_implies(expr):
        ant, cons = expr.arg(0), expr.arg(1)
        parts = _flatten_and(cons)
        if not parts:
            return []
        if len(parts) > 1:
            return [z3.Implies(ant, p) for p in parts]
        return [z3.Implies(ant, parts[0])]
    if z3.is_true(expr):
        return []
    return [expr]


class WPGenerator:
    """Backward Weakest Precondition (WP) verification condition generator."""

    def __init__(self, program: Program) -> None:
        self.program = program
        self.structs: dict[str, StructDecl] = {}
        self.spec_fns: dict[str, SpecFnDecl] = {}
        self.fns: dict[str, FnDecl] = {}
        self.reg: Optional[Z3TypeRegistry] = None

    def generate(self) -> list[Query]:
        if check_forbidden(self.program):
            raise WPUnsupported("Program contains forbidden constructs")
        try:
            checker = typecheck_program(self.program)
        except TypeCheckError as exc:
            raise WPUnsupported(f"Typecheck failed: {exc}") from exc

        self.structs = checker.structs
        self.enums = checker.enums
        self.spec_fns = checker.spec_fns
        self.fns = checker.fns
        self.reg = Z3TypeRegistry(self.structs, self.enums)
        self._recursive_scc: dict[str, int] = {}
        self._caller_dec: Optional[z3.ExprRef] = None

        # Reject body-less functions or unmeasured recursion cycles
        for fn in self.fns.values():
            if fn.body is None:
                raise WPUnsupported(f"Function '{fn.name}' has no implementation body")
        from zeta.verifier import Verifier as _V
        _v = _V(self.program)
        _v.load(checker, self.reg)
        rec = _v._find_fn_recursion_cycles()
        for name in rec:
            if self.fns[name].decreases is None:
                raise WPUnsupported(f"Unmeasured recursive function '{name}'")
        self._recursive_scc = dict(_v._recursive_scc)

        all_queries: list[Query] = []
        for fn in self.fns.values():
            all_queries.extend(self._fn_queries(fn))
        return all_queries

    def _fn_queries(self, fn: FnDecl) -> list[Query]:
        assert self.reg is not None and fn.body is not None

        # Allocate one symbolic variable per parameter + every local `let` in the function
        sym: dict[str, z3.ExprRef] = {}
        types: dict[str, TypeNode] = {}
        old_sym: dict[str, z3.ExprRef] = {}
        param_qf_bounds: list[z3.BoolRef] = []
        old_eqs: list[z3.BoolRef] = []
        array_axioms: list[z3.BoolRef] = []

        for p in fn.params:
            zv = self.reg.fresh_const(self.reg.fresh_name(f"wp_{p.name}"), p.type_ann)
            old_zv = self.reg.fresh_const(self.reg.fresh_name(f"wp_old_{p.name}"), p.type_ann)
            sym[p.name] = zv
            old_sym[p.name] = old_zv
            types[p.name] = p.type_ann
            old_eqs.append(old_zv == zv)
            qf_b = self.reg.type_bounds(zv, p.type_ann, include_array_quantifier=False)
            param_qf_bounds.extend(qf_b)
            full_b = self.reg.type_bounds(zv, p.type_ann, include_array_quantifier=True)
            if len(full_b) > len(qf_b):
                array_axioms.extend(full_b)

        # Collect local variable types (scoped uniquely per LetStmt AST node via fresh symbols during WP)
        self._local_syms: dict[int, z3.ExprRef] = {}
        self._array_axioms = array_axioms
        self._old_sym = old_sym
        self._current_fn = fn

        is_void = isinstance(fn.return_type, PrimitiveType) and fn.return_type.name == "void"
        ret_sym: Optional[z3.ExprRef] = None
        if not is_void:
            ret_sym = self.reg.fresh_const(self.reg.fresh_name("wp_result"), fn.return_type)

        # Build `requires` conjunction (with domain checks)
        req_domain_checks: list[z3.BoolRef] = []
        req_clauses: list[z3.BoolRef] = []
        for req in fn.requires:
            checks: list[z3.BoolRef] = []
            c = eval_spec_expr(req, sym, old_sym, types, self.reg, self.spec_fns, checks)
            if checks:
                req_domain_checks.append(z3.Implies(z3.And(*req_clauses) if req_clauses else z3.BoolVal(True), z3.And(*checks)))
            req_clauses.append(c)

        # Build `ensures` postcondition in terms of `sym` (post-state for mut params, old_sym for non-mut) and `ret_sym`
        ens_env: dict[str, z3.ExprRef] = {}
        ens_types: dict[str, TypeNode] = {}
        for p in fn.params:
            ens_env[p.name] = sym[p.name] if p.mutable else old_sym[p.name]
            ens_types[p.name] = p.type_ann
        if ret_sym is not None:
            ens_env["result"] = ret_sym
            ens_types["result"] = fn.return_type

        ens_parts: list[z3.BoolRef] = []
        prior_ens: list[z3.BoolRef] = []
        for ens in fn.ensures:
            checks = []
            e_z3 = eval_spec_expr(ens, ens_env, old_sym, ens_types, self.reg, self.spec_fns, checks)
            if checks:
                ens_parts.append(z3.Implies(z3.And(*prior_ens) if prior_ens else z3.BoolVal(True), z3.And(*checks)))
            ens_parts.append(e_z3)
            prior_ens.append(e_z3)

        ret_post = z3.And(*ens_parts) if ens_parts else z3.BoolVal(True)
        fallthrough_post = ret_post if is_void else z3.BoolVal(False)

        # Compute backward WP of the entire function body
        self._caller_dec = None
        dec_entry_checks: list[z3.BoolRef] = []
        if fn.decreases is not None:
            d_dom: list[z3.BoolRef] = []
            self._caller_dec = eval_spec_expr(fn.decreases, old_sym, old_sym, types, self.reg, self.spec_fns, d_dom)
            dec_entry_checks.extend(d_dom)
            dec_entry_checks.append(self._caller_dec >= 0)
        wp_body = self._wp_block(fn.body, fallthrough_post, ret_post, ret_sym, sym, types)
        full_goal = z3.And(*req_domain_checks, *dec_entry_checks, wp_body) if (req_domain_checks or dec_entry_checks) else wp_body

        assumptions = [*param_qf_bounds, *old_eqs, *req_clauses]
        out: list[Query] = []
        for idx, conjunct in enumerate(_flatten_and(full_goal), start=1):
            base = [*assumptions, z3.Not(conjunct)]
            scripts: list[str] = []
            if any(_contains_mod(e) for e in base) and any(_contains_quantifier(e) for e in base):
                u_mod = z3.Function(self.reg.fresh_name("wp_umod"), z3.IntSort(), z3.IntSort(), z3.IntSort())
                cache: dict[int, z3.ExprRef] = {}
                scripts.append(script([_abstract_mod_expr(e, u_mod, cache) for e in base]))
            scripts.append(script(base))
            if self._array_axioms:
                scripts.append(script([*self._array_axioms, *base]))
            out.append(
                Query(
                    fn_name=fn.name,
                    rule="wp_obligation",
                    message=f"Backward WP obligation #{idx} of '{fn.name}'",
                    line=fn.span.line,
                    col=fn.span.col,
                    scripts=tuple(scripts),
                )
            )
        return out

    # ------------------------------------------------------------------
    # Backward Weakest Precondition Rules
    # ------------------------------------------------------------------

    def _wp_block(
        self,
        stmts: list[Stmt],
        post: z3.BoolRef,
        ret_post: z3.BoolRef,
        ret_sym: Optional[z3.ExprRef],
        sym: dict[str, z3.ExprRef],
        types: dict[str, TypeNode],
    ) -> z3.BoolRef:
        assert self.reg is not None
        # Pre-register lexical `LetStmt` symbols in forward scope order so inner statements see them,
        # while strictly isolating block-local bindings from outer scopes.
        scoped_sym = dict(sym)
        scoped_types = dict(types)
        stmt_envs: list[tuple[Stmt, dict[str, z3.ExprRef], dict[str, TypeNode], Optional[z3.ExprRef]]] = []
        for s in stmts:
            if isinstance(s, LetStmt):
                vt = s.inferred_type or s.type_ann or PrimitiveType("int", s.span)
                local_sym = self.reg.fresh_const(self.reg.fresh_name(f"wp_{s.name}"), vt)
                # RHS of `let` sees the env BEFORE `s.name` is bound
                stmt_envs.append((s, dict(scoped_sym), dict(scoped_types), local_sym))
                scoped_sym[s.name] = local_sym
                scoped_types[s.name] = vt
            else:
                stmt_envs.append((s, dict(scoped_sym), dict(scoped_types), None))

        q = post
        for s, env_before, types_before, local_sym in reversed(stmt_envs):
            q = self._wp_stmt(s, q, ret_post, ret_sym, env_before, types_before, local_sym)
        return q

    def _wp_stmt(
        self,
        stmt: Stmt,
        post: z3.BoolRef,
        ret_post: z3.BoolRef,
        ret_sym: Optional[z3.ExprRef],
        sym: dict[str, z3.ExprRef],
        types: dict[str, TypeNode],
        local_sym: Optional[z3.ExprRef],
    ) -> z3.BoolRef:
        assert self.reg is not None

        if isinstance(stmt, LetStmt):
            assert local_sym is not None
            val_z3, safety, call_hyps, mut_subs = self._eval_expr(stmt.value, sym, types)
            q_sub = z3.substitute(post, (local_sym, val_z3))
            if mut_subs:
                q_sub = z3.substitute(q_sub, *mut_subs)
            body = z3.Implies(z3.And(*call_hyps), q_sub) if call_hyps else q_sub
            return z3.And(*safety, body) if safety else body

        if isinstance(stmt, AssignStmt):
            val_z3, val_safety, call_hyps, mut_subs = self._eval_expr(stmt.value, sym, types)
            root_name, updated_root, lhs_safety = self._build_lvalue_update(stmt.target, val_z3, sym, types)
            q_sub = z3.substitute(post, (sym[root_name], updated_root))
            if mut_subs:
                q_sub = z3.substitute(q_sub, *mut_subs)
            body = z3.Implies(z3.And(*call_hyps), q_sub) if call_hyps else q_sub
            all_safety = [*val_safety, *lhs_safety]
            return z3.And(*all_safety, body) if all_safety else body

        if isinstance(stmt, ReturnStmt):
            if stmt.value is None:
                return ret_post
            assert ret_sym is not None
            val_z3, safety, call_hyps, mut_subs = self._eval_expr(stmt.value, sym, types)
            q_sub = z3.substitute(ret_post, (ret_sym, val_z3))
            if mut_subs:
                q_sub = z3.substitute(q_sub, *mut_subs)
            body = z3.Implies(z3.And(*call_hyps), q_sub) if call_hyps else q_sub
            return z3.And(*safety, body) if safety else body

        if isinstance(stmt, AssertStmt):
            checks: list[z3.BoolRef] = []
            cond_z3 = eval_spec_expr(stmt.expr, sym, self._old_sym, types, self.reg, self.spec_fns, checks)
            parts: list[z3.BoolRef] = [*checks, cond_z3, z3.Implies(cond_z3, post)]
            return z3.And(*parts)

        if isinstance(stmt, ExprStmt):
            _, safety, call_hyps, mut_subs = self._eval_expr(stmt.expr, sym, types)
            q_sub = z3.substitute(post, *mut_subs) if mut_subs else post
            body = z3.Implies(z3.And(*call_hyps), q_sub) if call_hyps else q_sub
            return z3.And(*safety, body) if safety else body

        if isinstance(stmt, IfStmt):
            cond_z3, cond_safety, call_hyps, mut_subs = self._eval_expr(stmt.cond, sym, types)
            # Linear-size WP (Flanagan-Saxe style): when neither branch returns/loops/calls, summarize both
            # branches symbolically into single `If(cond, then_v, else_v)` updates so `post` is substituted ONCE.
            then_sl = self._straight_line_effect(stmt.then_block, sym, types)
            else_sl = self._straight_line_effect(stmt.else_block, sym, types) if stmt.else_block else ({}, [])
            if then_sl is not None and else_sl is not None:
                t_eff, t_safe = then_sl
                e_eff, e_safe = else_sl
                all_mod = sorted(set(t_eff) | set(e_eff))
                merged_subs = [
                    (sym[v], z3.If(cond_z3, t_eff.get(v, sym[v]), e_eff.get(v, sym[v])))
                    for v in all_mod
                ]
                q_after = z3.substitute(post, *merged_subs) if merged_subs else post
                branch_safe: list[z3.BoolRef] = []
                if t_safe:
                    branch_safe.append(z3.Implies(cond_z3, z3.And(*t_safe)))
                if e_safe:
                    branch_safe.append(z3.Implies(z3.Not(cond_z3), z3.And(*e_safe)))
                branch = z3.And(*branch_safe, q_after) if branch_safe else q_after
            else:
                wp_then = self._wp_block(stmt.then_block, post, ret_post, ret_sym, sym, types)
                wp_else = self._wp_block(stmt.else_block, post, ret_post, ret_sym, sym, types) if stmt.else_block else post
                branch = z3.And(z3.Implies(cond_z3, wp_then), z3.Implies(z3.Not(cond_z3), wp_else))
            if mut_subs:
                branch = z3.substitute(branch, *mut_subs)
            body = z3.Implies(z3.And(*call_hyps), branch) if call_hyps else branch
            return z3.And(*cond_safety, body) if cond_safety else body

        if isinstance(stmt, WhileStmt):
            return self._wp_while(stmt, post, ret_post, ret_sym, sym, types)

        raise WPUnsupported(f"Unsupported statement in WP: {type(stmt).__name__}")

    def _straight_line_effect(
        self,
        stmts: list[Stmt],
        sym: dict[str, z3.ExprRef],
        types: dict[str, TypeNode],
    ) -> Optional[tuple[dict[str, z3.ExprRef], list[z3.BoolRef]]]:
        """Summarize a straight-line block (no return/while/assert/call-hyps) as `{outer_var: new_z3_val}` + safety checks."""
        cur_env = dict(sym)
        cur_types = dict(types)
        modified: set[str] = set()
        safety: list[z3.BoolRef] = []
        outer_keys = set(sym)

        for s in stmts:
            if isinstance(s, LetStmt):
                val, sf, hyps, msubs = self._eval_expr(s.value, cur_env, cur_types)
                if hyps or msubs:
                    return None
                safety.extend(sf)
                vt = s.inferred_type or s.type_ann or PrimitiveType("int", s.span)
                cur_env[s.name] = val
                cur_types[s.name] = vt
            elif isinstance(s, AssignStmt):
                val, sf, hyps, msubs = self._eval_expr(s.value, cur_env, cur_types)
                if hyps or msubs:
                    return None
                root, updated, lhs_sf = self._build_lvalue_update(s.target, val, cur_env, cur_types)
                safety.extend(sf)
                safety.extend(lhs_sf)
                cur_env[root] = updated
                if root in outer_keys:
                    modified.add(root)
            elif isinstance(s, IfStmt):
                c, csf, chyps, csubs = self._eval_expr(s.cond, cur_env, cur_types)
                if chyps or csubs:
                    return None
                te = self._straight_line_effect(s.then_block, cur_env, cur_types)
                ee = self._straight_line_effect(s.else_block, cur_env, cur_types) if s.else_block else ({}, [])
                if te is None or ee is None:
                    return None
                safety.extend(csf)
                if te[1]:
                    safety.append(z3.Implies(c, z3.And(*te[1])))
                if ee[1]:
                    safety.append(z3.Implies(z3.Not(c), z3.And(*ee[1])))
                for v in set(te[0]) | set(ee[0]):
                    cur_env[v] = z3.If(c, te[0].get(v, cur_env[v]), ee[0].get(v, cur_env[v]))
                    if v in outer_keys:
                        modified.add(v)
            else:
                return None

        return {v: cur_env[v] for v in modified}, safety

    def _collect_mod_vars(self, stmts: list[Stmt], out: set[str]) -> None:
        for s in stmts:
            if isinstance(s, AssignStmt):
                root = self._root_var(s.target)
                if root is not None:
                    out.add(root)
                self._collect_mut_calls(s.value, out)
            elif isinstance(s, IfStmt):
                self._collect_mut_calls(s.cond, out)
                self._collect_mod_vars(s.then_block, out)
                if s.else_block:
                    self._collect_mod_vars(s.else_block, out)
            elif isinstance(s, WhileStmt):
                self._collect_mut_calls(s.cond, out)
                self._collect_mod_vars(s.body, out)
            elif isinstance(s, LetStmt):
                self._collect_mut_calls(s.value, out)
            elif isinstance(s, ExprStmt):
                self._collect_mut_calls(s.expr, out)
            elif isinstance(s, ReturnStmt) and s.value is not None:
                self._collect_mut_calls(s.value, out)

    def _collect_mut_calls(self, expr: Expr, out: set[str]) -> None:
        if isinstance(expr, CallExpr) and expr.callee in self.fns:
            callee = self.fns[expr.callee]
            for arg, param in zip(expr.args, callee.params):
                if param.mutable and isinstance(arg, VarExpr):
                    out.add(arg.name)
            for a in expr.args:
                self._collect_mut_calls(a, out)
        elif isinstance(expr, BinOp):
            self._collect_mut_calls(expr.left, out)
            self._collect_mut_calls(expr.right, out)
        elif isinstance(expr, UnaryOp):
            self._collect_mut_calls(expr.operand, out)

    def _root_var(self, target: Expr) -> Optional[str]:
        if isinstance(target, VarExpr):
            return target.name
        if isinstance(target, (IndexExpr, FieldExpr)):
            return self._root_var(target.target)
        return None

    def _wp_while(
        self,
        stmt: WhileStmt,
        post: z3.BoolRef,
        ret_post: z3.BoolRef,
        ret_sym: Optional[z3.ExprRef],
        sym: dict[str, z3.ExprRef],
        types: dict[str, TypeNode],
    ) -> z3.BoolRef:
        assert self.reg is not None
        if stmt.decreases is None:
            return z3.BoolVal(False)

        mod_vars: set[str] = set()
        self._collect_mod_vars(stmt.body, mod_vars)
        mod_vars = {v for v in mod_vars if v in sym}

        def eval_invs(env: dict[str, z3.ExprRef]) -> tuple[list[z3.BoolRef], list[z3.BoolRef]]:
            invs: list[z3.BoolRef] = []
            dom_checks: list[z3.BoolRef] = []
            for inv in stmt.invariants:
                checks: list[z3.BoolRef] = []
                iz = eval_spec_expr(inv, env, self._old_sym, types, self.reg, self.spec_fns, checks)
                if checks:
                    dom_checks.append(z3.Implies(z3.And(*invs) if invs else z3.BoolVal(True), z3.And(*checks)))
                invs.append(iz)
            return invs, dom_checks

        # 1. Entry: invariant + invariant domain checks must hold in current `sym`
        entry_invs, entry_dom = eval_invs(sym)

        # 2. Arbitrary iteration state: havoc modified variables to fresh Skolem symbols
        iter_sym = dict(sym)
        iter_bounds: list[z3.BoolRef] = []
        iter_subs: list[tuple[z3.ExprRef, z3.ExprRef]] = []
        for v in sorted(mod_vars):
            fv = self.reg.fresh_const(self.reg.fresh_name(f"wp_loop_{v}"), types[v])
            iter_sym[v] = fv
            iter_subs.append((sym[v], fv))
            qf_b = self.reg.type_bounds(fv, types[v], include_array_quantifier=False)
            iter_bounds.extend(qf_b)
            full_b = self.reg.type_bounds(fv, types[v], include_array_quantifier=True)
            if len(full_b) > len(qf_b):
                self._array_axioms.extend(full_b)

        iter_invs, iter_dom = eval_invs(iter_sym)
        cond_iter, cond_safety, cond_hyps, _ = self._eval_expr(stmt.cond, iter_sym, types)
        dec_checks: list[z3.BoolRef] = []
        dec_before = eval_spec_expr(stmt.decreases, iter_sym, self._old_sym, types, self.reg, self.spec_fns, dec_checks)
        d_start = z3.Int(self.reg.fresh_name("wp_dstart"))

        # Desired postcondition at end of loop body: invariants hold AND decreases < d_start
        dec_after_checks: list[z3.BoolRef] = []
        dec_after = eval_spec_expr(stmt.decreases, iter_sym, self._old_sym, types, self.reg, self.spec_fns, dec_after_checks)
        body_post = z3.And(*iter_dom, *iter_invs, *dec_after_checks, dec_after < d_start)
        ret_post_iter = z3.substitute(ret_post, *iter_subs) if iter_subs else ret_post
        wp_body = self._wp_block(stmt.body, body_post, ret_post_iter, ret_sym, iter_sym, types)

        # Condition safety must hold under invariant alone; body + decreases >= 0 hold under invariant && cond
        iter_cond_safe_vc = z3.Implies(
            z3.And(*iter_bounds, *iter_invs),
            z3.And(*cond_safety) if cond_safety else z3.BoolVal(True),
        )
        iter_step_vc = z3.Implies(
            z3.And(*iter_bounds, *iter_invs, *cond_hyps, cond_iter, d_start == dec_before),
            z3.And(*dec_checks, dec_before >= 0, wp_body),
        )

        # 3. Post-loop exit state: havoc modified variables to distinct fresh Skolem symbols
        exit_sym = dict(sym)
        exit_bounds: list[z3.BoolRef] = []
        exit_subs: list[tuple[z3.ExprRef, z3.ExprRef]] = []
        for v in sorted(mod_vars):
            ev = self.reg.fresh_const(self.reg.fresh_name(f"wp_exit_{v}"), types[v])
            exit_sym[v] = ev
            exit_subs.append((sym[v], ev))
            qf_b = self.reg.type_bounds(ev, types[v], include_array_quantifier=False)
            exit_bounds.extend(qf_b)
            full_b = self.reg.type_bounds(ev, types[v], include_array_quantifier=True)
            if len(full_b) > len(qf_b):
                self._array_axioms.extend(full_b)

        exit_invs, _ = eval_invs(exit_sym)
        cond_exit, _, _, _ = self._eval_expr(stmt.cond, exit_sym, types)
        post_exit = z3.substitute(post, *exit_subs) if exit_subs else post
        exit_vc = z3.Implies(z3.And(*exit_bounds, *exit_invs, z3.Not(cond_exit)), post_exit)

        return z3.And(*entry_dom, *entry_invs, iter_cond_safe_vc, iter_step_vc, exit_vc)

    def _build_lvalue_update(
        self,
        target: Expr,
        new_val: z3.ExprRef,
        sym: dict[str, z3.ExprRef],
        types: dict[str, TypeNode],
    ) -> tuple[str, z3.ExprRef, list[z3.BoolRef]]:
        assert self.reg is not None
        if isinstance(target, VarExpr):
            return target.name, new_val, []
        if isinstance(target, IndexExpr):
            arr_val, arr_safe, _, _ = self._eval_expr(target.target, sym, types)
            idx_val, idx_safe, _, _ = self._eval_expr(target.index, sym, types)
            target_t = _expr_type(target.target, types, self.structs, self.spec_fns)
            if isinstance(target_t, MapType):
                minfo = self.reg.map_sort_info(target_t)
                updated_map = minfo.ctor(
                    z3.Store(minfo.data_acc(arr_val), idx_val, new_val),
                    z3.Store(minfo.present_acc(arr_val), idx_val, z3.BoolVal(True)),
                )
                root, root_val, up_safe = self._build_lvalue_update(target.target, updated_map, sym, types)
                return root, root_val, [*arr_safe, *idx_safe, *up_safe]
            assert isinstance(target_t, ArrayType)
            info = self.reg.array_sort_info(target_t)
            arr_len = info.len_acc(arr_val)
            bounds_ok = z3.And(idx_val >= 0, idx_val < arr_len)
            updated_arr = info.ctor(z3.Store(info.data_acc(arr_val), idx_val, new_val), arr_len)
            root, root_val, up_safe = self._build_lvalue_update(target.target, updated_arr, sym, types)
            return root, root_val, [*arr_safe, *idx_safe, bounds_ok, *up_safe]
        if isinstance(target, FieldExpr):
            obj_val, obj_safe, _, _ = self._eval_expr(target.target, sym, types)
            obj_t = _expr_type(target.target, types, self.structs, self.spec_fns)
            assert isinstance(obj_t, StructType)
            sinfo = self.reg.struct_sort_info(obj_t.name)
            updated_obj = sinfo.ctor(
                *[new_val if f.name == target.field else sinfo.accessors[f.name](obj_val) for f in sinfo.decl.fields]
            )
            root, root_val, up_safe = self._build_lvalue_update(target.target, updated_obj, sym, types)
            return root, root_val, [*obj_safe, *up_safe]
        raise WPUnsupported(f"Unsupported lvalue: {target!r}")

    def _eval_expr(
        self,
        expr: Expr,
        sym: dict[str, z3.ExprRef],
        types: dict[str, TypeNode],
    ) -> tuple[z3.ExprRef, list[z3.BoolRef], list[z3.BoolRef], list[tuple[z3.ExprRef, z3.ExprRef]]]:
        """Return (z3_val, safety_obligations, callee_hypotheses, mut_var_substitutions)."""
        assert self.reg is not None

        if isinstance(expr, IntLit):
            return z3.IntVal(expr.value), [], [], []
        if isinstance(expr, BoolLit):
            return z3.BoolVal(expr.value), [], [], []
        if isinstance(expr, VarExpr):
            return sym[expr.name], [], [], []

        if isinstance(expr, CastExpr):
            v, safe, hyps, subs = self._eval_expr(expr.expr, sym, types)
            if is_fixed_int_type(expr.target_type):
                assert isinstance(expr.target_type, PrimitiveType)
                lo, hi = INT_BOUNDS[expr.target_type.name]
                safe = [*safe, z3.And(v >= lo, v <= hi)]
            return v, safe, hyps, subs

        if isinstance(expr, UnaryOp):
            v, safe, hyps, subs = self._eval_expr(expr.operand, sym, types)
            if expr.op == "!":
                return z3.Not(v), safe, hyps, subs
            if expr.op == "-":
                res = -v
                t = expr.inferred_type
                if t is not None and is_fixed_int_type(t):
                    assert isinstance(t, PrimitiveType)
                    lo, hi = INT_BOUNDS[t.name]
                    safe = [*safe, z3.And(res >= lo, res <= hi)]
                return res, safe, hyps, subs
            raise WPUnsupported(f"Unknown unary op: {expr.op}")

        if isinstance(expr, BinOp):
            op = expr.op
            if op == "&&":
                l, ls, lh, lsub = self._eval_expr(expr.left, sym, types)
                r, rs, rh, rsub = self._eval_expr(expr.right, sym, types)
                safe = [*ls, *([z3.Implies(l, z3.And(*rs))] if rs else [])]
                hyps = [*lh, *([z3.Implies(l, z3.And(*rh))] if rh else [])]
                return z3.And(l, r), safe, hyps, [*lsub, *rsub]
            if op == "||":
                l, ls, lh, lsub = self._eval_expr(expr.left, sym, types)
                r, rs, rh, rsub = self._eval_expr(expr.right, sym, types)
                safe = [*ls, *([z3.Implies(z3.Not(l), z3.And(*rs))] if rs else [])]
                hyps = [*lh, *([z3.Implies(z3.Not(l), z3.And(*rh))] if rh else [])]
                return z3.Or(l, r), safe, hyps, [*lsub, *rsub]

            l, ls, lh, lsub = self._eval_expr(expr.left, sym, types)
            r, rs, rh, rsub = self._eval_expr(expr.right, sym, types)
            safe = [*ls, *rs]
            hyps = [*lh, *rh]
            subs = [*lsub, *rsub]

            if op in ("+", "-", "*"):
                res = l + r if op == "+" else (l - r if op == "-" else l * r)
                t = expr.inferred_type
                if t is not None and is_fixed_int_type(t):
                    assert isinstance(t, PrimitiveType)
                    lo, hi = INT_BOUNDS[t.name]
                    safe.append(z3.And(res >= lo, res <= hi))
                return res, safe, hyps, subs

            if op in ("/", "%"):
                safe.append(r != 0)
                t = expr.inferred_type
                signed = isinstance(t, PrimitiveType) and t.name in SIGNED_FIXED_INT_TYPES
                if signed:
                    assert isinstance(t, PrimitiveType)
                    lo, _ = INT_BOUNDS[t.name]
                    safe.append(z3.Implies(r != 0, z3.Not(z3.And(l == lo, r == -1))))
                val = z3_trunc_div(l, r, True) if op == "/" else z3_trunc_rem(l, r, True)
                return val, safe, hyps, subs

            cmp_map = {
                "==": lambda a, b: a == b,
                "!=": lambda a, b: a != b,
                "<": lambda a, b: a < b,
                "<=": lambda a, b: a <= b,
                ">": lambda a, b: a > b,
                ">=": lambda a, b: a >= b,
            }
            if op in cmp_map:
                return cmp_map[op](l, r), safe, hyps, subs
            raise WPUnsupported(f"Unknown binary op: {op}")

        if isinstance(expr, IndexExpr):
            arr_val, asafe, ahyps, asub = self._eval_expr(expr.target, sym, types)
            idx_val, isafe, ihyps, isub = self._eval_expr(expr.index, sym, types)
            target_t = _expr_type(expr.target, types, self.structs, self.spec_fns)
            if isinstance(target_t, MapType):
                minfo = self.reg.map_sort_info(target_t)
                pres = z3.Select(minfo.present_acc(arr_val), idx_val)
                val_e = z3.Select(minfo.data_acc(arr_val), idx_val)
                hyps = [*ahyps, *ihyps]
                vb = self.reg.type_bounds(val_e, target_t.val, include_array_quantifier=False)
                if vb:
                    hyps.append(z3.Implies(pres, z3.And(*vb)))
                return val_e, [*asafe, *isafe, pres], hyps, [*asub, *isub]
            assert isinstance(target_t, ArrayType)
            info = self.reg.array_sort_info(target_t)
            arr_len = info.len_acc(arr_val)
            bounds_ok = z3.And(idx_val >= 0, idx_val < arr_len)
            elem = z3.Select(info.data_acc(arr_val), idx_val)
            hyps = [*ahyps, *ihyps]
            eb = self.reg.type_bounds(elem, target_t.elem, include_array_quantifier=False)
            if eb:
                hyps.append(z3.Implies(bounds_ok, z3.And(*eb)))
            return elem, [*asafe, *isafe, bounds_ok], hyps, [*asub, *isub]

        if isinstance(expr, EnumLit):
            return self.reg.enum_sort_info(expr.enum_name).ctors[expr.variant], [], [], []

        if isinstance(expr, MapLit):
            mt = expr.inferred_type
            assert isinstance(mt, MapType)
            minfo = self.reg.map_sort_info(mt)
            data = z3.K(minfo.key_sort, self.reg.default_value(mt.val))
            pres = z3.K(minfo.key_sort, z3.BoolVal(False))
            safe, hyps, subs = [], [], []
            for k_e, v_e in expr.entries:
                kv, ks, kh, ku = self._eval_expr(k_e, sym, types)
                vv, vs, vh, vu = self._eval_expr(v_e, sym, types)
                data = z3.Store(data, kv, vv)
                pres = z3.Store(pres, kv, z3.BoolVal(True))
                safe.extend([*ks, *vs])
                hyps.extend([*kh, *vh])
                subs.extend([*ku, *vu])
            return minfo.ctor(data, pres), safe, hyps, subs

        if isinstance(expr, MatchExpr):
            scrut, ssafe, shyps, ssub = self._eval_expr(expr.scrutinee, sym, types)
            arm_conds: list[z3.BoolRef] = []
            prior_miss: list[z3.BoolRef] = []
            arm_vals: list[z3.ExprRef] = []
            safe = list(ssafe)
            hyps = list(shyps)
            subs = list(ssub)
            for arm in expr.arms:
                bv, bs, bh, bu = self._eval_expr(arm.body, sym, types)
                if arm.pattern is None:
                    guard = z3.And(*prior_miss) if prior_miss else z3.BoolVal(True)
                    arm_conds.append(z3.BoolVal(True))
                else:
                    ctor = self.reg.enum_sort_info(arm.pattern[0]).ctors[arm.pattern[1]]
                    hit = scrut == ctor
                    guard = z3.And(*prior_miss, hit) if prior_miss else hit
                    arm_conds.append(hit)
                    prior_miss.append(z3.Not(hit))
                if bs:
                    safe.append(z3.Implies(guard, z3.And(*bs)))
                if bh:
                    hyps.append(z3.Implies(guard, z3.And(*bh)))
                subs.extend(bu)
                arm_vals.append(bv)
            res_expr = arm_vals[-1]
            for cond_a, val_a in zip(reversed(arm_conds[:-1]), reversed(arm_vals[:-1])):
                res_expr = z3.If(cond_a, val_a, res_expr)
            return res_expr, safe, hyps, subs

        if isinstance(expr, FieldExpr):
            obj_val, osafe, ohyps, osub = self._eval_expr(expr.target, sym, types)
            obj_t = _expr_type(expr.target, types, self.structs, self.spec_fns)
            assert isinstance(obj_t, StructType)
            sinfo = self.reg.struct_sort_info(obj_t.name)
            return sinfo.accessors[expr.field](obj_val), osafe, ohyps, osub

        if isinstance(expr, StructLit):
            sinfo = self.reg.struct_sort_info(expr.struct_name)
            fmap: dict[str, z3.ExprRef] = {}
            safe: list[z3.BoolRef] = []
            hyps: list[z3.BoolRef] = []
            subs: list[tuple[z3.ExprRef, z3.ExprRef]] = []
            for fname, fval in expr.fields:
                v, s, h, u = self._eval_expr(fval, sym, types)
                fmap[fname] = v
                safe.extend(s)
                hyps.extend(h)
                subs.extend(u)
            return sinfo.ctor(*[fmap[f.name] for f in sinfo.decl.fields]), safe, hyps, subs

        if isinstance(expr, ArrayLit):
            at = expr.inferred_type
            assert isinstance(at, ArrayType)
            info = self.reg.array_sort_info(at)
            data = z3.K(z3.IntSort(), self.reg.default_value(at.elem))
            safe, hyps, subs = [], [], []
            for i, el in enumerate(expr.elements):
                v, s, h, u = self._eval_expr(el, sym, types)
                data = z3.Store(data, z3.IntVal(i), v)
                safe.extend(s)
                hyps.extend(h)
                subs.extend(u)
            return info.ctor(data, z3.IntVal(len(expr.elements))), safe, hyps, subs

        if isinstance(expr, IfExpr):
            c, cs, ch, csub = self._eval_expr(expr.cond, sym, types)
            t, ts, th, tsub = self._eval_expr(expr.then_expr, sym, types)
            e, es, eh, esub = self._eval_expr(expr.else_expr, sym, types)
            safe = [*cs, *([z3.Implies(c, z3.And(*ts))] if ts else []), *([z3.Implies(z3.Not(c), z3.And(*es))] if es else [])]
            hyps = [*ch, *([z3.Implies(c, z3.And(*th))] if th else []), *([z3.Implies(z3.Not(c), z3.And(*eh))] if eh else [])]
            return z3.If(c, t, e), safe, hyps, [*csub, *tsub, *esub]

        if isinstance(expr, CallExpr):
            if expr.callee == "len":
                arr_val, asafe, ahyps, asub = self._eval_expr(expr.args[0], sym, types)
                arr_t = _expr_type(expr.args[0], types, self.structs, self.spec_fns)
                assert isinstance(arr_t, ArrayType)
                return self.reg.array_sort_info(arr_t).len_acc(arr_val), asafe, ahyps, asub

            if expr.callee == "has_key":
                mv, ms, mh, mu = self._eval_expr(expr.args[0], sym, types)
                kv, ks, kh, ku = self._eval_expr(expr.args[1], sym, types)
                mt = _expr_type(expr.args[0], types, self.structs, self.spec_fns)
                assert isinstance(mt, MapType)
                return z3.Select(self.reg.map_sort_info(mt).present_acc(mv), kv), [*ms, *ks], [*mh, *kh], [*mu, *ku]

            if expr.callee == "get_or":
                mv, ms, mh, mu = self._eval_expr(expr.args[0], sym, types)
                kv, ks, kh, ku = self._eval_expr(expr.args[1], sym, types)
                dv, ds, dh, du = self._eval_expr(expr.args[2], sym, types)
                mt = _expr_type(expr.args[0], types, self.structs, self.spec_fns)
                assert isinstance(mt, MapType)
                minfo = self.reg.map_sort_info(mt)
                pres = z3.Select(minfo.present_acc(mv), kv)
                val_e = z3.Select(minfo.data_acc(mv), kv)
                hyps = [*mh, *kh, *dh]
                vb = self.reg.type_bounds(val_e, mt.val, include_array_quantifier=False)
                if vb:
                    hyps.append(z3.Implies(pres, z3.And(*vb)))
                return z3.If(pres, val_e, dv), [*ms, *ks, *ds], hyps, [*mu, *ku, *du]

            if expr.callee in self.fns:
                callee = self.fns[expr.callee]
                arg_vals: list[z3.ExprRef] = []
                safe, hyps, subs = [], [], []
                for a in expr.args:
                    v, s, h, u = self._eval_expr(a, sym, types)
                    arg_vals.append(v)
                    safe.extend(s)
                    hyps.extend(h)
                    subs.extend(u)

                pre_env = {p.name: v for p, v in zip(callee.params, arg_vals)}
                callee_types = {p.name: p.type_ann for p in callee.params}
                for req in callee.requires:
                    safe.append(eval_spec_expr(req, pre_env, pre_env, callee_types, self.reg, self.spec_fns))

                if (
                    self._current_fn.name in self._recursive_scc
                    and self._recursive_scc.get(callee.name) == self._recursive_scc[self._current_fn.name]
                    and callee.decreases is not None
                    and self._caller_dec is not None
                ):
                    c_dec = eval_spec_expr(callee.decreases, pre_env, pre_env, callee_types, self.reg, self.spec_fns)
                    safe.append(c_dec >= 0)
                    safe.append(c_dec < self._caller_dec)

                post_env = dict(pre_env)
                for arg_expr, param in zip(expr.args, callee.params):
                    if param.mutable and isinstance(arg_expr, VarExpr):
                        nv = self.reg.fresh_const(self.reg.fresh_name(f"wp_mut_{arg_expr.name}"), param.type_ann)
                        post_env[param.name] = nv
                        subs.append((sym[arg_expr.name], nv))
                        hyps.extend(self.reg.type_bounds(nv, param.type_ann, include_array_quantifier=False))

                is_void = isinstance(callee.return_type, PrimitiveType) and callee.return_type.name == "void"
                if is_void:
                    ret_v: z3.ExprRef = z3.IntVal(0)
                else:
                    ret_v = self.reg.fresh_const(self.reg.fresh_name(f"wp_ret_{callee.name}"), callee.return_type)
                    post_env["result"] = ret_v
                    callee_types["result"] = callee.return_type
                    hyps.extend(self.reg.type_bounds(ret_v, callee.return_type, include_array_quantifier=False))

                for ens in callee.ensures:
                    hyps.append(eval_spec_expr(ens, post_env, pre_env, callee_types, self.reg, self.spec_fns))
                return ret_v, safe, hyps, subs

        raise WPUnsupported(f"Unsupported expression in WP: {expr!r}")


def wp_queries(program: Program) -> list[Query]:
    """Generate independent backward-WP SMT-LIB2 queries for every function in `program`."""
    return WPGenerator(program).generate()


def ask_cvc5_with_proofs(found: list[Query], budget: Budget, *, check_proofs: bool = True) -> tuple[str, list[dict[str, Any]]]:
    """Dispatch WP SMT-LIB2 queries to cvc5 in an isolated worker with Alethe proof checking enabled."""
    payload = json.dumps(
        {
            "check_proofs": check_proofs,
            "queries": [{"scripts": q.scripts, "tries": WP_TRIES_MS, "required": True} for q in found],
        }
    )
    argv = [sys.executable, "-P", "-c", _BOOT, str(Path(__file__).resolve().parent.parent)]
    code, output, stderr, problem = _execute(argv, payload.encode("utf-8"), max(1, budget.left_ms()))
    if problem is not None:
        raise RuntimeError(problem.message)
    head, *replies = [json.loads(line) for line in output.decode("utf-8").splitlines()]
    if head.get("solver") is None:
        raise RuntimeError(f'cvc5 is not installed ({head.get("error")})')
    if code != 0 or len(replies) != len(found):
        raise RuntimeError(f"cvc5 worker failed (exit={code}, replies={len(replies)}/{len(found)}): {stderr}")
    for i, (query, reply) in enumerate(zip(found, replies)):
        expected_sha = hashlib.sha256("\0".join(query.scripts).encode("utf-8")).hexdigest()
        if reply.get("query") != i or reply.get("sha256") != expected_sha:
            raise RuntimeError(f"cvc5 reply {i + 1} does not match submitted WP query")
        if reply.get("answer") not in ("unsat", "sat", "unknown"):
            raise RuntimeError(f"cvc5 reply {i + 1} returned unexpected answer {reply.get('answer')!r}")
    return str(head["solver"]), replies


def wp_cross_check(ctx: PluginContext) -> PluginOutput:
    """Built-in plugin `wp-cross-check`: independent Backward WP frontend checked by cvc5 + Alethe proof check."""
    try:
        found = wp_queries(ctx.program)
    except (WPUnsupported, NotPrintable) as exc:
        return PluginOutput([Finding("ERROR", "WP_CROSS_CHECK_UNDECIDED", f"Backward WP translation failed: {exc}")])

    details: dict[str, Any] = {
        "frontend": "backward-wp",
        "wp_smt2_sha256": digest(found),
        "proofs": len(found),
    }
    if not found:
        return PluginOutput([], {**details, "confirmed": 0, "proof_checked": 0})

    try:
        solver, replies = ask_cvc5_with_proofs(found, ctx.budget, check_proofs=True)
    except Exception as exc:
        return PluginOutput([Finding("ERROR", "WP_CROSS_CHECK_UNAVAILABLE", str(exc))], details)

    findings: list[Finding] = []
    confirmed = 0
    proof_checked = 0
    proof_digests: list[str] = []

    for q, r in zip(found, replies):
        where = {"function": q.fn_name, "line": q.line, "col": q.col}
        if r["answer"] == "unsat":
            confirmed += 1
            if r.get("proof_checked"):
                proof_checked += 1
            if r.get("proof_sha256"):
                proof_digests.append(str(r["proof_sha256"]))
        elif r["answer"] == "sat":
            findings.append(
                Finding(
                    "ERROR",
                    "WP_FRONTENDS_DISAGREE",
                    f"Forward verifier passed, but independent Backward WP + cvc5 found a counterexample: {q.message}",
                    **where,
                )
            )
        else:
            findings.append(
                Finding(
                    "ERROR",
                    "WP_CROSS_CHECK_UNDECIDED",
                    f"Backward WP + cvc5 could not confirm proof: {q.message} ({r.get('detail', '')})",
                    **where,
                )
            )

    return PluginOutput(
        findings,
        {
            **details,
            "solver": solver,
            "confirmed": confirmed,
            "alethe_proof_checked": proof_checked,
            "alethe_proof_sha256": hashlib.sha256("\n".join(proof_digests).encode("utf-8")).hexdigest() if proof_digests else None,
        },
    )
