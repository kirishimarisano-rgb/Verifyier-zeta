"""Static typechecker and purity enforcer for Zeta v0.1."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

from zeta.ast_nodes import (
    ALL_INT_TYPES,
    INT_BOUNDS,
    RESERVED_BUILTINS,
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
    ForbiddenExpr,
    ForbiddenItem,
    ForbiddenStmt,
    IfExpr,
    IfStmt,
    IndexExpr,
    IntLit,
    LetStmt,
    MapLit,
    MapType,
    MatchExpr,
    OldExpr,
    PrimitiveType,
    Program,
    QuantifierExpr,
    ReturnStmt,
    Span,
    SpecFnDecl,
    Stmt,
    StructDecl,
    StructLit,
    StructType,
    TypeNode,
    UnaryOp,
    VarExpr,
    WhileStmt,
    expressions_in,
    is_bool_type,
    is_fixed_int_type,
    is_int_type,
    type_to_str,
    types_equal,
)


@dataclass
class TypeErrorInfo:
    message: str
    line: int
    col: int

    def to_dict(self) -> dict[str, object]:
        return {"message": self.message, "line": self.line, "col": self.col}


class TypeCheckError(Exception):
    def __init__(self, errors: list[TypeErrorInfo]) -> None:
        self.errors = errors
        lines = [f"{e.line}:{e.col}: {e.message}" for e in errors]
        super().__init__("Type check failed:\n" + "\n".join(lines))


@dataclass
class VarBinding:
    type_node: TypeNode
    mutable: bool


class TypeChecker:
    def __init__(self, program: Program) -> None:
        self.program = program
        self.errors: list[TypeErrorInfo] = []
        self.structs: dict[str, StructDecl] = {}
        self.enums: dict[str, EnumDecl] = {}
        self.spec_fns: dict[str, SpecFnDecl] = {}
        self.fns: dict[str, FnDecl] = {}
        self._current_fn_return: Optional[TypeNode] = None
        self._current_fn_params: set[str] = set()
        self._effect_root: Expr | None = None
        self._void_root: Expr | None = None
        self._bound_names: set[str] = set()
        self.compares_arrays = False  # does any `==` or `!=` look into an array?

    def error(self, msg: str, span: Span) -> None:
        self.errors.append(TypeErrorInfo(msg, span.line, span.col))

    def check(self) -> None:
        # Pass 1: collect top-level declarations and detect duplicates
        for item in self.program.items:
            if isinstance(item, ForbiddenItem):
                self.error(f"Forbidden construct '{item.keyword}' is not allowed", item.span)
                continue
            if isinstance(item, StructDecl):
                if item.name in self.structs or item.name in self.enums:
                    self.error(f"Duplicate type definition '{item.name}'", item.span)
                else:
                    self.structs[item.name] = item
            elif isinstance(item, EnumDecl):
                if item.name in self.enums or item.name in self.structs:
                    self.error(f"Duplicate type definition '{item.name}'", item.span)
                else:
                    seen_v: set[str] = set()
                    for v in item.variants:
                        if v in seen_v:
                            self.error(f"Duplicate variant '{v}' in enum '{item.name}'", item.span)
                        seen_v.add(v)
                    self.enums[item.name] = item
            elif isinstance(item, SpecFnDecl):
                if item.name in RESERVED_BUILTINS:
                    self.error(f"Cannot redefine reserved name '{item.name}'", item.span)
                elif item.name in self.spec_fns or item.name in self.fns:
                    self.error(f"Duplicate function definition '{item.name}'", item.span)
                else:
                    self.spec_fns[item.name] = item
            elif isinstance(item, FnDecl):
                if item.name in RESERVED_BUILTINS:
                    self.error(f"Cannot redefine reserved name '{item.name}'", item.span)
                elif item.name in self.fns or item.name in self.spec_fns:
                    self.error(f"Duplicate function definition '{item.name}'", item.span)
                else:
                    self.fns[item.name] = item

        # Pass 2: validate struct field types and acyclicity
        for sdecl in self.structs.values():
            seen_fields: set[str] = set()
            for f in sdecl.fields:
                if f.name in seen_fields:
                    self.error(f"Duplicate field '{f.name}' in struct '{sdecl.name}'", f.span)
                seen_fields.add(f.name)
                self._validate_type(f.type_ann)
        self._check_struct_cycles()

        # Pass 3: validate signatures of spec_fns and fns
        for sfn in self.spec_fns.values():
            self._validate_type(sfn.return_type)
            if isinstance(sfn.return_type, PrimitiveType) and sfn.return_type.name == "void":
                self.error(f"spec fn '{sfn.name}' must return a value, not void", sfn.span)
            seen_p: set[str] = set()
            for p in sfn.params:
                if p.mutable:
                    self.error(f"spec fn '{sfn.name}' cannot have 'mut' parameter '{p.name}'", p.span)
                if p.name in seen_p:
                    self.error(f"Duplicate parameter '{p.name}' in spec fn '{sfn.name}'", p.span)
                if p.name in RESERVED_BUILTINS:
                    self.error(f"Parameter name '{p.name}' conflicts with reserved name", p.span)
                seen_p.add(p.name)
                self._validate_type(p.type_ann)

        for fn in self.fns.values():
            self._validate_type(fn.return_type)
            seen_p = set()
            for p in fn.params:
                if p.name in seen_p:
                    self.error(f"Duplicate parameter '{p.name}' in fn '{fn.name}'", p.span)
                if p.name in RESERVED_BUILTINS:
                    self.error(f"Parameter name '{p.name}' conflicts with reserved name", p.span)
                seen_p.add(p.name)
                self._validate_type(p.type_ann)

        # Pass 4: check spec_fn call graph for recursion (soundness)
        self._check_spec_fn_cycles()

        # Pass 5: typecheck spec_fn bodies and contracts
        for sfn in self.spec_fns.values():
            env = {p.name: VarBinding(p.type_ann, mutable=False) for p in sfn.params}
            for req in sfn.requires:
                rt = self._check_expr(req, env, spec_ctx=True, allow_old=False, expected=PrimitiveType("bool", req.span))
                if rt and not is_bool_type(rt):
                    self.error(f"requires clause must be bool, got {type_to_str(rt)}", req.span)
            body_t = self._check_expr(sfn.body, env, spec_ctx=True, allow_old=False, expected=sfn.return_type)
            if body_t and not self._type_assignable(body_t, sfn.return_type, spec_ctx=True):
                self.error(
                    f"spec fn '{sfn.name}' body has type {type_to_str(body_t)}, expected {type_to_str(sfn.return_type)}",
                    sfn.body.span,
                )
            self._check_measure(sfn, "spec fn", env)
            ens_env = dict(env)
            ens_env["result"] = VarBinding(sfn.return_type, mutable=False)
            for ens in sfn.ensures:
                et = self._check_expr(ens, ens_env, spec_ctx=True, allow_old=False, expected=PrimitiveType("bool", ens.span))
                if et and not is_bool_type(et):
                    self.error(f"ensures clause must be bool, got {type_to_str(et)}", ens.span)

        # Pass 6: typecheck fn contracts and bodies
        for fn in self.fns.values():
            self._current_fn_return = fn.return_type
            self._current_fn_params = {p.name for p in fn.params}
            env = {p.name: VarBinding(p.type_ann, mutable=p.mutable) for p in fn.params}
            for req in fn.requires:
                rt = self._check_expr(req, env, spec_ctx=True, allow_old=False, expected=PrimitiveType("bool", req.span))
                if rt and not is_bool_type(rt):
                    self.error(f"requires clause must be bool, got {type_to_str(rt)}", req.span)
            ens_env = dict(env)
            if not (isinstance(fn.return_type, PrimitiveType) and fn.return_type.name == "void"):
                ens_env["result"] = VarBinding(fn.return_type, mutable=False)
            for ens in fn.ensures:
                et = self._check_expr(ens, ens_env, spec_ctx=True, allow_old=True, expected=PrimitiveType("bool", ens.span))
                if et and not is_bool_type(et):
                    self.error(f"ensures clause must be bool, got {type_to_str(et)}", ens.span)
            self._check_measure(fn, "fn", env)
            if fn.body is not None:
                body_env = dict(env)
                guaranteed_return = self._check_block(fn.body, body_env)
                if not (isinstance(fn.return_type, PrimitiveType) and fn.return_type.name == "void") and not guaranteed_return:
                    self.error(
                        f"Function '{fn.name}' does not return a value on all control-flow paths",
                        fn.span,
                    )

        if self.errors:
            raise TypeCheckError(self.errors)

    # ------------------------------------------------------------------
    # Type & Graph Validation
    # ------------------------------------------------------------------

    def _validate_type(self, t: TypeNode) -> None:
        if isinstance(t, PrimitiveType):
            if t.name not in ALL_INT_TYPES and t.name not in ("bool", "void"):
                self.error(f"Unknown primitive type '{t.name}'", t.span)
        elif isinstance(t, ArrayType):
            self._validate_type(t.elem)
            if isinstance(t.elem, PrimitiveType) and t.elem.name == "void":
                self.error("Array element type cannot be void", t.span)
        elif isinstance(t, MapType):
            self._validate_type(t.key)
            self._validate_type(t.val)
            self._validate_key(t.key, t.span)
            if self.holds_array(t.val):
                self.compares_arrays = True  # questions about whole maps compare their values
            if isinstance(t.val, PrimitiveType) and t.val.name == "void":
                self.error("Map value type cannot be void", t.span)
        elif isinstance(t, StructType):
            if t.name not in self.structs and t.name not in self.enums:
                self.error(f"Unknown type '{t.name}'", t.span)

    def _validate_key(self, key: TypeNode, span: Span) -> None:
        """Only what Python can hash, Rust can order, and both compare like the contract does."""
        if is_int_type(key) or is_bool_type(key) or (isinstance(key, StructType) and key.name not in self.structs):
            return
        self.error(f"Map key type must be an integer type, bool or an enum, got {type_to_str(key)}", span)

    def holds_array(self, t: TypeNode) -> bool:
        if isinstance(t, StructType) and t.name in self.structs:
            return any(self.holds_array(f.type_ann) for f in self.structs[t.name].fields)
        return isinstance(t, ArrayType) or (isinstance(t, MapType) and self.holds_array(t.val))

    def _check_struct_cycles(self) -> None:
        visiting: set[str] = set()
        visited: set[str] = set()

        def deps(t: TypeNode) -> list[str]:
            if isinstance(t, StructType):
                return [t.name]
            if isinstance(t, ArrayType):
                return deps(t.elem)
            if isinstance(t, MapType):
                return deps(t.key) + deps(t.val)
            return []

        def dfs(name: str, span: Span) -> None:
            if name in visiting:
                self.error(f"Cyclic struct definition involving '{name}'", span)
                return
            if name in visited or name not in self.structs:
                return
            visiting.add(name)
            for f in self.structs[name].fields:
                for dep in deps(f.type_ann):
                    dfs(dep, f.span)
            visiting.remove(name)
            visited.add(name)

        for sname, sdecl in self.structs.items():
            dfs(sname, sdecl.span)

    def _check_spec_fn_cycles(self) -> None:
        """A spec fn may call itself, if it says what gets smaller each time. Other circles are not allowed."""
        graph = {name: {e.callee for e in expressions_in([sfn.body, sfn.requires, sfn.ensures]) if isinstance(e, CallExpr) and e.callee in self.spec_fns}
                 for name, sfn in self.spec_fns.items()}
        for name, sfn in self.spec_fns.items():
            if name in graph[name]:
                graph[name].discard(name)
                self._check_recursive_spec_fn(sfn)

        visiting: set[str] = set()
        visited: set[str] = set()

        def dfs(name: str) -> None:
            if name in visiting:
                self.error(f"Recursive spec fn cycle involving '{name}' is not allowed", self.spec_fns[name].span)
                return
            if name in visited:
                return
            visiting.add(name)
            for callee in sorted(graph[name]):
                dfs(callee)
            visiting.remove(name)
            visited.add(name)

        for name in self.spec_fns:
            dfs(name)

    def _check_measure(self, fn: FnDecl | SpecFnDecl, what: str, env: dict[str, VarBinding]) -> None:
        if fn.decreases is not None:
            dt = self._check_expr(fn.decreases, env, spec_ctx=True, allow_old=False)
            if dt and not is_int_type(dt):
                self.error(f"{what} decreases expression must be an integer type, got {type_to_str(dt)}", fn.decreases.span)

    def _check_recursive_spec_fn(self, sfn: SpecFnDecl) -> None:
        name = sfn.name
        if not sfn.params:
            self.error(f"spec fn '{name}' calls itself and has no parameters, so nothing can get smaller", sfn.span)
        if sfn.decreases is None:
            self.error(f"Recursive spec fn cycle involving '{name}' is not allowed: '{name}' calls itself and has no `decreases`", sfn.span)
            return
        if sfn.ensures:
            self.error(f"spec fn '{name}' calls itself, so it cannot have `ensures`", sfn.ensures[0].span)
        for e in expressions_in([sfn.requires, sfn.ensures, sfn.decreases]):
            if isinstance(e, CallExpr) and e.callee == name:
                self.error(f"Recursive spec fn cycle involving '{name}' is not allowed: only the body may call '{name}' again", e.span)
        if not (is_int_type(sfn.return_type) or is_bool_type(sfn.return_type) or isinstance(sfn.return_type, StructType) and sfn.return_type.name in self.enums):
            self.error(f"spec fn '{name}' calls itself, so it must return a number, a bool or an enum, not {type_to_str(sfn.return_type)}", sfn.span)
        for e in expressions_in([sfn.body]):
            if isinstance(e, CallExpr) and e.callee == name and len(e.args) == len(sfn.params):
                for arg, p in zip(e.args, sfn.params):
                    if self._holds_many(p.type_ann) and not (isinstance(arg, VarExpr) and arg.name == p.name):
                        self.error(f"'{name}' must hand on '{p.name}' as it is when it calls itself", arg.span)

    def _holds_many(self, t: TypeNode) -> bool:
        """Is there an array or a map in values of this type?"""
        if isinstance(t, StructType) and t.name in self.structs:
            return any(self._holds_many(f.type_ann) for f in self.structs[t.name].fields)
        return isinstance(t, (ArrayType, MapType))

    def _type_assignable(self, actual: TypeNode, expected: TypeNode, spec_ctx: bool) -> bool:
        if types_equal(actual, expected):
            return True
        if spec_ctx and is_int_type(actual) and is_int_type(expected):
            return True
        return False

    # ------------------------------------------------------------------
    # Statements
    # ------------------------------------------------------------------

    def _check_block(self, stmts: list[Stmt], env: dict[str, VarBinding]) -> bool:
        local_env = dict(env)
        guaranteed_return = False
        for stmt in stmts:
            if self._check_stmt(stmt, local_env):
                guaranteed_return = True
        return guaranteed_return

    def _check_stmt(self, stmt: Stmt, env: dict[str, VarBinding]) -> bool:
        # Effects are sequenced only at statement boundaries.
        self._effect_root = (stmt.value if isinstance(stmt, (LetStmt, AssignStmt, ReturnStmt))
                             else stmt.expr if isinstance(stmt, ExprStmt) else None)
        if isinstance(stmt, ForbiddenStmt):
            self.error(f"Forbidden construct '{stmt.keyword}' is not allowed", stmt.span)
            return False

        if isinstance(stmt, LetStmt):
            if stmt.name in RESERVED_BUILTINS:
                self.error(f"Cannot declare variable with reserved name '{stmt.name}'", stmt.span)
            if stmt.name in self._current_fn_params or (stmt.name in env and env[stmt.name].mutable):
                self.error(f"Cannot shadow parameter or local '{stmt.name}' with a local let binding", stmt.span)
            expected = stmt.type_ann
            if expected is not None:
                self._validate_type(expected)
            val_type = self._check_expr(stmt.value, env, spec_ctx=False, allow_old=False, expected=expected)
            if expected is not None and val_type is not None:
                if not types_equal(val_type, expected):
                    self.error(
                        f"Type mismatch in let '{stmt.name}': expected {type_to_str(expected)}, got {type_to_str(val_type)}",
                        stmt.span,
                    )
                final_type = expected
            elif expected is not None:
                final_type = expected
            elif val_type is not None:
                final_type = val_type
            else:
                final_type = PrimitiveType("int", stmt.span)
            stmt.inferred_type = final_type
            env[stmt.name] = VarBinding(final_type, mutable=stmt.mutable)
            return False

        if isinstance(stmt, AssignStmt):
            root_var = self._root_var_name(stmt.target)
            if root_var is None:
                self.error("Invalid assignment target", stmt.target.span)
                return False
            if root_var not in env:
                self.error(f"Undefined variable '{root_var}'", stmt.target.span)
                return False
            if not env[root_var].mutable:
                self.error(f"Cannot assign to immutable variable '{root_var}'", stmt.span)
            target_t = self._check_expr(stmt.target, env, spec_ctx=False, allow_old=False)
            val_t = self._check_expr(stmt.value, env, spec_ctx=False, allow_old=False, expected=target_t)
            if target_t and val_t and not types_equal(target_t, val_t):
                self.error(
                    f"Assignment type mismatch: target is {type_to_str(target_t)}, value is {type_to_str(val_t)}",
                    stmt.span,
                )
            return False

        if isinstance(stmt, IfStmt):
            cond_t = self._check_expr(stmt.cond, env, spec_ctx=False, allow_old=False, expected=PrimitiveType("bool", stmt.cond.span))
            if cond_t and not is_bool_type(cond_t):
                self.error(f"if condition must be bool, got {type_to_str(cond_t)}", stmt.cond.span)
            then_ret = self._check_block(stmt.then_block, env)
            else_ret = self._check_block(stmt.else_block, env) if stmt.else_block is not None else False
            return then_ret and else_ret

        if isinstance(stmt, WhileStmt):
            cond_t = self._check_expr(stmt.cond, env, spec_ctx=False, allow_old=False, expected=PrimitiveType("bool", stmt.cond.span))
            if cond_t and not is_bool_type(cond_t):
                self.error(f"while condition must be bool, got {type_to_str(cond_t)}", stmt.cond.span)
            for inv in stmt.invariants:
                it = self._check_expr(inv, env, spec_ctx=True, allow_old=True, expected=PrimitiveType("bool", inv.span))
                if it and not is_bool_type(it):
                    self.error(f"invariant must be bool, got {type_to_str(it)}", inv.span)
            if stmt.decreases is not None:
                dt = self._check_expr(stmt.decreases, env, spec_ctx=True, allow_old=True)
                if dt and not is_int_type(dt):
                    self.error(f"decreases expression must be an integer type, got {type_to_str(dt)}", stmt.decreases.span)
            self._check_block(stmt.body, env)
            return False

        if isinstance(stmt, AssertStmt):
            at = self._check_expr(stmt.expr, env, spec_ctx=True, allow_old=True, expected=PrimitiveType("bool", stmt.expr.span))
            if at and not is_bool_type(at):
                self.error(f"assert expression must be bool, got {type_to_str(at)}", stmt.expr.span)
            return False

        if isinstance(stmt, ReturnStmt):
            assert self._current_fn_return is not None
            is_void = isinstance(self._current_fn_return, PrimitiveType) and self._current_fn_return.name == "void"
            if stmt.value is None:
                if not is_void:
                    self.error(
                        f"Missing return value; expected {type_to_str(self._current_fn_return)}",
                        stmt.span,
                    )
            else:
                if is_void:
                    self.error("Cannot return a value from a void function", stmt.span)
                else:
                    vt = self._check_expr(stmt.value, env, spec_ctx=False, allow_old=False, expected=self._current_fn_return)
                    if vt and not types_equal(vt, self._current_fn_return):
                        self.error(
                            f"Return type mismatch: expected {type_to_str(self._current_fn_return)}, got {type_to_str(vt)}",
                            stmt.span,
                        )
            return True

        if isinstance(stmt, ExprStmt):
            self._void_root = stmt.expr
            self._check_expr(stmt.expr, env, spec_ctx=False, allow_old=False)
            return False

        return False

    def _root_var_name(self, target: Expr) -> Optional[str]:
        if isinstance(target, VarExpr):
            return target.name
        if isinstance(target, IndexExpr):
            return self._root_var_name(target.target)
        if isinstance(target, FieldExpr):
            return self._root_var_name(target.target)
        return None

    # ------------------------------------------------------------------
    # Expressions
    # ------------------------------------------------------------------

    def _check_expr(
        self,
        expr: Expr,
        env: dict[str, VarBinding],
        *,
        spec_ctx: bool,
        allow_old: bool,
        expected: Optional[TypeNode] = None,
    ) -> Optional[TypeNode]:
        if isinstance(expr, ForbiddenExpr):
            self.error(f"Forbidden construct '{expr.keyword}' is not allowed", expr.span)
            return None

        if isinstance(expr, IntLit):
            if expected is not None and is_int_type(expected):
                expr.inferred_type = expected
                if not spec_ctx and is_fixed_int_type(expected):
                    assert isinstance(expected, PrimitiveType)
                    lo, hi = INT_BOUNDS[expected.name]
                    # Allow positive literal up to |MIN| if wrapped in unary '-' (checked in UnaryOp),
                    # otherwise check range cleanly
                    if not (lo <= expr.value <= hi):
                        self.error(
                            f"Integer literal {expr.value} out of range for {expected.name} [{lo}, {hi}]",
                            expr.span,
                        )
                return expected
            inferred = PrimitiveType("int", expr.span)
            expr.inferred_type = inferred
            return inferred

        if isinstance(expr, BoolLit):
            return PrimitiveType("bool", expr.span)

        if isinstance(expr, VarExpr):
            if expr.name not in env:
                self.error(f"Undefined identifier '{expr.name}'", expr.span)
                return None
            t = env[expr.name].type_node
            expr.inferred_type = t
            return t

        if isinstance(expr, OldExpr):
            if not allow_old:
                self.error("'old(...)' is only allowed in ensures, invariant, and assert clauses", expr.span)
            entry = {k: v for k, v in env.items() if k in self._current_fn_params or k in self._bound_names}
            t = self._check_expr(expr.expr, entry, spec_ctx=True, allow_old=False, expected=expected)
            expr.inferred_type = t
            return t

        if isinstance(expr, CastExpr):
            self._validate_type(expr.target_type)
            src_t = self._check_expr(expr.expr, env, spec_ctx=spec_ctx, allow_old=allow_old)
            if src_t is not None:
                if not (is_int_type(src_t) and is_int_type(expr.target_type)):
                    self.error(
                        f"Invalid cast from {type_to_str(src_t)} to {type_to_str(expr.target_type)} (only integer casts supported)",
                        expr.span,
                    )
            expr.inferred_type = expr.target_type
            return expr.target_type

        if isinstance(expr, UnaryOp):
            if expr.op == "!":
                ot = self._check_expr(expr.operand, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=PrimitiveType("bool", expr.span))
                if ot and not is_bool_type(ot):
                    self.error(f"Operator '!' requires bool, got {type_to_str(ot)}", expr.span)
                t = PrimitiveType("bool", expr.span)
                expr.inferred_type = t
                return t
            if expr.op == "-":
                # Special handling for negative fixed-width literal like -2147483648_i32 or -9223372036854775808_i64
                if isinstance(expr.operand, IntLit) and expected is not None and is_int_type(expected):
                    neg_val = -expr.operand.value
                    expr.operand.inferred_type = expected
                    expr.inferred_type = expected
                    if not spec_ctx and is_fixed_int_type(expected):
                        assert isinstance(expected, PrimitiveType)
                        lo, hi = INT_BOUNDS[expected.name]
                        if not (lo <= neg_val <= hi):
                            self.error(
                                f"Integer literal {neg_val} out of range for {expected.name} [{lo}, {hi}]",
                                expr.span,
                            )
                    return expected
                ot = self._check_expr(expr.operand, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=expected)
                if ot and not is_int_type(ot):
                    self.error(f"Unary '-' requires integer type, got {type_to_str(ot)}", expr.span)
                expr.inferred_type = ot
                return ot

        if isinstance(expr, BinOp):
            return self._check_binop(expr, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=expected)

        if isinstance(expr, CallExpr):
            return self._check_call(expr, env, spec_ctx=spec_ctx, allow_old=allow_old)

        if isinstance(expr, IndexExpr):
            target_t = self._check_expr(expr.target, env, spec_ctx=spec_ctx, allow_old=allow_old)
            if isinstance(target_t, MapType):
                idx_t = self._check_expr(expr.index, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=target_t.key)
                if idx_t and not self._type_assignable(idx_t, target_t.key, spec_ctx=spec_ctx):
                    self.error(
                        f"Map key type mismatch: expected {type_to_str(target_t.key)}, got {type_to_str(idx_t)}",
                        expr.index.span,
                    )
                expr.inferred_type = target_t.val
                return target_t.val
            idx_t = self._check_expr(expr.index, env, spec_ctx=spec_ctx, allow_old=allow_old)
            if idx_t and not is_int_type(idx_t):
                self.error(f"Array index must be an integer type, got {type_to_str(idx_t)}", expr.index.span)
            if target_t is None:
                return None
            if not isinstance(target_t, ArrayType):
                self.error(f"Cannot index non-array/non-map type {type_to_str(target_t)}", expr.target.span)
                return None
            expr.inferred_type = target_t.elem
            return target_t.elem

        if isinstance(expr, FieldExpr):
            obj_t = self._check_expr(expr.target, env, spec_ctx=spec_ctx, allow_old=allow_old)
            if obj_t is None:
                return None
            if not isinstance(obj_t, StructType):
                self.error(f"Cannot access field '{expr.field}' on non-struct type {type_to_str(obj_t)}", expr.span)
                return None
            sdecl = self.structs.get(obj_t.name)
            if sdecl is None:
                return None
            for f in sdecl.fields:
                if f.name == expr.field:
                    expr.inferred_type = f.type_ann
                    return f.type_ann
            self.error(f"Struct '{sdecl.name}' has no field '{expr.field}'", expr.span)
            return None

        if isinstance(expr, StructLit):
            sdecl = self.structs.get(expr.struct_name)
            if sdecl is None:
                self.error(f"Unknown struct '{expr.struct_name}'", expr.span)
                return None
            expected_fields = {f.name: f.type_ann for f in sdecl.fields}
            seen: set[str] = set()
            for fname, fval in expr.fields:
                if fname in seen:
                    self.error(f"Duplicate field '{fname}' in struct literal '{expr.struct_name}'", expr.span)
                seen.add(fname)
                if fname not in expected_fields:
                    self.error(f"Struct '{expr.struct_name}' has no field '{fname}'", expr.span)
                    self._check_expr(fval, env, spec_ctx=spec_ctx, allow_old=allow_old)
                else:
                    ft = self._check_expr(fval, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=expected_fields[fname])
                    if ft and not self._type_assignable(ft, expected_fields[fname], spec_ctx=spec_ctx):
                        self.error(
                            f"Field '{fname}' of '{expr.struct_name}' expects {type_to_str(expected_fields[fname])}, got {type_to_str(ft)}",
                            fval.span,
                        )
            missing = set(expected_fields) - seen
            if missing:
                self.error(f"Missing field(s) {sorted(missing)} in struct literal '{expr.struct_name}'", expr.span)
            st = StructType(expr.struct_name, expr.span)
            expr.inferred_type = st
            return st

        if isinstance(expr, ArrayLit):
            elem_expected = expected.elem if isinstance(expected, ArrayType) else None
            elem_type = elem_expected
            for el in expr.elements:
                et = self._check_expr(el, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=elem_type)
                if elem_type is None and et is not None:
                    elem_type = et
                elif elem_type is not None and et is not None and not self._type_assignable(et, elem_type, spec_ctx=spec_ctx):
                    self.error(
                        f"Array element type mismatch: expected {type_to_str(elem_type)}, got {type_to_str(et)}",
                        el.span,
                    )
            if elem_type is None:
                elem_type = PrimitiveType("int", expr.span)
            at = ArrayType(elem_type, expr.span)
            expr.inferred_type = at
            return at

        if isinstance(expr, QuantifierExpr):
            if not spec_ctx:
                self.error(f"Quantifier '{expr.kind}' is only allowed in specification/contract expressions", expr.span)
            q_env = dict(env)
            bound: set[str] = set()
            for bname, btype in expr.binders:
                if bname in RESERVED_BUILTINS:
                    self.error(f"Quantifier variable '{bname}' conflicts with reserved name", expr.span)
                if bname in bound:
                    self.error(f"Duplicate quantifier variable '{bname}'", expr.span)
                bound.add(bname)
                self._validate_type(btype)
                q_env[bname] = VarBinding(btype, mutable=False)
            previous = self._bound_names
            self._bound_names = previous.union(name for name, _ in expr.binders)
            bt = self._check_expr(expr.body, q_env, spec_ctx=True, allow_old=allow_old, expected=PrimitiveType("bool", expr.body.span))
            self._bound_names = previous
            if bt and not is_bool_type(bt):
                self.error(f"Quantifier body must be bool, got {type_to_str(bt)}", expr.body.span)
            return PrimitiveType("bool", expr.span)

        if isinstance(expr, EnumLit):
            edecl = self.enums.get(expr.enum_name)
            if edecl is None:
                self.error(f"Unknown enum '{expr.enum_name}'", expr.span)
                return None
            if expr.variant not in edecl.variants:
                self.error(f"Enum '{expr.enum_name}' has no variant '{expr.variant}'", expr.span)
                return None
            et = StructType(expr.enum_name, expr.span)
            expr.inferred_type = et
            return et

        if isinstance(expr, MatchExpr):
            scrut_t = self._check_expr(expr.scrutinee, env, spec_ctx=spec_ctx, allow_old=allow_old)
            edecl: Optional[EnumDecl] = None
            if scrut_t is not None:
                if not isinstance(scrut_t, StructType) or scrut_t.name not in self.enums:
                    self.error(f"match scrutinee must have an enum type, got {type_to_str(scrut_t)}", expr.scrutinee.span)
                else:
                    edecl = self.enums[scrut_t.name]
            covered: set[str] = set()
            has_wildcard = False
            result_t: Optional[TypeNode] = expected
            for idx_arm, arm in enumerate(expr.arms):
                if has_wildcard:
                    self.error("Unreachable match arm after wildcard '_'", arm.span)
                if arm.pattern is None:
                    has_wildcard = True
                else:
                    ename, vname = arm.pattern
                    if edecl is not None:
                        if ename != edecl.name:
                            self.error(f"Match arm pattern '{ename}::{vname}' does not match scrutinee enum '{edecl.name}'", arm.span)
                        elif vname not in edecl.variants:
                            self.error(f"Enum '{edecl.name}' has no variant '{vname}'", arm.span)
                        elif vname in covered:
                            self.error(f"Duplicate match arm for '{ename}::{vname}'", arm.span)
                        else:
                            covered.add(vname)
                bt = self._check_expr(arm.body, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=result_t)
                if result_t is None and bt is not None:
                    result_t = bt
                elif result_t is not None and bt is not None and not self._type_assignable(bt, result_t, spec_ctx=spec_ctx):
                    self.error(
                        f"Match arm #{idx_arm + 1} has type {type_to_str(bt)}, expected {type_to_str(result_t)}",
                        arm.body.span,
                    )
            if edecl is not None and not has_wildcard:
                missing = [v for v in edecl.variants if v not in covered]
                if missing:
                    self.error(
                        f"Non-exhaustive match on enum '{edecl.name}': missing variant(s) {', '.join(missing)}",
                        expr.span,
                    )
            expr.inferred_type = result_t
            return result_t

        if isinstance(expr, MapLit):
            k_expected = expected.key if isinstance(expected, MapType) else None
            v_expected = expected.val if isinstance(expected, MapType) else None
            k_type, v_type = k_expected, v_expected
            for k_expr, v_expr in expr.entries:
                kt = self._check_expr(k_expr, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=k_type)
                vt = self._check_expr(v_expr, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=v_type)
                if k_type is None and kt is not None:
                    k_type = kt
                elif k_type is not None and kt is not None and not self._type_assignable(kt, k_type, spec_ctx=spec_ctx):
                    self.error(f"Map literal key type mismatch: expected {type_to_str(k_type)}, got {type_to_str(kt)}", k_expr.span)
                if v_type is None and vt is not None:
                    v_type = vt
                elif v_type is not None and vt is not None and not self._type_assignable(vt, v_type, spec_ctx=spec_ctx):
                    self.error(f"Map literal value type mismatch: expected {type_to_str(v_type)}, got {type_to_str(vt)}", v_expr.span)
            if k_type is None:
                k_type = PrimitiveType("int", expr.span)
            if v_type is None:
                v_type = PrimitiveType("int", expr.span)
            self._validate_key(k_type, expr.span)
            mt = MapType(k_type, v_type, expr.span)
            expr.inferred_type = mt
            return mt

        if isinstance(expr, IfExpr):
            ct = self._check_expr(expr.cond, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=PrimitiveType("bool", expr.cond.span))
            if ct and not is_bool_type(ct):
                self.error(f"if-expression condition must be bool, got {type_to_str(ct)}", expr.cond.span)
            tt = self._check_expr(expr.then_expr, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=expected)
            et = self._check_expr(expr.else_expr, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=tt or expected)
            if tt and et and not self._type_assignable(et, tt, spec_ctx=spec_ctx):
                self.error(
                    f"if-expression branches have mismatched types: {type_to_str(tt)} vs {type_to_str(et)}",
                    expr.span,
                )
            expr.inferred_type = tt or et
            return expr.inferred_type

        return None

    def _is_untyped_int_lit(self, expr: Expr) -> bool:
        if isinstance(expr, IntLit):
            return True
        if isinstance(expr, UnaryOp) and expr.op == "-" and isinstance(expr.operand, IntLit):
            return True
        return False

    def _check_binop(
        self,
        expr: BinOp,
        env: dict[str, VarBinding],
        *,
        spec_ctx: bool,
        allow_old: bool,
        expected: Optional[TypeNode],
    ) -> Optional[TypeNode]:
        op = expr.op

        # Logical operators
        if op in ("&&", "||", "==>"):
            if op == "==>" and not spec_ctx:
                self.error("Implication '==>' is only allowed in specification/contract expressions", expr.span)
            bt = PrimitiveType("bool", expr.span)
            lt = self._check_expr(expr.left, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=bt)
            rt = self._check_expr(expr.right, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=bt)
            if lt and not is_bool_type(lt):
                self.error(f"Operator '{op}' left operand must be bool, got {type_to_str(lt)}", expr.left.span)
            if rt and not is_bool_type(rt):
                self.error(f"Operator '{op}' right operand must be bool, got {type_to_str(rt)}", expr.right.span)
            expr.inferred_type = bt
            return bt

        # Arithmetic operators
        if op in ("+", "-", "*", "/", "%"):
            # Infer partner integer type for untyped integer literals
            lt: Optional[TypeNode]
            rt: Optional[TypeNode]
            if self._is_untyped_int_lit(expr.left) and not self._is_untyped_int_lit(expr.right):
                rt = self._check_expr(expr.right, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=expected)
                lt = self._check_expr(expr.left, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=rt or expected)
            else:
                lt = self._check_expr(expr.left, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=expected)
                rt = self._check_expr(expr.right, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=lt or expected)
            if lt and not is_int_type(lt):
                self.error(f"Operator '{op}' requires integer type, got {type_to_str(lt)}", expr.left.span)
            if rt and not is_int_type(rt):
                self.error(f"Operator '{op}' requires integer type, got {type_to_str(rt)}", expr.right.span)
            if lt and rt and is_int_type(lt) and is_int_type(rt):
                if spec_ctx:
                    res = PrimitiveType("int", expr.span)
                    expr.inferred_type = res
                    return res
                if not types_equal(lt, rt):
                    self.error(
                        f"Arithmetic type mismatch: {type_to_str(lt)} {op} {type_to_str(rt)} (use explicit 'as' cast)",
                        expr.span,
                    )
                expr.inferred_type = lt
                return lt
            return lt or rt

        # Ordering comparisons
        if op in ("<", "<=", ">", ">="):
            if self._is_untyped_int_lit(expr.left) and not self._is_untyped_int_lit(expr.right):
                rt = self._check_expr(expr.right, env, spec_ctx=spec_ctx, allow_old=allow_old)
                lt = self._check_expr(expr.left, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=rt)
            else:
                lt = self._check_expr(expr.left, env, spec_ctx=spec_ctx, allow_old=allow_old)
                rt = self._check_expr(expr.right, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=lt)
            if lt and not is_int_type(lt):
                self.error(f"Operator '{op}' requires integer type, got {type_to_str(lt)}", expr.left.span)
            if rt and not is_int_type(rt):
                self.error(f"Operator '{op}' requires integer type, got {type_to_str(rt)}", expr.right.span)
            if lt and rt and is_int_type(lt) and is_int_type(rt) and not spec_ctx and not types_equal(lt, rt):
                self.error(
                    f"Comparison type mismatch: {type_to_str(lt)} {op} {type_to_str(rt)}",
                    expr.span,
                )
            bt = PrimitiveType("bool", expr.span)
            expr.inferred_type = bt
            return bt

        # Equality comparisons
        if op in ("==", "!="):
            if self._is_untyped_int_lit(expr.left) and not self._is_untyped_int_lit(expr.right):
                rt = self._check_expr(expr.right, env, spec_ctx=spec_ctx, allow_old=allow_old)
                lt = self._check_expr(expr.left, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=rt)
            else:
                lt = self._check_expr(expr.left, env, spec_ctx=spec_ctx, allow_old=allow_old)
                rt = self._check_expr(expr.right, env, spec_ctx=spec_ctx, allow_old=allow_old, expected=lt)
            if lt and rt:
                if spec_ctx and is_int_type(lt) and is_int_type(rt):
                    pass
                elif not types_equal(lt, rt):
                    self.error(
                        f"Equality type mismatch: {type_to_str(lt)} {op} {type_to_str(rt)}",
                        expr.span,
                    )
                elif self.holds_array(lt):
                    self.compares_arrays = True
            bt = PrimitiveType("bool", expr.span)
            expr.inferred_type = bt
            return bt

        return None

    def _check_call(
        self,
        expr: CallExpr,
        env: dict[str, VarBinding],
        *,
        spec_ctx: bool,
        allow_old: bool,
    ) -> Optional[TypeNode]:
        # Built-in len(array) -> int
        if expr.callee == "len":
            if len(expr.args) != 1:
                self.error(f"len() expects 1 argument, got {len(expr.args)}", expr.span)
                return PrimitiveType("int", expr.span)
            at = self._check_expr(expr.args[0], env, spec_ctx=spec_ctx, allow_old=allow_old)
            if at and not isinstance(at, ArrayType):
                self.error(f"len() expects Array<T>, got {type_to_str(at)}", expr.args[0].span)
            t = PrimitiveType("int", expr.span)
            expr.inferred_type = t
            return t

        # Built-in has_key(map, key) -> bool
        if expr.callee == "has_key":
            if len(expr.args) != 2:
                self.error(f"has_key() expects 2 arguments (map, key), got {len(expr.args)}", expr.span)
                return PrimitiveType("bool", expr.span)
            mt = self._check_expr(expr.args[0], env, spec_ctx=spec_ctx, allow_old=allow_old)
            if mt is not None and not isinstance(mt, MapType):
                self.error(f"has_key() first argument must be Map<K, V>, got {type_to_str(mt)}", expr.args[0].span)
                self._check_expr(expr.args[1], env, spec_ctx=spec_ctx, allow_old=allow_old)
            elif isinstance(mt, MapType):
                kt = self._check_expr(expr.args[1], env, spec_ctx=spec_ctx, allow_old=allow_old, expected=mt.key)
                if kt and not self._type_assignable(kt, mt.key, spec_ctx=spec_ctx):
                    self.error(f"has_key() key expects {type_to_str(mt.key)}, got {type_to_str(kt)}", expr.args[1].span)
            t = PrimitiveType("bool", expr.span)
            expr.inferred_type = t
            return t

        # Built-in get_or(map, key, default) -> V
        if expr.callee == "get_or":
            if len(expr.args) != 3:
                self.error(f"get_or() expects 3 arguments (map, key, default), got {len(expr.args)}", expr.span)
                return None
            mt = self._check_expr(expr.args[0], env, spec_ctx=spec_ctx, allow_old=allow_old)
            if mt is not None and not isinstance(mt, MapType):
                self.error(f"get_or() first argument must be Map<K, V>, got {type_to_str(mt)}", expr.args[0].span)
                return None
            if isinstance(mt, MapType):
                kt = self._check_expr(expr.args[1], env, spec_ctx=spec_ctx, allow_old=allow_old, expected=mt.key)
                if kt and not self._type_assignable(kt, mt.key, spec_ctx=spec_ctx):
                    self.error(f"get_or() key expects {type_to_str(mt.key)}, got {type_to_str(kt)}", expr.args[1].span)
                dt = self._check_expr(expr.args[2], env, spec_ctx=spec_ctx, allow_old=allow_old, expected=mt.val)
                if dt and not self._type_assignable(dt, mt.val, spec_ctx=spec_ctx):
                    self.error(f"get_or() default expects {type_to_str(mt.val)}, got {type_to_str(dt)}", expr.args[2].span)
                expr.inferred_type = mt.val
                return mt.val
            return None

        # Built-in remove(map, key) -> the map without that key; the same map if the key is not in it
        if expr.callee == "remove":
            if len(expr.args) != 2:
                self.error(f"remove() expects 2 arguments (map, key), got {len(expr.args)}", expr.span)
                return None
            mt = self._check_expr(expr.args[0], env, spec_ctx=spec_ctx, allow_old=allow_old)
            if mt is not None and not isinstance(mt, MapType):
                self.error(f"remove() first argument must be Map<K, V>, got {type_to_str(mt)}", expr.args[0].span)
                return None
            if isinstance(mt, MapType):
                kt = self._check_expr(expr.args[1], env, spec_ctx=spec_ctx, allow_old=allow_old, expected=mt.key)
                if kt and not self._type_assignable(kt, mt.key, spec_ctx=spec_ctx):
                    self.error(f"remove() key expects {type_to_str(mt.key)}, got {type_to_str(kt)}", expr.args[1].span)
                expr.inferred_type = mt
                return mt
            return None

        if expr.callee in self.spec_fns:
            sfn = self.spec_fns[expr.callee]
            if not spec_ctx:
                self.error(f"Cannot call spec fn '{expr.callee}' from executable code", expr.span)
            if len(expr.args) != len(sfn.params):
                self.error(
                    f"spec fn '{expr.callee}' expects {len(sfn.params)} argument(s), got {len(expr.args)}",
                    expr.span,
                )
            else:
                for arg, param in zip(expr.args, sfn.params):
                    at = self._check_expr(arg, env, spec_ctx=True, allow_old=allow_old, expected=param.type_ann)
                    if at and not self._type_assignable(at, param.type_ann, spec_ctx=True):
                        self.error(
                            f"Argument '{param.name}' of '{expr.callee}' expects {type_to_str(param.type_ann)}, got {type_to_str(at)}",
                            arg.span,
                        )
            expr.inferred_type = sfn.return_type
            return sfn.return_type

        if expr.callee in self.fns:
            fn = self.fns[expr.callee]
            if any(p.mutable for p in fn.params) and expr is not self._effect_root:
                self.error("A mut call must be a standalone statement or the entire let, assignment or return value", expr.span)
            if spec_ctx:
                self.error(
                    f"Cannot call non-spec function '{expr.callee}' inside specification/contract expression (side effects forbidden)",
                    expr.span,
                )
            if len(expr.args) != len(fn.params):
                self.error(
                    f"Function '{expr.callee}' expects {len(fn.params)} argument(s), got {len(expr.args)}",
                    expr.span,
                )
            else:
                seen_mut_args: set[str] = set()
                for arg, param in zip(expr.args, fn.params):
                    if param.mutable:
                        if not isinstance(arg, VarExpr) or arg.name not in env or not env[arg.name].mutable:
                            self.error(
                                f"Mutable parameter '{param.name}' of '{expr.callee}' requires a mutable variable",
                                arg.span,
                            )
                        elif arg.name in seen_mut_args:
                            self.error(
                                f"Mutable variable '{arg.name}' cannot be passed to multiple 'mut' parameters in a single call (aliasing forbidden)",
                                arg.span,
                            )
                        else:
                            seen_mut_args.add(arg.name)
                    at = self._check_expr(arg, env, spec_ctx=False, allow_old=False, expected=param.type_ann)
                    if at and not types_equal(at, param.type_ann):
                        self.error(
                            f"Argument '{param.name}' of '{expr.callee}' expects {type_to_str(param.type_ann)}, got {type_to_str(at)}",
                            arg.span,
                        )
            if isinstance(fn.return_type, PrimitiveType) and fn.return_type.name == "void" and expr is not self._void_root:
                self.error(f"Function '{expr.callee}' returns nothing; call it as a standalone statement", expr.span)
            expr.inferred_type = fn.return_type
            return fn.return_type

        self.error(f"Undefined function '{expr.callee}'", expr.span)
        return None


def typecheck_program(program: Program) -> TypeChecker:
    checker = TypeChecker(program)
    checker.check()
    return checker
