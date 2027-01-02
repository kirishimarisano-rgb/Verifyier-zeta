"""Built-in build plugin `proved-rust`: a second, faster version of every function, paid for with proofs.

The verified module stays as it is. For each function `f` this appends

    /// # Safety: the requires clauses must hold
    pub unsafe fn proved_f(...)

with three differences to `f`:
  - array accesses and fixed-width arithmetic carry no run-time check, because `zeta verify` proved each of them,
  - an `int` operation carries no overflow check if an extra proof shows that it fits into 64 bits; otherwise it keeps it,
  - arrays and structs that are passed by value are borrowed instead of copied, because nothing can write to them.

A caller who breaks a requires clause gets undefined behaviour, hence `unsafe`. The safe way in is `checked_f` from
boundary-guard, which tests the requires clauses and then calls `proved_f`. The plugin insists on company: without
cross-check (every proof found twice), boundary-guard and translation-check (every version run with all of rustc's
checks switched on) the build is refused.
"""

from __future__ import annotations

from typing import Any, Collection, Iterator, Optional

import z3

from zeta.ast_nodes import (
    BUILTIN_CALLS,
    INT_BOUNDS,
    ArrayLit,
    ArrayType,
    AssignStmt,
    BinOp,
    CallExpr,
    CastExpr,
    EnumDecl,
    Expr,
    FieldExpr,
    FnDecl,
    IfExpr,
    IndexExpr,
    LetStmt,
    MapLit,
    MatchExpr,
    PrimitiveType,
    Program,
    ReturnStmt,
    Span,
    Stmt,
    StructDecl,
    StructLit,
    StructType,
    TypeNode,
    UnaryOp,
    VarExpr,
    syntax_nodes,
)
from zeta.codegen import _RS_PRIM, _RS_USIZE, RustCodegen, _declared, _is_non_copy_rust, _is_void, last_uses, takes_no_memory
from zeta.cross_check import NoSolver, ask
from zeta.plugins import Budget, Finding, PluginContext, PluginOutput
from zeta.pretty import format_expr
from zeta.smt2 import NotPrintable, Query, _Collector
from zeta.typecheck import TypeChecker
from zeta.verifier import ProofObligation, SymState, Verifier, Z3TypeRegistry

_LO, _HI = INT_BOUNDS["i64"]
_FITS = "fits_i64"


def proved_name(fn_name: str) -> str:
    return f"proved_{fn_name}"


# ---------------------------------------------------------------------------
# Which `int` operations stay inside 64 bits?
# ---------------------------------------------------------------------------


class _MachineInts(Z3TypeRegistry):
    """`int` values as they exist in generated Rust. Every stored one is an i64, and no Vec whose elements need memory is longer than that."""

    def type_bounds(self, val: z3.ExprRef, t: TypeNode, *, include_array_quantifier: bool = True, stored: bool = False,
                    ranges: bool = True) -> list[z3.BoolRef]:
        bounds = super().type_bounds(val, t, include_array_quantifier=include_array_quantifier, stored=stored, ranges=ranges)
        if not stored:
            return bounds
        if isinstance(t, PrimitiveType) and t.name == "int":
            return [val >= _LO, val <= _HI]
        if isinstance(t, ArrayType) and not takes_no_memory(t.elem, self.structs):
            bounds.append(self.array_sort_info(t).len_acc(val) <= _HI)
        return bounds


def _is_int(e: Expr) -> bool:
    t = getattr(e, "inferred_type", None)
    return isinstance(t, PrimitiveType) and t.name == "int"


class _Fits(_Collector):
    """Walks the program like the verifier and asks one more question for every `int` operation."""

    def __init__(self, program: Program, budget: Budget) -> None:
        super().__init__(program)
        self.budget = budget
        self.owner: dict[int, int] = {}  # id(obligation) -> id(expression)
        self.asked: dict[int, list[Optional[Query]]] = {}  # id(expression) -> one entry per path, None if Z3 has no proof

    def load(self, checker: TypeChecker, reg: Z3TypeRegistry) -> None:
        super().load(checker, _MachineInts.of(checker))

    def _eval_exec_expr(self, expr: Expr, state: SymState, extra_conds: Optional[list[z3.BoolRef]] = None) -> z3.ExprRef:
        value = super()._eval_exec_expr(expr, state, extra_conds)
        arithmetic = isinstance(expr, BinOp) and expr.op in ("+", "-", "*", "/") or (
            isinstance(expr, UnaryOp) and expr.op == "-" and RustCodegen._literal_value(expr) is None)
        if arithmetic and _is_int(expr) or isinstance(expr, CastExpr) and isinstance(expr.target_type, PrimitiveType) and expr.target_type.name == "int":
            self._add_obligation(_FITS, "fits into 64 bits", expr.span, z3.And(value >= _LO, value <= _HI), state, extra_conds)
            self.owner[id(self._obligations[-1])] = id(expr)
        return value

    def _solve_obligation(self, ob: ProofObligation) -> None:
        if ob.rule != _FITS:
            return
        answers = self.asked.setdefault(self.owner[id(ob)], [])
        self.timeout_ms = min(1000, self.budget.left_ms())
        if self.timeout_ms > 0 and Verifier._solve_obligation(self, ob) is None:
            super()._solve_obligation(ob)
            answers.append(self.queries.pop())
        else:
            answers.append(None)


def fitting(program: Program, budget: Budget) -> tuple[set[int], int]:
    """ids of the `int` operations that both solvers prove to fit on every path, and how many there are."""
    walk = _Fits(program, budget)
    walk.verify()
    candidates = {node: [q for q in answers if q is not None] for node, answers in walk.asked.items() if None not in answers}
    flat = [(node, q) for node, found in candidates.items() for q in found]
    if not flat:
        return set(), len(walk.asked)
    # `requires` queries may stay open without ending the run, which is what an optional proof needs.
    _, replies = ask([Query(q.fn_name, _FITS, q.message, q.line, q.col, q.scripts) for _, q in flat], budget, required=False)
    lost = {node for (node, _), reply in zip(flat, replies) if reply["answer"] != "unsat"}
    return set(candidates) - lost, len(walk.asked)


# ---------------------------------------------------------------------------
# Code
# ---------------------------------------------------------------------------


def _handed_on(stmts: list[Stmt], fns: dict[str, FnDecl], taken: set[tuple[str, str]]) -> Iterator[Expr]:
    """The expressions whose value somebody keeps: another variable, a literal, the caller, or a parameter in `taken`."""
    for node in syntax_nodes(stmts):
        found: list[Expr] = []
        if isinstance(node, (LetStmt, AssignStmt)) or isinstance(node, ReturnStmt) and node.value is not None:
            found = [node.value]
        elif isinstance(node, StructLit):
            found = [value for _, value in node.fields]
        elif isinstance(node, ArrayLit):
            found = list(node.elements)
        elif isinstance(node, MapLit):
            found = [part for entry in node.entries for part in entry]
        elif isinstance(node, CallExpr) and node.callee in ("remove", "get_or"):
            found = [node.args[0 if node.callee == "remove" else 2]]
        elif isinstance(node, CallExpr) and node.callee in fns:
            found = [a for a, p in zip(node.args, fns[node.callee].params) if (node.callee, p.name) in taken]
        while found:
            e = found.pop()
            if isinstance(e, IfExpr):
                found += [e.then_expr, e.else_expr]
            elif isinstance(e, MatchExpr):
                found += [arm.body for arm in e.arms]
            else:
                yield e


def _root(e: Expr) -> Optional[str]:
    while isinstance(e, (FieldExpr, IndexExpr)):
        e = e.target
    return e.name if isinstance(e, VarExpr) else None


class _Ownership:
    """Who keeps a value, and who only looks at it. This decides signatures, so everybody who calls a fast function asks here.

    Whatever it gets wrong, rustc refuses; it cannot change what the code does."""

    def __init__(self, program: Program) -> None:
        self.gen = RustCodegen(program, "", "")
        # (fn, parameter) for what a function keeps, or gives away, at the end. It takes these by value: a caller who does not need
        # the value any more hands it over, and nothing is copied. Everything else is borrowed.
        self.consumed: set[tuple[str, str]] = set()
        while True:
            before = len(self.consumed)
            for fn in self.gen.fns.values():
                looked_at = self.looked_at(fn)
                own = {p.name for p in fn.params if not p.mutable and self._is_big(p.type_ann)} & self.gen._clear_names(fn)
                last = last_uses(fn.body or [], own - self.lent(fn, looked_at))
                self.consumed |= {(fn.name, root) for e in self._handed_on(fn, looked_at.keys()) if id(e) in last and (root := _root(e)) is not None}
            if len(self.consumed) == before:
                return

    def _is_big(self, t: Optional[TypeNode]) -> bool:
        return _is_non_copy_rust(t, self.gen.enums)

    def _handed_on(self, fn: FnDecl, looked_at: Collection[str]) -> Iterator[Expr]:
        """The expressions whose value somebody keeps: another variable, a literal, the caller, or a parameter."""
        for node in syntax_nodes(fn.body or []):
            found: list[Expr] = []
            if isinstance(node, (LetStmt, AssignStmt)) or isinstance(node, ReturnStmt) and node.value is not None:
                found = [] if isinstance(node, LetStmt) and node.name in looked_at else [node.value]
            elif isinstance(node, StructLit):
                found = [value for _, value in node.fields]
            elif isinstance(node, ArrayLit):
                found = list(node.elements)
            elif isinstance(node, MapLit):
                found = [part for entry in node.entries for part in entry]
            elif isinstance(node, CallExpr) and node.callee in ("remove", "get_or"):
                found = [node.args[0 if node.callee == "remove" else 2]]
            elif isinstance(node, CallExpr) and node.callee in self.gen.fns:
                found = [a for a, p in zip(node.args, self.gen.fns[node.callee].params) if (node.callee, p.name) in self.consumed]
            while found:
                e = found.pop()
                if isinstance(e, IfExpr):
                    found += [e.then_expr, e.else_expr]
                elif isinstance(e, MatchExpr):
                    found += [arm.body for arm in e.arms]
                elif self._is_big(getattr(e, "inferred_type", None)):
                    yield e

    @staticmethod
    def lent(fn: FnDecl, looked_at: Collection[str]) -> set[str]:
        """Variables that one of those refers to. They have to stay where they are."""
        return {root for s in _declared(fn.body or []) if s.name in looked_at and (root := _root(s.value)) is not None}

    def looked_at(self, fn: FnDecl) -> dict[str, TypeNode]:
        """Variables that nobody writes or keeps, and that get a part of something that is never written either. A reference will do."""
        clear = self.gen._clear_names(fn)
        still = {p.name for p in fn.params if not p.mutable} & clear
        found: dict[str, TypeNode] = {}
        for s in _declared(fn.body or []):
            if s.mutable or s.name not in clear:
                continue
            t = s.type_ann or s.inferred_type
            if t is not None and self._is_big(t) and _root(s.value) in still:
                found[s.name] = t
            still.add(s.name)
        while kept := {root for e in self._handed_on(fn, found.keys()) if not isinstance(e, IndexExpr) and (root := _root(e)) in found}:
            for name in kept:
                del found[name]
        return found


def consumed(program: Program) -> set[tuple[str, str]]:
    return _Ownership(program).consumed


class ProvedRustCodegen(RustCodegen):
    """`elide=False` keeps every run-time check and only borrows; the benchmark uses it to tell the two effects apart."""

    def __init__(self, program: Program, fits: set[int], prefix: str = "proved_", elide: bool = True, *, no_std: bool = False) -> None:
        super().__init__(program, "", "", no_std=no_std)
        self.fits, self.prefix, self.elide = fits, prefix, elide
        self.count = {"array accesses": 0, "fixed-width operations": 0, "int operations": 0, "copies avoided": 0}
        self._slice_params: set[str] = set()
        self._only_looked_at: dict[str, TypeNode] = {}
        self._slices = self._keep_their_length()
        self._ownership = _Ownership(program)
        self._consumed = self._ownership.consumed

    def _keep_their_length(self) -> set[tuple[str, str]]:
        """(fn, mut parameter) for arrays of which only items change. A slice is enough for them: one step less to every item."""
        found = {(fn.name, p.name) for fn in self.fns.values() for p in fn.params if p.mutable and isinstance(p.type_ann, ArrayType)}
        while True:
            lost = set()
            for fn in self.fns.values():
                clear = self._clear_names(fn)
                for node in syntax_nodes(fn.body or []):
                    if isinstance(node, AssignStmt) and isinstance(node.target, VarExpr):
                        lost.add((fn.name, node.target.name))
                    elif isinstance(node, CallExpr) and node.callee in self.fns:
                        for arg, p in zip(node.args, self.fns[node.callee].params):
                            if p.mutable and isinstance(arg, VarExpr) and (node.callee, p.name) not in found:
                                lost.add((fn.name, arg.name))
                lost |= {(fn.name, p.name) for p in fn.params if p.name not in clear}
            if not lost & found:
                return found
            found -= lost

    def generate(self) -> str:
        self.lines = []
        for fn in self.fns.values():
            self._emit_fn(fn)
        return "\n".join(self.lines).rstrip() + "\n"

    def signature(self, fn: FnDecl) -> str:
        parts = []
        for p in fn.params:
            if (fn.name, p.name) in self._slices and isinstance(p.type_ann, ArrayType):
                parts.append(f"{self._rs_var(p.name)}: &mut [{self._rs_type(p.type_ann.elem)}]")
            elif p.mutable:
                parts.append(f"{self._rs_var(p.name)}: &mut {self._rs_type(p.type_ann)}")
            elif (fn.name, p.name) in self._consumed:
                parts.append(f"{self._rs_var(p.name)}: {self._rs_type(p.type_ann)}")
            elif isinstance(p.type_ann, ArrayType):
                # Zero-copy read-only slice borrowing (&[T] accepts &Vec<T>, &[T; N], and subslices without heap allocation)
                parts.append(f"{self._rs_var(p.name)}: &[{self._rs_type(p.type_ann.elem)}]")
            else:
                borrow = "&" if _is_non_copy_rust(p.type_ann, self.enums) else ""
                parts.append(f"{self._rs_var(p.name)}: {borrow}{self._rs_type(p.type_ann)}")
        ret = "" if _is_void(fn.return_type) else f" -> {self._rs_type(fn.return_type)}"
        return f"pub unsafe fn {self.prefix}{fn.name}({', '.join(parts)}){ret}"

    def _emit_fn(self, fn: FnDecl) -> None:
        assert fn.body is not None
        own = {p.name for p in fn.params if (fn.name, p.name) in self._consumed}
        self._current_ref_params = {p.name for p in fn.params if p.mutable or _is_non_copy_rust(p.type_ann, self.enums)} - own
        self._slice_params = {p.name for p in fn.params if isinstance(p.type_ann, ArrayType) and (not p.mutable or (fn.name, p.name) in self._slices)} - own
        self._only_looked_at = self._ownership.looked_at(fn)
        self._current_ref_params |= self._only_looked_at.keys()
        self._slice_params |= {name for name, t in self._only_looked_at.items() if isinstance(t, ArrayType)}
        self._moved = last_uses(fn.body, self._clear_names(fn) - self._current_ref_params - _Ownership.lent(fn, self._only_looked_at))
        self.lines += [f"/// `{fn.name}` without the run-time checks that were proved to be superfluous.", "///", "/// # Safety",
                       "/// The caller guarantees:" if fn.requires else "/// Safe for every argument."]
        self.lines += [f"/// - `{format_expr(r)}`" for r in fn.requires]
        self.lines.append(self.signature(fn) + " { unsafe {")
        for st in fn.body:
            self._emit_stmt(st, indent=1)
        self.lines += ["} }", ""]

    def _emit_stmt(self, stmt: Stmt, indent: int) -> None:
        if isinstance(stmt, LetStmt) and stmt.name in self._only_looked_at:
            t = self._only_looked_at[stmt.name]
            shown = f"[{self._rs_type(t.elem)}]" if isinstance(t, ArrayType) else self._rs_type(t)
            self.count["copies avoided"] += 1
            self.lines.append(f"{'    ' * indent}let {self._rs_var(stmt.name)}: &{shown} = &{self._emit_place(stmt.value)};")
            return
        super()._emit_stmt(stmt, indent)

    def _at(self, base: str, index: str, mutable: bool) -> str:
        if not self.elide:
            return f"{base}[{index}]"
        self.count["array accesses"] += 1
        return f"(*{base}.get_unchecked{'_mut' if mutable else ''}({index}))"

    def _emit_lvalue(self, target: Expr, indices: list[str] | None = None) -> str:
        if isinstance(target, IndexExpr) and isinstance(getattr(target.target, "inferred_type", None), ArrayType):
            assert indices is not None
            base = self._emit_lvalue(target.target, indices)
            indices.append(f"({self._emit_expr(target.index)}) as {_RS_USIZE}")
            return self._at(base, f"_zeta_idx_{len(indices) - 1}", True)
        return super()._emit_lvalue(target, indices)

    def _emit_place(self, expr: Expr) -> str:
        if isinstance(expr, IndexExpr) and isinstance(getattr(expr.target, "inferred_type", None), ArrayType):
            return self._at(self._emit_place(expr.target), f"({self._emit_expr(expr.index)}) as {_RS_USIZE}", False)
        return super()._emit_place(expr)

    def _emit_expr(self, expr: Expr) -> str:
        t = getattr(expr, "inferred_type", None)
        name = t.name if isinstance(t, PrimitiveType) else None
        if self.elide and self._literal_value(expr) is None:
            if isinstance(expr, BinOp) and expr.op in ("+", "-", "*", "/", "%") and name is not None:
                if name != "int" or id(expr) in self.fits:
                    self.count["int operations" if name == "int" else "fixed-width operations"] += 1
                    return self._arithmetic(expr.op, self._emit_expr(expr.left), self._emit_expr(expr.right), "i64" if name == "int" else name)
            if isinstance(expr, UnaryOp) and expr.op == "-" and id(expr) in self.fits:
                self.count["int operations"] += 1
                return self._arithmetic("-", "0i64", self._emit_expr(expr.operand), "i64")
            if isinstance(expr, CastExpr) and id(expr) in self.fits:
                self.count["int operations"] += 1
                return f"(({self._emit_expr(expr.expr)}) as {self._rs_type(expr.target_type)})"
        if isinstance(expr, VarExpr) and expr.name in self._slice_params:
            return f"({self._rs_var(expr.name)}).to_vec()"
        if isinstance(expr, CallExpr) and expr.callee not in BUILTIN_CALLS:
            return self._call(expr)
        return super()._emit_expr(expr)

    def _arithmetic(self, op: str, left: str, right: str, name: str) -> str:
        method = {"+": "unchecked_add", "-": "unchecked_sub", "*": "unchecked_mul"}.get(op)
        if method is not None:
            return f"({left}).{method}({right})"
        root = "::core::" if self.no_std else "::std::"
        t = f"{root}primitive::{name}"
        overflow = f" && !(_zeta_l == {t}::MIN && _zeta_r == -1)" if name in ("i32", "i64") else ""
        return f"({{ let _zeta_l: {t} = {left}; let _zeta_r: {t} = {right}; {root}hint::assert_unchecked(_zeta_r != 0{overflow}); _zeta_l {op} _zeta_r }})"

    def _call(self, expr: CallExpr) -> str:
        callee = self.fns[expr.callee]
        name = f"self::{self.prefix}{expr.callee}"
        written = {_root(a) for a, p in zip(expr.args, callee.params) if p.mutable}
        setup, args = [], []
        for i, (arg, param) in enumerate(zip(expr.args, callee.params)):
            if param.mutable:
                args.append(f"&mut {self._emit_lvalue(arg)}")
            elif (expr.callee, param.name) in self._consumed or not _is_non_copy_rust(param.type_ann, self.enums):
                setup.append(f"let _zeta_arg_{i} = {self._emit_expr(arg)};")
                args.append(f"_zeta_arg_{i}")
            elif isinstance(arg, (VarExpr, FieldExpr, IndexExpr)) and _root(arg) not in written:
                self.count["copies avoided"] += 1
                args.append(f"&{self._emit_place(arg)}")
            else:  # the callee may write to the very thing this argument was read from
                setup.append(f"let _zeta_arg_{i} = {self._emit_expr(arg)};")
                args.append(f"&_zeta_arg_{i}")
        return "({ " + " ".join([*setup, f"{name}({', '.join(args)})"]) + " })"


def proved_rust(ctx: PluginContext) -> PluginOutput:
    program = ctx.program
    span = Span(1, 1)
    if ctx.data["target"] not in ("rust", "rust-crate", "wasm"):
        return PluginOutput([Finding("ERROR", "PROVED_RUST_ONLY", "proved-rust needs a Rust target (--target rust|rust-crate|wasm)", None, span.line, span.col)])
    declared = {it.name for it in program.items if isinstance(it, (FnDecl, StructDecl, EnumDecl))}
    findings = [Finding("ERROR", "PROVED_NAME_COLLISION", f"'{proved_name(name)}' is already declared", name)
                for name in sorted(declared) if proved_name(name) in declared]
    if findings:
        return PluginOutput(findings)
    try:
        fits, asked = fitting(program, ctx.budget)
    except (NotPrintable, NoSolver) as exc:
        return PluginOutput([Finding("ERROR", "CROSS_CHECK_UNAVAILABLE", str(exc))])
    gen = ProvedRustCodegen(program, fits, no_std=bool(ctx.data.get("no_std", False)))
    code = gen.generate()
    return PluginOutput(details={"functions": {name: proved_name(name) for name in gen.fns}, "takes_by_value": sorted(map(".".join, gen._consumed)), "without_check": gen.count,
                                 "int_operations_with_check": asked - len(fits)}, code=code)
