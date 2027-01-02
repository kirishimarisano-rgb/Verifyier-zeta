"""Built-in contract plugins: frame-check, ambiguity-check and golden-cases.

They ask what a contract still permits, not whether one implementation meets it:
  - frame-check:     which `mut` fields may silently change?
  - ambiguity-check: can one input have two different legal outcomes?
  - golden-cases:    does the contract agree with outcomes a person wrote down?

Soundness rules. UNSAT of the full query is the only way to clear a contract. A counterexample is always
rebuilt from plain values and checked against the unmodified contract before it is reported. Everything
else is `unknown` and blocks.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from typing import Any, Iterable, Mapping, Optional

import z3

from zeta.ast_nodes import INT_BOUNDS, ArrayType, CallExpr, Expr, FnDecl, MapType, PrimitiveType, SpecFnDecl, StructDecl, StructType, TypeNode, type_to_str
from zeta.auditor import MAX_CONCRETE_ARRAY, _blank, _has_array as has_items, _symbolic
from zeta.cases import MISSING, GoldenCase
from zeta.instances import _parts, limit_work
from zeta.plugins import Budget, Finding, PluginContext, PluginOutput
from zeta.pretty import format_expr
from zeta.typecheck import TypeChecker, typecheck_program
from zeta.verifier import Z3TypeRegistry, eval_spec_expr

# Array lengths tried first. They find most counterexamples at once, because every element is then a plain variable.
SMALL_SIZES = (1, 2, 0, 3, 4)
MAX_CASE_ARRAY = 4096
MAX_LONG_ARRAY = 400  # of equal items, where nothing shorter will do

Values = dict[str, Any]
Typed = list[tuple[z3.ExprRef, TypeNode]]


class ValueMismatch(ValueError):
    """A concrete value does not belong to its declared type."""


def map_key(text: Any, t: TypeNode) -> Any:
    """JSON writes every key of an object as text. Anything that is not exactly how a key is written stays as it is."""
    if isinstance(t, PrimitiveType) and isinstance(text, str):
        if t.name == "bool":
            return {"true": True, "false": False}.get(text, text)
        if re.fullmatch(r"0|-?[1-9][0-9]{0,999}", text):
            return int(text)
    return text


def with_typed_keys(value: Any, t: TypeNode, structs: Mapping[str, StructDecl]) -> Any:
    """A plain value that was read from JSON, with the keys of its maps as plain values of their type."""
    if isinstance(t, MapType) and isinstance(value, dict):
        return {map_key(k, t.key): with_typed_keys(v, t.val, structs) for k, v in value.items()}
    if isinstance(t, ArrayType) and isinstance(value, list):
        return [with_typed_keys(v, t.elem, structs) for v in value]
    if isinstance(t, StructType) and t.name in structs and isinstance(value, dict):
        types = {f.name: f.type_ann for f in structs[t.name].fields}
        return {k: with_typed_keys(v, types[k], structs) if k in types else v for k, v in value.items()}
    return value


def with_text_keys(value: Any) -> Any:
    """The reverse: how a plain value is written in JSON, whatever order its entries were made in."""
    if isinstance(value, dict):
        return {k if isinstance(k, str) else json.dumps(k): with_text_keys(v) for k, v in value.items()}
    return [with_text_keys(v) for v in value] if isinstance(value, list) else value


def equals(term: z3.ExprRef, value: int | bool | str) -> z3.BoolRef:
    """`term` is this number or flag, or this value of an enum, such as 'State::Open'."""
    if not isinstance(value, str):
        return term == value
    sort = term.sort()
    if isinstance(sort, z3.DatatypeSortRef):
        for i in range(sort.num_constructors()):
            if sort.constructor(i).name() == f"var_{value.rpartition('::')[2]}":
                return term == sort.constructor(i)()
    raise ValueMismatch(f"{value!r} is no value of {sort}")


def to_z3(reg: Z3TypeRegistry, value: Any, t: TypeNode, where: str) -> z3.ExprRef:
    """The one canonical term for a plain value (bool, int, list or dict). Raises ValueMismatch."""
    def mismatch(why: str) -> ValueMismatch:
        return ValueMismatch(f"{where} must be {type_to_str(t)}, {why}")

    if isinstance(t, PrimitiveType) and t.name == "bool":
        if not isinstance(value, bool):
            raise mismatch(f"got {value!r:.60}")
        return z3.BoolVal(value)
    if isinstance(t, PrimitiveType):
        if not isinstance(value, int) or isinstance(value, bool):
            raise mismatch(f"got {value!r:.60}")
        lo, hi = INT_BOUNDS.get(t.name, (value, value))
        if not lo <= value <= hi:
            raise mismatch(f"but {value} is outside {lo}..{hi}")
        return z3.IntVal(value)
    if isinstance(t, ArrayType):
        if not isinstance(value, list):
            raise mismatch(f"got {value!r:.60}")
        if len(value) > MAX_CASE_ARRAY:
            raise mismatch(f"but it has more than {MAX_CASE_ARRAY} elements")
        data = z3.K(z3.IntSort(), reg.default_value(t.elem))
        for i, item in enumerate(value):
            data = z3.Store(data, i, to_z3(reg, item, t.elem, f"{where}[{i}]"))
        return reg.array_sort_info(t).ctor(data, z3.IntVal(len(value)))
    if isinstance(t, MapType):
        if not isinstance(value, dict):
            raise mismatch(f"got {value!r:.60}")
        if len(value) > MAX_CASE_ARRAY:
            raise mismatch(f"but it has more than {MAX_CASE_ARRAY} entries")
        minfo, made = reg.map_sort_info(t), reg.default_value(t)
        for key, item in value.items():
            at = f"{where}[{key}]"
            made = minfo.put(made, to_z3(reg, map_key(key, t.key), t.key, f"the key {at}"), to_z3(reg, item, t.val, at))
        return made
    assert isinstance(t, StructType)
    if t.name in reg.enums:
        einfo = reg.enum_sort_info(t.name)
        prefix = f"{t.name}::"
        if not isinstance(value, str) or not value.startswith(prefix) or value[len(prefix):] not in einfo.ctors:
            raise mismatch(f"got {value!r:.60}")
        return einfo.ctors[value[len(prefix):]]
    info = reg.struct_sort_info(t.name)
    names = [f.name for f in info.decl.fields]
    if not isinstance(value, dict):
        raise mismatch(f"got {value!r:.60}")
    if value.keys() != set(names):
        raise mismatch(f"which has exactly the fields {', '.join(names) or '(none)'}")
    if not names:
        return reg.default_value(t)
    return info.ctor(*[to_z3(reg, value[f.name], f.type_ann, f"{where}.{f.name}") for f in info.decl.fields])


def from_model(reg: Z3TypeRegistry, model: z3.ModelRef, term: z3.ExprRef, t: TypeNode) -> Any:
    """Read a term out of a model as a plain value. Raises ValueMismatch when it has no small literal form.

    The parts are found by position, so the term may come from another z3 context than the registry."""
    part = lambda i: term.sort().accessor(0, i)(term)  # noqa: E731
    if isinstance(t, ArrayType):
        data, length = part(0), from_model(reg, model, part(1), PrimitiveType("int", t.span))
        if not 0 <= length <= MAX_CONCRETE_ARRAY:
            raise ValueMismatch(f"array of length {length}")
        return [from_model(reg, model, z3.Select(data, i), t.elem) for i in range(length)]
    if isinstance(t, MapType):
        entry = term.sort().range()
        keys, others = reg._map_entries(model, term, t)
        if others or len(keys) > MAX_CONCRETE_ARRAY:
            raise ValueMismatch("a map without end")
        there = [k for k in keys if z3.is_true(model.eval(entry.recognizer(1)(z3.Select(term, k)), model_completion=True))]
        found = {from_model(reg, model, k, t.key): from_model(reg, model, entry.accessor(1, 0)(z3.Select(term, k)), t.val) for k in there}
        return dict(sorted(found.items()))
    if isinstance(t, StructType):
        if t.name in reg.enums:
            ev = model.eval(term, model_completion=True)
            sort = term.sort()
            variants = reg.enums[t.name].variants
            for idx, vname in enumerate(variants):
                if z3.is_true(model.eval(ev == sort.constructor(idx)(), model_completion=True)):
                    return f"{t.name}::{vname}"
            raise ValueMismatch(f"no enum variant for {ev.sexpr()[:60]}")
        return {f.name: from_model(reg, model, part(i), f.type_ann) for i, f in enumerate(reg.structs[t.name].fields)}
    value = model.eval(term, model_completion=True)
    if z3.is_true(value) or z3.is_false(value):
        return z3.is_true(value)
    if z3.is_int_value(value) and len(value.as_string()) < 4000:
        return value.as_long()
    raise ValueMismatch(f"no literal value for {value.sexpr()[:60]}")


def differ(reg: Z3TypeRegistry, a: z3.ExprRef, b: z3.ExprRef, t: TypeNode) -> z3.BoolRef:
    """Observably different: a scalar, a length or an element inside the bounds. Never data outside them.

    Array positions are fresh constants, so the formula may only be asserted, not negated.
    """
    if isinstance(t, ArrayType):
        info = reg.array_sort_info(t)
        k = z3.Int(reg.fresh_name("differs_at"))
        return z3.Or(info.len_acc(a) != info.len_acc(b), z3.And(
            0 <= k, k < info.len_acc(a), k < info.len_acc(b),
            differ(reg, z3.Select(info.data_acc(a), k), z3.Select(info.data_acc(b), k), t.elem)))
    if isinstance(t, MapType):
        minfo = reg.map_sort_info(t)
        key = reg.fresh_const(reg.fresh_name("differs_at"), t.key)
        return z3.And(*reg.type_bounds(key, t.key), z3.Or(
            minfo.has(a, key) != minfo.has(b, key),
            z3.And(minfo.has(a, key), minfo.has(b, key), differ(reg, minfo.get(a, key), minfo.get(b, key), t.val))))
    if isinstance(t, StructType):
        if t.name in reg.enums:
            return a != b
        info = reg.struct_sort_info(t.name)
        return z3.Or(*[differ(reg, info.accessors[f.name](a), info.accessors[f.name](b), f.type_ann) for f in info.decl.fields])
    return a != b


@dataclass(frozen=True)
class Leaf:
    """One independently settable part of a `mut` parameter: a scalar or array, reached through struct fields."""

    param: str
    path: tuple[str, ...]
    type_ann: TypeNode

    @property
    def label(self) -> str:
        return ".".join((self.param, *self.path))

    def read(self, values: Values) -> Any:
        value = values[self.param]
        for name in self.path:
            value = value[name]
        return value


Outcome = dict[str, z3.ExprRef]  # `result` and the state of each `mut` parameter after the call


def _called(expr: Expr, spec_fns: dict[str, SpecFnDecl]) -> set[str]:
    """The spec fns that are needed to know what this expression means, also those that are only called by others."""
    found: set[str] = set()
    todo: list[Any] = [expr]
    while todo:
        node = todo.pop()
        if isinstance(node, (list, tuple)):
            todo += node
        elif isinstance(node, (Expr, SpecFnDecl)):
            if isinstance(node, CallExpr) and node.callee in spec_fns and node.callee not in found:
                found.add(node.callee)
                todo.append(spec_fns[node.callee])
            todo += vars(node).values()
    return found


class ContractModel:
    """The contract of one fn over symbolic inputs. A changed version of it can be put `beside` it, over the same inputs."""

    def __init__(self, fn: FnDecl, checker: TypeChecker, reg: Z3TypeRegistry, beside: Optional[ContractModel] = None) -> None:
        self.fn, self.reg, self.spec_fns = fn, reg, checker.spec_fns
        # What was translated once. The objects behind the ids are kept, so no id can come to mean something else.
        self._known: dict[tuple[Any, ...], tuple[z3.BoolRef, Any]] = beside._known if beside else {}
        self._helpers: dict[int, tuple[Expr, tuple[int, ...]]] = {}
        self.param_types = {p.name: p.type_ann for p in fn.params}
        self.inputs = beside.inputs if beside else {
            name: reg.fresh_const(reg.fresh_name(f"in_{name}"), t) for name, t in self.param_types.items()}
        self.output_types = {p.name: p.type_ann for p in fn.params if p.mutable}
        self.returns_value = not (isinstance(fn.return_type, PrimitiveType) and fn.return_type.name == "void")
        if self.returns_value:
            self.output_types["result"] = fn.return_type
        self.after = beside.after if beside else self.outcome("post")  # for questions about one outcome
        self.requires = z3.And(*[self.clause(r, self.inputs, self.inputs) for r in fn.requires])

    def clause(self, expr: Expr, env: Outcome, old: Outcome, checks: Optional[list[z3.BoolRef]] = None) -> z3.BoolRef:
        if checks is not None:
            return self._translated(expr, env, old, checks)
        if id(expr) not in self._helpers:
            self._helpers[id(expr)] = expr, tuple(sorted(id(self.spec_fns[name]) for name in _called(expr, self.spec_fns)))
        key = (id(expr), self._helpers[id(expr)][1], *((name, term.get_id()) for scope in (env, old) for name, term in scope.items()), len(old))
        if key not in self._known:
            self._known[key] = self._translated(expr, env, old, None), (expr, self.spec_fns, list(env.values()), list(old.values()))
        return self._known[key][0]

    def _translated(self, expr: Expr, env: Outcome, old: Outcome, checks: Optional[list[z3.BoolRef]]) -> z3.BoolRef:
        return eval_spec_expr(expr, env, old, {**self.param_types, "result": self.fn.return_type}, self.reg, self.spec_fns, checks)

    def outcome(self, label: str) -> Outcome:
        return {name: self.reg.fresh_const(self.reg.fresh_name(f"{label}_{name}"), t) for name, t in self.output_types.items()}

    def ensures(self, outcome: Outcome, inputs: Optional[Outcome] = None) -> z3.BoolRef:
        inputs = self.inputs if inputs is None else inputs
        return z3.And(*[self.clause(e, {**inputs, **outcome}, inputs) for e in self.fn.ensures])

    def typed(self, terms: Outcome) -> Typed:
        types = {**self.param_types, **self.output_types}
        return [(term, types[name]) for name, term in terms.items()]

    def leaves(self) -> list[Leaf]:
        found: list[Leaf] = []

        def visit(param: str, path: tuple[str, ...], t: TypeNode) -> None:
            if isinstance(t, StructType) and t.name not in self.reg.enums:
                for f in self.reg.struct_sort_info(t.name).decl.fields:
                    visit(param, (*path, f.name), f.type_ann)
            else:
                found.append(Leaf(param, path, t))

        for p in self.fn.params:
            if p.mutable:
                visit(p.name, (), p.type_ann)
        return found

    def get(self, terms: Outcome, leaf: Leaf) -> z3.ExprRef:
        term, t = terms[leaf.param], self.param_types[leaf.param]
        for name in leaf.path:
            info = self.reg.struct_sort_info(t.name)
            term, t = info.accessors[name](term), next(f.type_ann for f in info.decl.fields if f.name == name)
        return term

    def replace(self, terms: Outcome, leaf: Leaf, new: z3.ExprRef) -> Outcome:
        def rebuild(term: z3.ExprRef, t: TypeNode, path: tuple[str, ...]) -> z3.ExprRef:
            if not path:
                return new
            info = self.reg.struct_sort_info(t.name)
            return info.ctor(*[
                rebuild(info.accessors[f.name](term), f.type_ann, path[1:]) if f.name == path[0] else info.accessors[f.name](term)
                for f in info.decl.fields])

        return {**terms, leaf.param: rebuild(terms[leaf.param], self.param_types[leaf.param], leaf.path)}


def _solver(timeout_ms: float, *claims: z3.BoolRef) -> z3.Solver:
    solver = z3.Solver()
    solver.set("timeout", max(1, int(timeout_ms)))
    solver.add(*claims)
    return solver


def _scalars(reg: Z3TypeRegistry, term: z3.ExprRef, t: TypeNode) -> list[z3.ExprRef]:
    if isinstance(t, StructType) and t.name not in reg.enums:
        info = reg.struct_sort_info(t.name)
        return [s for f in info.decl.fields for s in _scalars(reg, info.accessors[f.name](term), f.type_ann)]
    return [term] if isinstance(t, PrimitiveType) else []


def _readable_model(solver: z3.Solver, scalars: list[z3.ExprRef]) -> z3.ModelRef:
    """The solver just answered sat. Prefer a model with small numbers, because people have to read it."""
    model = solver.model()
    for limit in (10, 1000, 1_000_000):
        solver.push()
        solver.add(*[z3.And(-limit <= s, s <= limit) for s in scalars if z3.is_int(s)])
        if solver.check() == z3.sat:
            return solver.model()
        solver.pop()
    return model


def _in_small(reg: Z3TypeRegistry, variables: Typed, claims: list[z3.BoolRef], size: int) -> tuple[list[tuple[z3.ExprRef, z3.ExprRef]], Typed, list[z3.BoolRef]]:
    """The claims about arrays and maps with this many items and nothing else unknown but these items."""
    leaves: Typed = []
    shape = [(v, _symbolic(reg, _blank(reg, t, size), t, leaves)) for v, t in variables]
    return shape, leaves, [b for leaf, t in leaves for b in reg.type_bounds(leaf, t)] + [z3.simplify(z3.substitute(c, *shape)) for c in claims]


FEW_ITEMS = -1  # in place of a strategy of the solver: an example with a few items is an example


def fits_in_small(reg: Z3TypeRegistry, variables: Typed, claims: list[z3.BoolRef], ms: int) -> bool:
    """Do small maps satisfy the claims? False means nothing. Nobody has to invent a map with infinitely many keys for it."""
    for size in (1, 2, 0, 3):
        solver = z3.Solver()
        limit_work(solver, ms)
        solver.add(*_in_small(reg, variables, claims, size)[2])
        if solver.check() == z3.sat:
            return True
    return False


@dataclass(frozen=True)
class Alike:
    """An array of equal items, however long it is."""

    item: Any
    length: int


def written_out(value: Any, most: Optional[int] = None) -> Any:
    """The same as plain values, with at most this many items in each array."""
    if isinstance(value, Alike):
        return [written_out(value.item, most) for _ in range(value.length if most is None else min(value.length, most))]
    return {k: written_out(v, most) for k, v in value.items()} if isinstance(value, dict) else value


def find_alike(reg: Z3TypeRegistry, variables: Typed, claims: list[z3.BoolRef], ms: int, unknown: Typed = ()) -> Optional[list[Any]]:
    """Values for the variables, with every array an Alike. One item and a length are all there is to find, so a thousand items are
    no harder than one. None means nothing. What satisfies the claims together with the values may also need the `unknown` ones."""
    leaves: Typed = []

    def shape(t: TypeNode) -> z3.ExprRef:
        if isinstance(t, ArrayType):
            leaves.append((z3.Int(reg.fresh_name("length")), PrimitiveType("u64", t.span)))
            length = leaves[-1][0]
            return reg.array_sort_info(t).ctor(z3.K(z3.IntSort(), shape(t.elem)), length)
        if isinstance(t, StructType) and t.name not in reg.enums and (info := reg.struct_sort_info(t.name)).decl.fields:
            return info.ctor(*[shape(f.type_ann) for f in info.decl.fields])
        leaves.append((reg.fresh_const(reg.fresh_name("alike"), t), t))
        return leaves[-1][0]

    def read(model: z3.ModelRef, term: z3.ExprRef, t: TypeNode) -> Any:
        part = lambda i: term.sort().accessor(0, i)(term)  # noqa: E731
        if isinstance(t, ArrayType):
            return Alike(read(model, z3.Select(part(0), 0), t.elem), from_model(reg, model, part(1), PrimitiveType("int", t.span)))
        if isinstance(t, StructType) and t.name not in reg.enums:
            return {f.name: read(model, part(i), f.type_ann) for i, f in enumerate(reg.structs[t.name].fields)}
        return from_model(reg, model, term, t)

    shapes = [(v, shape(t)) for v, t in variables]
    solver = z3.Solver()
    limit_work(solver, ms)
    solver.add(*[b for v, t in [*leaves, *unknown] for b in reg.type_bounds(v, t)], *[z3.simplify(z3.substitute(c, *shapes)) for c in claims])
    if solver.check() != z3.sat:
        return None
    model = _readable_model(solver, [v for v, _ in leaves])
    try:
        return [read(model, term, t) for (_, term), (_, t) in zip(shapes, variables)]
    except ValueMismatch:
        return None


def find(reg: Z3TypeRegistry, variables: Typed, claims: list[z3.BoolRef], budget: Budget) -> list[Any] | z3.CheckSatResult:
    """Plain values for `variables` that satisfy `claims`, z3.unsat when provably none exist, or z3.unknown."""
    def confirmed(model: z3.ModelRef, terms: Iterable[z3.ExprRef]) -> Optional[list[Any]]:
        # Models of quantified formulas and of nested element ranges are only candidates.
        try:
            values = [from_model(reg, model, term, t) for term, (_, t) in zip(terms, variables)]
            constants = [(v, to_z3(reg, value, t, "value")) for value, (v, t) in zip(values, variables)]
        except ValueMismatch:
            return None
        exact = _solver(budget.left_ms(), *[z3.simplify(z3.substitute(c, *constants)) if constants else c for c in claims])
        return values if exact.check() == z3.sat else None

    has_arrays = any(has_items(reg, t) for _, t in variables)
    if has_arrays:
        for size in SMALL_SIZES:
            shape, leaves, small = _in_small(reg, variables, claims, size)
            solver = _solver(budget.left_ms() / 8, *small)
            if solver.check() == z3.sat:
                model = _readable_model(solver, [leaf for leaf, _ in leaves])
                if (values := confirmed(model, [filled for _, filled in shape])) is not None:
                    return values

    bounds = [b for v, t in variables for b in reg.type_bounds(v, t)]
    short = [h for v, t in variables for h in _short_arrays(reg, v, t)]
    # Only the first query decides "none exist". The second is stronger, so it can only add a witness.
    for extra in ([], short) if has_arrays else ([],):
        if budget.left_ms() <= 0:
            break
        solver = _solver(budget.left_ms() / 2 if has_arrays else budget.left_ms(), *bounds, *claims, *extra)
        answer = solver.check()
        if answer == z3.unsat and not extra:
            return z3.unsat
        if answer == z3.sat:
            model = _readable_model(solver, [s for v, t in variables for s in _scalars(reg, v, t)])
            if (values := confirmed(model, [v for v, _ in variables])) is not None:
                return values
    # Something that takes more items than a model is read with.
    if has_arrays and budget.left_ms() > 0 and any(z3.is_int_value(p) and p.as_long() > max(SMALL_SIZES) for p in _parts(claims)):
        long = [reg.array_sort_info(t).len_acc(v) <= MAX_LONG_ARRAY for v, t in variables if isinstance(t, ArrayType)]
        if (alike := find_alike(reg, variables, [*claims, *long], min(1000, int(budget.left_ms())))) is not None and all(map(_is_short, alike)):
            values = [written_out(v) for v in alike]
            try:
                constants = [(v, to_z3(reg, value, t, "value")) for value, (v, t) in zip(values, variables)]
            except ValueMismatch:
                return z3.unknown
            if _solver(budget.left_ms(), *[z3.simplify(z3.substitute(c, *constants)) for c in claims]).check() == z3.sat:
                return values
    return z3.unknown


def _is_short(value: Any, factor: int = 1) -> bool:
    if isinstance(value, Alike):
        return factor * value.length <= MAX_LONG_ARRAY and _is_short(value.item, factor * value.length)
    return all(_is_short(v, factor) for v in value.values()) if isinstance(value, dict) else True


def _short_arrays(reg: Z3TypeRegistry, term: z3.ExprRef, t: TypeNode) -> list[z3.BoolRef]:
    if isinstance(t, ArrayType):
        return [reg.array_sort_info(t).len_acc(term) <= max(SMALL_SIZES)]
    if isinstance(t, StructType) and t.name not in reg.enums:
        info = reg.struct_sort_info(t.name)
        return [h for f in info.decl.fields for h in _short_arrays(reg, info.accessors[f.name](term), f.type_ann)]
    return []


def _shown(outputs: Values) -> dict[str, Any]:
    """Outputs in the layout of a golden case, so a counterexample can be pasted into a case file."""
    shown: dict[str, Any] = {}
    if "result" in outputs:
        shown["result"] = outputs["result"]
    if mut := {name: value for name, value in outputs.items() if name != "result"}:
        shown["mut"] = mut
    return shown


def _differences(a: Any, b: Any, where: str) -> list[tuple[str, Any, Any]]:
    if isinstance(a, dict) and a.keys() == b.keys():
        return [d for name in a for d in _differences(a[name], b[name], f"{where}.{name}" if str(name).isidentifier() else f"{where}[{name}]")]
    return [(where, a, b)] if a != b else []


def _text(value: Any) -> str:
    text = json.dumps(value)
    return text if len(text) <= 80 else text[:77] + "..."


def _models(ctx: PluginContext) -> list[ContractModel]:
    checker = typecheck_program(ctx.program)
    reg = Z3TypeRegistry.of(checker)
    return [ContractModel(fn, checker, reg) for fn in checker.fns.values()]


# ---------------------------------------------------------------------------
# frame-check
# ---------------------------------------------------------------------------


def frame_check(ctx: PluginContext) -> PluginOutput:
    """Find parts of `mut` parameters that ensures leaves free."""
    output = PluginOutput(details={"functions": {}})
    models = [m for m in _models(ctx) if m.leaves()]
    for i, model in enumerate(models):
        output.details["functions"][model.fn.name] = _frame_function(model, ctx.budget.share(len(models) - i), output.findings)
    return output


def _frame_function(model: ContractModel, budget: Budget, findings: list[Finding]) -> dict[str, str]:
    fn, reg, leaves = model.fn, model.reg, model.leaves()

    def report(severity: str, rule: str, message: str, evidence: Optional[dict[str, Any]] = None) -> None:
        findings.append(Finding(severity, rule, message, fn.name, fn.span.line, fn.span.col, evidence))

    def two_states(varied: list[Leaf], fixed: list[Leaf], budget: Budget) -> tuple[Values, Values, Values] | z3.CheckSatResult:
        """One input and result with two legal final states that differ in `varied` and agree on `fixed`."""
        a = model.outcome("a")
        moved = {name: term for name, term in model.outcome("b").items() if name != "result"}
        b = {**a, **moved}
        claims = [model.requires, model.ensures(a), model.ensures(b),
                  *[model.get(a, leaf) == model.get(b, leaf) for leaf in fixed],
                  z3.Or(*[differ(reg, model.get(a, leaf), model.get(b, leaf), leaf.type_ann) for leaf in varied])]
        found = find(reg, model.typed(model.inputs) + model.typed(a) + model.typed(moved), claims, budget)
        if not isinstance(found, list):
            return found
        n, m = len(model.inputs), len(a)
        first = dict(zip(a, found[n:n + m]))
        return dict(zip(model.inputs, found)), first, {**first, **dict(zip(moved, found[n + m:]))}

    # Usually one query clears every field: with input and result fixed, only one final state is legal.
    together = two_states(leaves, [], budget.share(2))
    if together == z3.unsat:
        return {leaf.label: "locked" for leaf in leaves}

    status: dict[str, str] = {}
    for i, leaf in enumerate(leaves):
        found = _free_leaf(model, leaf, budget.share(len(leaves) - i + 1))
        if found == z3.unsat:
            status[leaf.label] = "locked"
        elif not isinstance(found, dict):
            status[leaf.label] = "unknown"
            report("ERROR", "FRAME_SOLVER_UNKNOWN", f"Could not decide whether '{leaf.label}' may change freely in '{fn.name}'")
        else:
            status[leaf.label] = "free"
            report("ERROR", "UNLOCKED_FIELD",
                   f"'{fn.name}' does not pin down '{leaf.label}': for the same input it may end as {_text(found['value_a'])} or "
                   f"{_text(found['value_b'])} (before the call: {_text(found['value_before'])}). "
                   f"If it must not change, add: {leaf.label} == old({leaf.label});", found)

    # Fields that look locked one at a time may still drift together, e.g. `captured == amount` with both free.
    locked = [leaf for leaf in leaves if status[leaf.label] == "locked"]
    if len(locked) == len(leaves):
        rest = together
    elif len(locked) > 1:
        rest = two_states(locked, [leaf for leaf in leaves if leaf not in locked], budget)
    else:
        rest = z3.unsat
    if rest == z3.unknown:
        report("ERROR", "FRAME_SOLVER_UNKNOWN", f"Could not decide whether several fields may change together in '{fn.name}'")
    elif isinstance(rest, tuple):
        inputs, first, second = rest
        moving = [leaf for leaf in locked if leaf.read(first) != leaf.read(second)]
        for leaf in moving:
            status[leaf.label] = "coupled"
        report("WARNING", "COUPLED_FIELDS_UNLOCKED",
               f"In '{fn.name}' the fields {', '.join(leaf.label for leaf in moving)} are only tied to each other: together they may "
               "take several values for the same input and result. Confirm that this is intended",
               {"fields": [leaf.label for leaf in moving], "input": inputs, "output_a": _shown(first), "output_b": _shown(second)})
    return status


def _free_leaf(model: ContractModel, leaf: Leaf, budget: Budget) -> dict[str, Any] | z3.CheckSatResult:
    """Two legal values for one leaf with the input, the result and every other output held fixed."""
    post = model.outcome("post")
    other = model.reg.fresh_const(model.reg.fresh_name("other"), leaf.type_ann)
    before, value = model.get(model.inputs, leaf), model.get(post, leaf)
    claims = [model.requires, model.ensures(post), model.ensures(model.replace(post, leaf, other)),
              differ(model.reg, value, other, leaf.type_ann)]
    variables = model.typed(model.inputs) + model.typed(post) + [(other, leaf.type_ann)]
    # "It may stay as it was, or change" is the clearest counterexample. Only a hit counts from this narrower query.
    found = find(model.reg, variables, [*claims, value == before], budget.share(3))
    if not isinstance(found, list):
        found = find(model.reg, variables, claims, budget)
    if not isinstance(found, list):
        return found
    inputs = dict(zip(model.inputs, found))
    outputs = dict(zip(post, found[len(inputs):]))
    return {"field": leaf.label, "value_before": leaf.read(inputs), "value_a": leaf.read(outputs), "value_b": found[-1],
            "input": inputs, "other_outputs_fixed_at": _shown(outputs)}


# ---------------------------------------------------------------------------
# ambiguity-check
# ---------------------------------------------------------------------------


def ambiguity_check(ctx: PluginContext) -> PluginOutput:
    """Find an input with two observably different legal outcomes (result and final `mut` state)."""
    output = PluginOutput(details={"functions": {}})
    models = [m for m in _models(ctx) if m.output_types]
    for i, model in enumerate(models):
        fn, a, b = model.fn, model.outcome("a"), model.outcome("b")
        found = find(
            model.reg, model.typed(model.inputs) + model.typed(a) + model.typed(b),
            [model.requires, model.ensures(a), model.ensures(b),
             z3.Or(*[differ(model.reg, a[name], b[name], t) for name, t in model.output_types.items()])],
            ctx.budget.share(len(models) - i))
        if found == z3.unsat:
            output.details["functions"][fn.name] = "deterministic"
        elif not isinstance(found, list):
            output.details["functions"][fn.name] = "unknown"
            output.findings.append(Finding("ERROR", "AMBIGUITY_SOLVER_UNKNOWN",
                f"Could not decide whether '{fn.name}' has a single legal outcome for every input", fn.name, fn.span.line, fn.span.col))
        else:
            n, m = len(model.inputs), len(a)
            inputs, first, second = dict(zip(model.inputs, found)), dict(zip(a, found[n:n + m])), dict(zip(b, found[n + m:]))
            output.details["functions"][fn.name] = "ambiguous"
            differing = [d for name in first for d in _differences(first[name], second[name], name)]
            examples = "; ".join(f"{where} may be {_text(x)} or {_text(y)}" for where, x, y in differing[:3])
            output.findings.append(Finding(
                "ERROR", "AMBIGUOUS_CONTRACT",
                f"'{fn.name}' allows two different outcomes for the input {_text(inputs)}: {examples}"
                f"{' (and more)' if len(differing) > 3 else ''}. Ask which one is right, and say so in ensures",
                fn.name, fn.span.line, fn.span.col,
                {"input": inputs, "output_a": _shown(first), "output_b": _shown(second), "differs_in": [d[0] for d in differing]}))
    return output


# ---------------------------------------------------------------------------
# golden-cases
# ---------------------------------------------------------------------------


def golden_cases(ctx: PluginContext) -> PluginOutput:
    """Check hand-written examples against the contract itself; no implementation is involved."""
    assert ctx.cases is not None
    models = {m.fn.name: m for m in _models(ctx)}
    output = PluginOutput(details={"cases_sha256": ctx.cases.sha256, "cases": {}})
    for i, case in enumerate(ctx.cases.cases):
        verdict = _CaseCheck(case, models.get(case.function), ctx.budget.share(len(ctx.cases.cases) - i)).run()
        output.details["cases"][case.name] = "disagrees" if verdict else "agrees"
        output.findings.extend(verdict)
    for name in models.keys() - {case.function for case in ctx.cases.cases}:
        output.findings.append(Finding("INFO", "FUNCTION_WITHOUT_CASE", f"No golden case covers '{name}'", name))
    return output


class _CaseCheck:
    def __init__(self, case: GoldenCase, model: Optional[ContractModel], budget: Budget) -> None:
        self.case, self.model, self.budget = case, model, budget
        self.findings: list[Finding] = []

    def report(self, rule: str, message: str, clause: Optional[Expr] = None, evidence: Any = None) -> None:
        self.findings.append(Finding(
            "ERROR", rule, f"Case '{self.case.name}': {message}", self.case.function,
            clause.span.line if clause else None, clause.span.col if clause else None, evidence))

    def run(self) -> list[Finding]:
        case, model = self.case, self.model
        if model is None:
            self.report("CASE_INVALID", f"the contract declares no fn '{case.function}'")
            return self.findings
        try:
            old = self._constants("inputs", case.inputs, {p.name for p in model.fn.params})
            if case.expect == "accept":
                self._accept(model, old)
            else:
                self._reject(model, old)
        except ValueMismatch as exc:
            self.report("CASE_INVALID", str(exc))
        return self.findings

    def _constants(self, where: str, values: Any, names: set[str]) -> Outcome:
        assert self.model is not None
        if values.keys() != names:
            raise ValueMismatch(f"'{where}' must have exactly these keys: {', '.join(sorted(names)) or '(none)'}")
        return {name: to_z3(self.model.reg, value, self.model.param_types[name], f"{where}.{name}") for name, value in values.items()}

    def _truth(self, claim: z3.BoolRef) -> Optional[bool]:
        """Decide a formula without free variables. None means undecided."""
        claim = z3.simplify(claim)
        if z3.is_true(claim) or z3.is_false(claim):
            return z3.is_true(claim)
        if _solver(self.budget.left_ms() / 2, z3.Not(claim)).check() == z3.unsat:
            return True
        return False if _solver(self.budget.left_ms(), claim).check() == z3.unsat else None

    def _first_violated(self, clauses: list[Expr], env: Outcome, old: Outcome) -> tuple[Optional[Expr], bool]:
        """(first false clause or None, decided). Reads left to right, like the contract itself."""
        assert self.model is not None
        for clause in clauses:
            checks: list[z3.BoolRef] = []
            value = self._truth(self.model.clause(clause, env, old, checks))
            defined = self._truth(z3.And(*checks))
            if defined is False:
                self.report("CASE_UNDEFINED", f"the clause `{format_expr(clause)}` has no meaning for these values", clause)
                return clause, False
            if defined is None or value is None:
                self.report("CASE_SOLVER_UNKNOWN", f"could not decide `{format_expr(clause)}`", clause)
                return clause, False
            if not value:
                return clause, True
        return None, True

    def _accept(self, model: ContractModel, old: Outcome) -> None:
        case, fn = self.case, model.fn
        violated, decided = self._first_violated(fn.requires, old, old)
        if violated is not None:
            if decided:
                self.report("CASE_INPUT_REFUSED", f"this input should be accepted, but the contract refuses it: `{format_expr(violated)}` is false", violated)
            return
        if not model.returns_value and (case.expected_result is not MISSING or case.forbid_result is not MISSING):
            raise ValueMismatch(f"'{fn.name}' returns nothing, so expected_result and forbid_result do not apply")

        if case.expected_result is MISSING and case.expected_mut is MISSING and case.forbid_result is not MISSING:
            pass  # the case only states which answer is wrong
        else:
            post = self._constants("expected_mut", {} if case.expected_mut is MISSING else case.expected_mut,
                                   {p.name for p in fn.params if p.mutable})
            if model.returns_value:
                if case.expected_result is MISSING:
                    raise ValueMismatch("an accepted call needs expected_result")
                post["result"] = to_z3(model.reg, case.expected_result, fn.return_type, "expected_result")
            violated, decided = self._first_violated(fn.ensures, {**old, **post}, old)
            if violated is not None and decided:
                self.report("CASE_OUTPUT_REFUSED", f"the contract refuses the expected outcome: `{format_expr(violated)}` is false", violated)

        if case.forbid_result is not MISSING:
            if type(case.forbid_result) is type(case.expected_result) and case.forbid_result == case.expected_result:
                raise ValueMismatch("forbid_result equals expected_result")
            self._must_be_impossible(
                model, old, {"result": to_z3(model.reg, case.forbid_result, fn.return_type, "forbid_result")}, z3.BoolVal(True),
                "CASE_FORBIDDEN_ALLOWED", f"the wrong answer {_text(case.forbid_result)} is still legal")

    def _reject(self, model: ContractModel, old: Outcome) -> None:
        case, fn = self.case, model.fn
        violated, decided = self._first_violated(fn.requires, old, old)
        if not decided:
            return
        if violated is not None:
            if case.expected_result is not MISSING:
                self.report("CASE_INPUT_REFUSED", f"the function itself should answer false, but requires already forbids the call: `{format_expr(violated)}` is false", violated)
            return
        # requires lets the input in, so the function has to turn it down: answer false and change nothing.
        if not (isinstance(fn.return_type, PrimitiveType) and fn.return_type.name == "bool"):
            self.report("CASE_NOT_REJECTED", "this input should be rejected, but it satisfies every requires clause")
            return
        unchanged = {p.name: old[p.name] for p in fn.params if p.mutable}
        violated, decided = self._first_violated(fn.ensures, {**old, **unchanged, "result": z3.BoolVal(False)}, old)
        if violated is not None:
            if decided:
                self.report("CASE_NOT_REJECTED", f"the contract does not allow answering false with unchanged state: `{format_expr(violated)}` is false", violated)
            return
        self._must_be_impossible(model, old, {"result": z3.BoolVal(True)}, z3.BoolVal(True),
                                 "CASE_NOT_REJECTED", "this input should be rejected, but the contract still allows answering true")
        if unchanged:
            self._must_be_impossible(
                model, old, {"result": z3.BoolVal(False)}, None,
                "CASE_REJECTION_CHANGES_STATE", "the call may answer false and still change its arguments")

    def _must_be_impossible(self, model: ContractModel, old: Outcome, fixed: Outcome, extra: Optional[z3.BoolRef], rule: str, message: str) -> None:
        """Report unless no final state makes `fixed` legal. `extra` None asks for a state that differs from the input."""
        post = {name: term for name, term in model.outcome("post").items() if name not in fixed}
        if extra is None:
            extra = z3.Or(*[differ(model.reg, term, old[name], model.param_types[name]) for name, term in post.items()])
        found = find(model.reg, model.typed(post), [model.ensures({**post, **fixed}, old), extra], self.budget)
        if found == z3.unsat:
            return
        if not isinstance(found, list):
            self.report("CASE_SOLVER_UNKNOWN", f"could not decide whether {message}")
            return
        state = dict(zip(post, found))
        self.report(rule, message + (f", for example leaving {_text(state)}" if state else ""), None, {"mut": state} if state else None)
