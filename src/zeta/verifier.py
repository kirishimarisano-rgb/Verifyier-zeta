"""Z3-based formal verifier with concrete counterexample generation for Zeta v0.1."""

from __future__ import annotations

import itertools
from dataclasses import dataclass, field, replace
from typing import Any, Callable, Optional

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
    calls_itself,
    is_fixed_int_type,
    spec_calls,
    type_to_str,
)
from zeta.typecheck import TypeChecker, TypeCheckError, typecheck_program


@dataclass
class VerificationFailure:
    fn_name: str
    rule: str
    message: str
    line: int
    col: int
    counterexample: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "function": self.fn_name,
            "rule": self.rule,
            "message": self.message,
            "line": self.line,
            "col": self.col,
            "counterexample": self.counterexample,
        }


@dataclass
class FunctionVerificationResult:
    name: str
    passed: bool
    obligations_checked: int
    failures: list[VerificationFailure] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "status": "PASS" if self.passed else "FAIL",
            "obligations_checked": self.obligations_checked,
            "failures": [f.to_dict() for f in self.failures],
        }


@dataclass
class VerificationReport:
    passed: bool
    functions: list[FunctionVerificationResult] = field(default_factory=list)
    errors: list[dict[str, Any]] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": "PASS" if self.passed else "FAIL",
            "functions": [f.to_dict() for f in self.functions],
            "errors": self.errors,
        }


# ---------------------------------------------------------------------------
# Shared Z3 Type System & Expression Encoder (used by verifier.py & auditor.py)
# ---------------------------------------------------------------------------


@dataclass
class ArraySortInfo:
    sort: z3.DatatypeSortRef
    ctor: z3.FuncDeclRef
    data_acc: z3.FuncDeclRef
    len_acc: z3.FuncDeclRef
    elem_sort: z3.SortRef


@dataclass
class StructSortInfo:
    decl: StructDecl
    sort: z3.DatatypeSortRef
    ctor: z3.FuncDeclRef
    accessors: dict[str, z3.FuncDeclRef]


@dataclass
class EnumSortInfo:
    decl: EnumDecl
    sort: z3.DatatypeSortRef
    ctors: dict[str, z3.ExprRef]


@dataclass
class MapSortInfo:
    """A map is one array from keys to `none` or `some(value)`. There is no second place for the value of a key that is
    not in the map, so two maps with the same content are the same term, and `==` needs no axiom."""

    sort: z3.ArraySortRef
    option: z3.DatatypeSortRef
    key_sort: z3.SortRef
    val_sort: z3.SortRef

    @property
    def none(self) -> z3.ExprRef:
        return self.option.constructor(0)()

    def empty(self) -> z3.ExprRef:
        return z3.K(self.key_sort, self.none)

    def has(self, m: z3.ExprRef, k: z3.ExprRef) -> z3.BoolRef:
        return self.option.recognizer(1)(z3.Select(m, k))

    def get(self, m: z3.ExprRef, k: z3.ExprRef) -> z3.ExprRef:
        """The value of a key that is in the map. Whoever asks has to make sure that it is."""
        return self.option.accessor(1, 0)(z3.Select(m, k))

    def put(self, m: z3.ExprRef, k: z3.ExprRef, v: z3.ExprRef) -> z3.ExprRef:
        return z3.Store(m, k, self.option.constructor(1)(v))

    def remove(self, m: z3.ExprRef, k: z3.ExprRef) -> z3.ExprRef:
        return z3.Store(m, k, self.none)


_REG_COUNTER = 0


@dataclass
class Recursion:
    """What a spec fn that calls itself means to Z3: value(args) = the body, where the value of an inner call is taken from
    `value` if `decreases` went down and was not negative, and from `other`, about which nothing is known, if not.

    So there is a function with this meaning whatever the body says, and no definition can contradict itself. That each inner
    call does go down is proved for the spec fn on its own, and then `value` is what the source says."""

    name: str
    value: z3.FuncDeclRef
    other: z3.FuncDeclRef
    inputs: list[z3.ExprRef]
    measure: z3.ExprRef  # of the inputs
    body: z3.ExprRef  # of the inputs

_RECURSIONS = itertools.count(1)  # Z3 knows recursive functions by name, in all solvers


class Z3TypeRegistry:
    """Builds and caches Z3 sorts for Zeta primitives, Array<T>, Map<K, V>, enums, and structs.

    Every value has exactly one term. What an array holds outside its bounds is the default value, so `==` on terms is
    `==` on values. type_bounds() says so about variables, but only if `compares_arrays`: nothing else can see the difference.
    """

    def __init__(self, structs: dict[str, StructDecl], enums: Optional[dict[str, EnumDecl]] = None, compares_arrays: bool = True) -> None:
        self.compares_arrays = compares_arrays
        self._recursions: dict[tuple[int, ...], tuple[Optional[Recursion], list[SpecFnDecl]]] = {}
        self.inside: Optional[Recursion] = None  # the spec fn whose body is being read, if it calls itself
        global _REG_COUNTER
        _REG_COUNTER += 1
        self._reg_id = _REG_COUNTER
        self.structs = structs
        self.enums: dict[str, EnumDecl] = enums or {}
        self._array_sorts: dict[str, ArraySortInfo] = {}
        self._map_sorts: dict[str, MapSortInfo] = {}
        self._struct_sorts: dict[str, StructSortInfo] = {}
        self._enum_sorts: dict[str, EnumSortInfo] = {}
        self._fresh_counter = 0

    @classmethod
    def of(cls, checker: TypeChecker) -> Z3TypeRegistry:
        return cls(checker.structs, checker.enums, compares_arrays=checker.compares_arrays)

    def fresh_name(self, prefix: str) -> str:
        self._fresh_counter += 1
        return f"{prefix}!{self._fresh_counter}"

    def z3_sort(self, t: TypeNode) -> z3.SortRef:
        if isinstance(t, PrimitiveType):
            if t.name == "bool":
                return z3.BoolSort()
            return z3.IntSort()
        if isinstance(t, ArrayType):
            return self.array_sort_info(t).sort
        if isinstance(t, MapType):
            return self.map_sort_info(t).sort
        if isinstance(t, StructType):
            if t.name in self.enums:
                return self.enum_sort_info(t.name).sort
            return self.struct_sort_info(t.name).sort
        raise TypeError(f"Unsupported type: {t!r}")

    def enum_sort_info(self, name: str) -> EnumSortInfo:
        if name in self._enum_sorts:
            return self._enum_sorts[name]
        decl = self.enums[name]
        dt = z3.Datatype(f"ZetaEnum_{name}_{self._reg_id}")
        for v in decl.variants:
            dt.declare(f"var_{v}")
        sort = dt.create()
        ctors = {v: sort.constructor(i)() for i, v in enumerate(decl.variants)}
        info = EnumSortInfo(decl=decl, sort=sort, ctors=ctors)
        self._enum_sorts[name] = info
        return info

    def meaning_of(self, fn: SpecFnDecl, spec_fns: dict[str, SpecFnDecl]) -> tuple[tuple[int, ...], list[SpecFnDecl]]:
        """What decides the value of a recursive spec fn: its body, its measure and its helpers, but not its `requires`. And the
        objects behind these ids, which have to be kept."""
        helpers = [fn, *(spec_fns[name] for name in sorted(spec_calls([fn.body, fn.decreases], spec_fns) - {fn.name}))]
        return (id(fn.body), id(fn.decreases), *map(id, helpers[1:])), helpers

    def recursion(self, fn: SpecFnDecl, spec_fns: dict[str, SpecFnDecl]) -> Optional[Recursion]:
        """None if `fn` does not call itself."""
        if fn.decreases is None:
            return None
        key, helpers = self.meaning_of(fn, spec_fns)
        if key not in self._recursions:
            self._recursions[key] = (self._define(fn, spec_fns, key) if calls_itself(fn) else None), helpers
        return self._recursions[key][0]

    def adopt(self, fn: SpecFnDecl, spec_fns: dict[str, SpecFnDecl], like: Recursion) -> None:
        """From now on `fn` means `like`. Only for a spec fn that was proved to have the same values, see same_by_induction()."""
        key, helpers = self.meaning_of(fn, spec_fns)
        self._recursions[key] = like, helpers

    def recursions(self) -> list[Recursion]:
        return [r for r, _ in self._recursions.values() if r is not None]

    def _define(self, fn: SpecFnDecl, spec_fns: dict[str, SpecFnDecl], key: tuple[int, ...]) -> Recursion:
        assert fn.decreases is not None
        inputs = [self.fresh_const(self.fresh_name(p.name), p.type_ann) for p in fn.params]
        name, sorts = f"{fn.name}!{next(_RECURSIONS)}", [*(x.sort() for x in inputs), self.z3_sort(fn.return_type)]
        env, types = {p.name: x for p, x in zip(fn.params, inputs)}, {p.name: p.type_ann for p in fn.params}
        measure = eval_spec_expr(fn.decreases, env, env, types, self, spec_fns)
        found = Recursion(fn.name, z3.RecFunction(name, *sorts), z3.Function(f"{name}!other", *sorts), inputs, measure, measure)
        self._recursions[key] = found, [fn]
        found.body = self.read_body(fn, spec_fns, found)
        z3.RecAddDefinition(found.value, inputs, found.body)
        return found

    def read_body(self, fn: SpecFnDecl, spec_fns: dict[str, SpecFnDecl], inner: Recursion) -> z3.ExprRef:
        """The body for `inner.inputs`, where the values of inner calls come from `inner`."""
        env, types = {p.name: x for p, x in zip(fn.params, inner.inputs)}, {p.name: p.type_ann for p in fn.params}
        outside, self.inside = self.inside, inner
        try:
            return eval_spec_expr(fn.body, env, env, types, self, spec_fns)
        finally:
            self.inside = outside

    def map_of_sort(self, sort: z3.SortRef) -> Optional[MapSortInfo]:
        return next((info for info in self._map_sorts.values() if info.sort.eq(sort)), None)

    def map_sort_info(self, t: MapType) -> MapSortInfo:
        key = type_to_str(t)
        if key in self._map_sorts:
            return self._map_sorts[key]
        k_sort = self.z3_sort(t.key)
        v_sort = self.z3_sort(t.val)
        option = z3.Datatype(f"ZetaEntry_{self._reg_id}_{len(self._map_sorts)}")
        option.declare("none")
        option.declare("some", ("value", v_sort))
        entry = option.create()
        info = MapSortInfo(sort=z3.ArraySort(k_sort, entry), option=entry, key_sort=k_sort, val_sort=v_sort)
        self._map_sorts[key] = info
        return info

    def array_sort_info(self, t: ArrayType) -> ArraySortInfo:
        key = type_to_str(t)
        if key in self._array_sorts:
            return self._array_sorts[key]
        elem_sort = self.z3_sort(t.elem)
        # Numbered, not spelled: `Array<Array<int>>` and an array of `struct Array_int_` must not share a name.
        dt = z3.Datatype(f"ZetaArray_{self._reg_id}_{len(self._array_sorts)}")
        dt.declare("mk", ("data", z3.ArraySort(z3.IntSort(), elem_sort)), ("len", z3.IntSort()))
        sort = dt.create()
        info = ArraySortInfo(
            sort=sort,
            ctor=sort.mk,
            data_acc=sort.data,
            len_acc=sort.len,
            elem_sort=elem_sort,
        )
        self._array_sorts[key] = info
        return info

    def struct_sort_info(self, name: str) -> StructSortInfo:
        if name in self._struct_sorts:
            return self._struct_sorts[name]
        decl = self.structs[name]
        # z3py publishes accessors as attributes of the sort, so a raw field name such as `ctx` or `ast`
        # would overwrite z3's own state. Prefix the names and read them back by position.
        field_sorts = [(f"field_{f.name}", self.z3_sort(f.type_ann)) for f in decl.fields]
        dt = z3.Datatype(f"ZetaStruct_{name}_{self._reg_id}")
        dt.declare(f"mk_{name}", *field_sorts)
        sort = dt.create()
        ctor = sort.constructor(0)
        accessors = {f.name: sort.accessor(0, i) for i, f in enumerate(decl.fields)}
        info = StructSortInfo(decl=decl, sort=sort, ctor=ctor, accessors=accessors)
        self._struct_sorts[name] = info
        return info

    def fresh_const(self, name: str, t: TypeNode) -> z3.ExprRef:
        return z3.Const(name, self.z3_sort(t))

    def default_value(self, t: TypeNode) -> z3.ExprRef:
        if isinstance(t, PrimitiveType):
            if t.name == "bool":
                return z3.BoolVal(False)
            return z3.IntVal(0)
        if isinstance(t, ArrayType):
            info = self.array_sort_info(t)
            return info.ctor(z3.K(z3.IntSort(), self.default_value(t.elem)), z3.IntVal(0))
        if isinstance(t, MapType):
            return self.map_sort_info(t).empty()
        if isinstance(t, StructType):
            if t.name in self.enums:
                einfo = self.enum_sort_info(t.name)
                return einfo.ctors[einfo.decl.variants[0]]
            sinfo = self.struct_sort_info(t.name)
            return sinfo.ctor(*[self.default_value(f.type_ann) for f in sinfo.decl.fields])
        raise TypeError(f"Unsupported type for default value: {t!r}")

    def type_bounds(self, val: z3.ExprRef, t: TypeNode, *, include_array_quantifier: bool = True, stored: bool = False,
                    ranges: bool = True) -> list[z3.BoolRef]:
        """What the type says about a value. Without the quantified part this is less, so only `unsat` may be relied on.
        Without `ranges` it is what holds for every value a contract can write down: `[-1]` can be given to an `Array<u32>`."""
        bounds: list[z3.BoolRef] = []
        if isinstance(t, PrimitiveType) and t.name in INT_BOUNDS and ranges:
            lo, hi = INT_BOUNDS[t.name]
            bounds = [val >= lo, val <= hi]
        elif isinstance(t, ArrayType):
            bounds = [self.array_sort_info(t).len_acc(val) >= 0]
        elif isinstance(t, StructType) and t.name not in self.enums:
            sinfo = self.struct_sort_info(t.name)
            for f in sinfo.decl.fields:
                bounds += self.type_bounds(sinfo.accessors[f.name](val), f.type_ann, include_array_quantifier=False, stored=stored, ranges=ranges)
        return bounds + self._inner_bounds(val, t, [], [], stored, ranges) if include_array_quantifier else bounds

    def _inner_bounds(self, val: z3.ExprRef, t: TypeNode, places: list[z3.ExprRef], given: list[z3.BoolRef], stored: bool, ranges: bool) -> list[z3.BoolRef]:
        """The same for everything inside arrays and maps, however deep. `places` leads to `val`, if all of `given` is true."""
        if isinstance(t, StructType) and t.name not in self.enums:
            sinfo = self.struct_sort_info(t.name)
            return [b for f in sinfo.decl.fields for b in self._inner_bounds(sinfo.accessors[f.name](val), f.type_ann, places, given, stored, ranges)]
        if not isinstance(t, (ArrayType, MapType)):
            return []
        found: list[z3.BoolRef] = []

        def everywhere(place: z3.ExprRef, seen: z3.ExprRef, condition: z3.BoolRef, facts: list[z3.BoolRef]) -> None:
            if facts:
                found.append(z3.ForAll([*places, place], z3.Implies(z3.And(*given, condition), z3.And(*facts)), patterns=[seen]))

        if isinstance(t, ArrayType):
            info = self.array_sort_info(t)
            k = z3.Int(self.fresh_name("_k"))
            elem = seen = z3.Select(info.data_acc(val), k)
            there, of = z3.And(k >= 0, k < info.len_acc(val)), t.elem
            facts: list[z3.BoolRef] = []
            if self.compares_arrays:
                everywhere(k, seen, z3.Not(there), [elem == self.default_value(of)])
        else:
            minfo = self.map_sort_info(t)
            k = z3.Const(self.fresh_name("_mk"), minfo.key_sort)
            elem, seen, there, of = minfo.get(val, k), z3.Select(val, k), minfo.has(val, k), t.val
            facts = self.type_bounds(k, t.key, include_array_quantifier=False, stored=stored, ranges=ranges)
        everywhere(k, seen, there, facts + self.type_bounds(elem, of, include_array_quantifier=False, stored=stored, ranges=ranges))
        return found + self._inner_bounds(elem, of, [*places, k], [*given, there], stored, ranges)

    @staticmethod
    def _int_or_text(value: z3.ExprRef) -> Any:
        if z3.is_int_value(value):
            try:
                return value.as_long()
            except ValueError:  # CPython refuses to convert integers beyond 4300 digits
                return value.as_string()
        return str(value)

    @staticmethod
    def _array_store_entries(model: z3.ModelRef, arr_expr: z3.ExprRef) -> tuple[list[tuple[z3.ExprRef, z3.ExprRef]], Optional[z3.ExprRef]]:
        """Extract concrete (key, val) overrides and default value from a Z3 array model expression."""
        ev = model.eval(arr_expr, model_completion=True)
        overrides: dict[str, tuple[z3.ExprRef, z3.ExprRef]] = {}
        default_val: Optional[z3.ExprRef] = None

        def walk(node: z3.ExprRef) -> None:
            nonlocal default_val
            if z3.is_app(node):
                k = node.decl().kind()
                if k == z3.Z3_OP_STORE and len(node.children()) == 3:
                    base, idx, val = node.children()
                    walk(base)
                    overrides[idx.sexpr()] = (idx, val)
                    return
                if k == z3.Z3_OP_CONST_ARRAY and len(node.children()) == 1:
                    default_val = node.children()[0]
                    return
                if z3.is_as_array(node):
                    func = z3.get_as_array_func(node)
                    interp = model[func]
                    if isinstance(interp, z3.FuncInterp):
                        default_val = interp.else_value()
                        for entry in interp.as_list()[:-1]:
                            if len(entry) >= 2:
                                overrides[entry[0].sexpr()] = (entry[0], entry[1])
                    return

        walk(ev)
        return list(overrides.values()), default_val

    def _map_entries(self, model: z3.ModelRef, val: z3.ExprRef, t: MapType) -> tuple[list[z3.ExprRef], bool]:
        """The keys that a model mentions, and whether every other key is in the map as well. `val` may be from another z3 context."""
        of = val.sort().domain()
        if isinstance(t.key, StructType):
            return [of.constructor(i)() for i in range(of.num_constructors())], False
        if of.kind() == z3.Z3_BOOL_SORT:
            return [z3.BoolVal(False, of.ctx), z3.BoolVal(True, of.ctx)], False
        entries, default = self._array_store_entries(model, val)
        keys = [k for k, _ in entries]
        whole = model.eval(val, model_completion=True)
        if not keys and z3.is_quantifier(whole) and whole.is_lambda():
            _any_subterm(whole.body(), lambda x: bool(z3.is_int_value(x) and not any(x.eq(k) for k in keys) and keys.append(x)))
        return keys, default is not None and z3.is_app(default) and default.num_args() == 1  # `some(value)`; `none` has no argument

    def concrete_map_expr(self, model: z3.ModelRef, val: z3.ExprRef, t: MapType) -> z3.ExprRef:
        """The map of a model as a term of its own, without references into the model."""
        minfo = self.map_sort_info(t)
        whole = model.eval(val, model_completion=True)
        if not _any_subterm(whole, lambda x: z3.is_as_array(x) or z3.is_quantifier(x)):
            return whole
        made = minfo.empty()
        for key in self._map_entries(model, val, t)[0]:
            if z3.is_true(model.eval(minfo.has(val, key), model_completion=True)):
                value = model.eval(minfo.get(val, key), model_completion=True)
                if not _any_subterm(value, z3.is_as_array):
                    made = minfo.put(made, key, value)
        return made

    def _extract_map_value(self, model: z3.ModelRef, val: z3.ExprRef, t: MapType, max_entries: int = 8) -> dict[str, Any]:
        minfo = self.map_sort_info(t)
        keys, others = self._map_entries(model, val, t)
        out: dict[str, Any] = {}
        there = [k for k in keys if z3.is_true(model.eval(minfo.has(val, k), model_completion=True))]
        for key in there[:max_entries]:
            shown = str(self.extract_model_value(model, key, t.key, max_array_elems=4))
            out[shown] = self.extract_model_value(model, minfo.get(val, key), t.val, max_array_elems=4)
        if len(there) > max_entries:
            out["..."] = "more entries"
        if others:
            out["_other_keys"] = "present"
        return out

    def extract_model_value(self, model: z3.ModelRef, val: z3.ExprRef, t: TypeNode, max_array_elems: int = 8) -> Any:
        evaled = model.eval(val, model_completion=True)
        if isinstance(t, PrimitiveType):
            if t.name == "bool":
                if z3.is_true(evaled):
                    return True
                if z3.is_false(evaled):
                    return False
                return str(evaled)
            return self._int_or_text(evaled)
        if isinstance(t, ArrayType):
            info = self.array_sort_info(t)
            length_val = model.eval(info.len_acc(val), model_completion=True)
            length = self._int_or_text(length_val)
            data_expr = info.data_acc(val)
            sample: list[Any] = []
            if isinstance(length, int) and length >= 0:
                show_n = min(length, max_array_elems)
                for idx in range(show_n):
                    el = self.extract_model_value(model, z3.Select(data_expr, z3.IntVal(idx)), t.elem, max_array_elems=4)
                    sample.append(el)
                if length > max_array_elems:
                    sample.append(f"... ({length - max_array_elems} more)")
            return {"len": length, "elements": sample}
        if isinstance(t, MapType):
            return self._extract_map_value(model, val, t, max_entries=max_array_elems)
        if isinstance(t, StructType):
            if t.name in self.enums:
                einfo = self.enum_sort_info(t.name)
                for vname, ctor_val in einfo.ctors.items():
                    if z3.is_true(model.eval(evaled == ctor_val, model_completion=True)):
                        return f"{t.name}::{vname}"
                return str(evaled)
            sinfo = self.struct_sort_info(t.name)
            return {
                f.name: self.extract_model_value(model, sinfo.accessors[f.name](val), f.type_ann, max_array_elems=max_array_elems)
                for f in sinfo.decl.fields
            }
        return str(evaled)


def _any_subterm(root: z3.ExprRef, found: Callable[[z3.ExprRef], bool]) -> bool:
    """Search a term as a DAG: joined paths share subterms, so walking it as a tree would be exponential."""
    seen: set[int] = set()
    stack = [root]
    while stack:
        term = stack.pop()
        if term.get_id() in seen:
            continue
        seen.add(term.get_id())
        if found(term):
            return True
        stack.extend([term.body()] if z3.is_quantifier(term) else term.children())
    return False


def _contains_quantifier(expr: z3.ExprRef) -> bool:
    return _any_subterm(expr, z3.is_quantifier)


def _contains_mod(expr: z3.ExprRef) -> bool:
    return _any_subterm(expr, lambda t: z3.is_app(t) and t.decl().kind() == z3.Z3_OP_MOD)


def _abstract_mod_expr(expr: z3.ExprRef, fn_mod: z3.FuncDeclRef, cache: dict[int, z3.ExprRef]) -> z3.ExprRef:
    """Soundly abstract integer `mod(a, b)` into an uninterpreted function `fn_mod(a, b)`.

    Theorem: Replacing `mod` with an unconstrained uninterpreted function weakens the theory.
    Therefore, if the abstracted formula is UNSAT, the original formula is guaranteed UNSAT.
    This lets Z3 prove quantified congruence facts over `a[(head + k) % cap]` in milliseconds
    without nonlinear modulo MBQI blowup.
    """
    eid = expr.get_id()
    if eid in cache:
        return cache[eid]
    if z3.is_quantifier(expr):
        # Skip nested quantifiers to avoid de Bruijn shifting complexity (still 100% sound)
        if expr.is_lambda() or _contains_quantifier(expr.body()):
            return expr
        body = _abstract_mod_expr(expr.body(), fn_mod, {})
        if body.eq(expr.body()):
            res = expr
        else:
            vs = [z3.FreshConst(expr.var_sort(i)) for i in range(expr.num_vars())]
            inst = z3.substitute_vars(body, *reversed(vs))
            res = z3.ForAll(vs, inst) if expr.is_forall() else z3.Exists(vs, inst)
        cache[eid] = res
        return res
    if z3.is_app(expr):
        args = [_abstract_mod_expr(expr.arg(i), fn_mod, cache) for i in range(expr.num_args())]
        if expr.decl().kind() == z3.Z3_OP_MOD and len(args) == 2:
            res = fn_mod(args[0], args[1])
        elif all(a.eq(expr.arg(i)) for i, a in enumerate(args)):
            res = expr
        else:
            res = expr.decl()(*args)
        cache[eid] = res
        return res
    return expr


def z3_trunc_div(a: z3.ArithRef, b: z3.ArithRef, signed: bool) -> z3.ArithRef:
    if not signed:
        return a / b
    return z3.If(
        a >= 0,
        z3.If(b > 0, a / b, -(a / (-b))),
        z3.If(b > 0, -((-a) / b), (-a) / (-b)),
    )


def z3_trunc_rem(a: z3.ArithRef, b: z3.ArithRef, signed: bool) -> z3.ArithRef:
    if not signed:
        return a % b
    return z3.If(a >= 0, a % b, -((-a) % b))


# ---------------------------------------------------------------------------
# Symbolic Execution State & Obligation
# ---------------------------------------------------------------------------


@dataclass
class SymState:
    env: dict[str, z3.ExprRef]
    types: dict[str, TypeNode]
    path_conds: list[z3.BoolRef]
    tracked: dict[str, tuple[z3.ExprRef, TypeNode]]
    returned: bool = False

    def clone(self) -> SymState:
        return SymState(
            env=dict(self.env),
            types=dict(self.types),
            path_conds=list(self.path_conds),
            tracked=dict(self.tracked),
            returned=self.returned,
        )


@dataclass
class ProofObligation:
    fn_name: str
    rule: str
    message: str
    line: int
    col: int
    condition: z3.BoolRef
    assumptions: list[z3.BoolRef]
    array_elem_axioms: list[z3.BoolRef]
    tracked: dict[str, tuple[z3.ExprRef, TypeNode]]


# ---------------------------------------------------------------------------
# Pure Spec Expression Evaluator (shared with auditor.py)
# ---------------------------------------------------------------------------


def eval_spec_expr(
    expr: Expr,
    env: dict[str, z3.ExprRef],
    old_env: dict[str, z3.ExprRef],
    types: dict[str, TypeNode],
    reg: Z3TypeRegistry,
    spec_fns: dict[str, SpecFnDecl],
    checks: list[z3.BoolRef] | None = None,
) -> z3.ExprRef:
    """Collect domain conditions with the same guards and binders as the expression."""
    if checks is None:
        checks = []

    def evaluate(node, scope, old, ts, registry, functions, guard=None):
        local = [] if guard is not None else checks
        value = eval_spec_expr(node, scope, old, ts, registry, functions, local)
        if guard is not None and local:
            checks.append(z3.Implies(guard, z3.And(*local)))
        return value

    if isinstance(expr, IntLit):
        return z3.IntVal(expr.value)
    if isinstance(expr, BoolLit):
        return z3.BoolVal(expr.value)
    if isinstance(expr, VarExpr):
        return env[expr.name]
    if isinstance(expr, OldExpr):
        return evaluate(expr.expr, old_env, old_env, types, reg, spec_fns)
    if isinstance(expr, CastExpr):
        v = evaluate(expr.expr, env, old_env, types, reg, spec_fns)
        if is_fixed_int_type(expr.target_type):
            # A cast never wraps in Zeta, so an out-of-range one has no meaning in a contract either.
            lo, hi = INT_BOUNDS[expr.target_type.name]
            checks.append(z3.And(v >= lo, v <= hi))
        return v
    if isinstance(expr, UnaryOp):
        v = evaluate(expr.operand, env, old_env, types, reg, spec_fns)
        if expr.op == "-":
            return -v
        if expr.op == "!":
            return z3.Not(v)
        raise ValueError(f"Unknown unary op: {expr.op}")
    if isinstance(expr, BinOp):
        l = evaluate(expr.left, env, old_env, types, reg, spec_fns)
        guard = l if expr.op in ("&&", "==>") else z3.Not(l) if expr.op == "||" else None
        r = evaluate(expr.right, env, old_env, types, reg, spec_fns, guard)
        op = expr.op
        if op == "+":
            return l + r
        if op == "-":
            return l - r
        if op == "*":
            return l * r
        if op == "/":
            checks.append(r != 0)
            return z3_trunc_div(l, r, True)
        if op == "%":
            checks.append(r != 0)
            return z3_trunc_rem(l, r, True)
        if op == "==":
            return l == r
        if op == "!=":
            return l != r
        if op == "<":
            return l < r
        if op == "<=":
            return l <= r
        if op == ">":
            return l > r
        if op == ">=":
            return l >= r
        if op == "&&":
            return z3.And(l, r)
        if op == "||":
            return z3.Or(l, r)
        if op == "==>":
            return z3.Implies(l, r)
        raise ValueError(f"Unknown binop: {op}")
    if isinstance(expr, IndexExpr):
        target_t = _expr_type(expr.target, types, reg.structs, spec_fns)
        if isinstance(target_t, MapType):
            minfo = reg.map_sort_info(target_t)
            m_val = evaluate(expr.target, env, old_env, types, reg, spec_fns)
            k_val = evaluate(expr.index, env, old_env, types, reg, spec_fns)
            checks.append(minfo.has(m_val, k_val))
            return minfo.get(m_val, k_val)
        assert isinstance(target_t, ArrayType)
        info = reg.array_sort_info(target_t)
        arr_val = evaluate(expr.target, env, old_env, types, reg, spec_fns)
        idx_val = evaluate(expr.index, env, old_env, types, reg, spec_fns)
        # Z3 arrays are total: outside the bounds they hold arbitrary values a contract must not observe.
        checks.append(z3.And(idx_val >= 0, idx_val < info.len_acc(arr_val)))
        return z3.Select(info.data_acc(arr_val), idx_val)
    if isinstance(expr, FieldExpr):
        obj_t = _expr_type(expr.target, types, reg.structs, spec_fns)
        assert isinstance(obj_t, StructType)
        sinfo = reg.struct_sort_info(obj_t.name)
        obj_val = evaluate(expr.target, env, old_env, types, reg, spec_fns)
        return sinfo.accessors[expr.field](obj_val)
    if isinstance(expr, StructLit):
        sinfo = reg.struct_sort_info(expr.struct_name)
        fmap = {fname: evaluate(fval, env, old_env, types, reg, spec_fns) for fname, fval in expr.fields}
        return sinfo.ctor(*[fmap[f.name] for f in sinfo.decl.fields])
    if isinstance(expr, ArrayLit):
        at = expr.inferred_type
        assert isinstance(at, ArrayType)
        info = reg.array_sort_info(at)
        data = z3.K(z3.IntSort(), reg.default_value(at.elem))
        for i, el in enumerate(expr.elements):
            data = z3.Store(data, z3.IntVal(i), evaluate(el, env, old_env, types, reg, spec_fns))
        return info.ctor(data, z3.IntVal(len(expr.elements)))
    if isinstance(expr, EnumLit):
        return reg.enum_sort_info(expr.enum_name).ctors[expr.variant]
    if isinstance(expr, MapLit):
        mt = expr.inferred_type
        assert isinstance(mt, MapType)
        minfo = reg.map_sort_info(mt)
        made = minfo.empty()
        for k_e, v_e in expr.entries:
            kv = evaluate(k_e, env, old_env, types, reg, spec_fns)
            checks.extend(reg.type_bounds(kv, mt.key))  # no map of this type can have any other key
            made = minfo.put(made, kv, evaluate(v_e, env, old_env, types, reg, spec_fns))
        return made
    if isinstance(expr, MatchExpr):
        scrut = evaluate(expr.scrutinee, env, old_env, types, reg, spec_fns)
        arm_conds: list[z3.BoolRef] = []
        prior_miss: list[z3.BoolRef] = []
        arm_vals: list[z3.ExprRef] = []
        for arm in expr.arms:
            if arm.pattern is None:
                guard = z3.And(*prior_miss) if prior_miss else z3.BoolVal(True)
                arm_vals.append(evaluate(arm.body, env, old_env, types, reg, spec_fns, guard))
                arm_conds.append(z3.BoolVal(True))
            else:
                ctor = reg.enum_sort_info(arm.pattern[0]).ctors[arm.pattern[1]]
                hit = scrut == ctor
                guard = z3.And(*prior_miss, hit) if prior_miss else hit
                arm_vals.append(evaluate(arm.body, env, old_env, types, reg, spec_fns, guard))
                arm_conds.append(hit)
                prior_miss.append(z3.Not(hit))
        res_expr = arm_vals[-1]
        for cond_a, val_a in zip(reversed(arm_conds[:-1]), reversed(arm_vals[:-1])):
            res_expr = z3.If(cond_a, val_a, res_expr)
        return res_expr
    if isinstance(expr, CallExpr):
        if expr.callee == "len":
            arr_t = _expr_type(expr.args[0], types, reg.structs, spec_fns)
            assert isinstance(arr_t, ArrayType)
            info = reg.array_sort_info(arr_t)
            arr_val = evaluate(expr.args[0], env, old_env, types, reg, spec_fns)
            return info.len_acc(arr_val)
        if expr.callee == "has_key":
            mt = _expr_type(expr.args[0], types, reg.structs, spec_fns)
            assert isinstance(mt, MapType)
            minfo = reg.map_sort_info(mt)
            mv = evaluate(expr.args[0], env, old_env, types, reg, spec_fns)
            kv = evaluate(expr.args[1], env, old_env, types, reg, spec_fns)
            return minfo.has(mv, kv)
        if expr.callee == "get_or":
            mt = _expr_type(expr.args[0], types, reg.structs, spec_fns)
            assert isinstance(mt, MapType)
            minfo = reg.map_sort_info(mt)
            mv = evaluate(expr.args[0], env, old_env, types, reg, spec_fns)
            kv = evaluate(expr.args[1], env, old_env, types, reg, spec_fns)
            dv = evaluate(expr.args[2], env, old_env, types, reg, spec_fns)
            return z3.If(minfo.has(mv, kv), minfo.get(mv, kv), dv)
        if expr.callee == "remove":
            mt = _expr_type(expr.args[0], types, reg.structs, spec_fns)
            assert isinstance(mt, MapType)
            return reg.map_sort_info(mt).remove(evaluate(expr.args[0], env, old_env, types, reg, spec_fns),
                                                evaluate(expr.args[1], env, old_env, types, reg, spec_fns))
        if expr.callee in spec_fns:
            sfn = spec_fns[expr.callee]
            arg_vals = [evaluate(a, env, old_env, types, reg, spec_fns) for a in expr.args]
            s_env = {p.name: v for p, v in zip(sfn.params, arg_vals)}
            s_types = {p.name: p.type_ann for p in sfn.params}
            recursion = reg.recursion(sfn, spec_fns)
            if recursion is not None:
                # The body is not read again here, so its proof has to cover these arguments.
                checks.extend(b for p, v in zip(sfn.params, arg_vals) if isinstance(p.type_ann, PrimitiveType) for b in reg.type_bounds(v, p.type_ann))
            for req in sfn.requires:
                checks.append(evaluate(req, s_env, s_env, s_types, reg, spec_fns))
            if recursion is not None:
                value = recursion.value(*arg_vals)
                if reg.inside is not None and reg.inside.name == sfn.name:  # spec fns never call each other in a circle
                    value = reg.inside.value(*arg_vals)
                    measure = evaluate(sfn.decreases, s_env, s_env, s_types, reg, spec_fns)
                    smaller = z3.simplify(z3.And(measure >= 0, measure < reg.inside.measure))
                    checks.append(smaller)
                    value = z3.If(smaller, value, reg.inside.other(*arg_vals))
                return value
            return evaluate(sfn.body, s_env, s_env, s_types, reg, spec_fns)
        raise ValueError(f"Unsupported spec call: {expr.callee}")
    if isinstance(expr, QuantifierExpr):
        q_vars: list[z3.ExprRef] = []
        q_bounds: list[z3.BoolRef] = []
        q_env = dict(env)
        q_old = dict(old_env)
        q_types = dict(types)
        for bname, btype in expr.binders:
            qv = reg.fresh_const(reg.fresh_name(f"q_{bname}"), btype)
            q_vars.append(qv)
            # A binder ranges over mathematical values even in a machine-storage proof.
            q_bounds.extend(reg.type_bounds(qv, btype, stored=False))
            q_env[bname] = qv
            q_old[bname] = qv
            q_types[bname] = btype
        domains = []
        body_z3 = eval_spec_expr(expr.body, q_env, q_old, q_types, reg, spec_fns, domains)
        if domains:
            checks.append(z3.ForAll(q_vars, z3.Implies(z3.And(*q_bounds), z3.And(*domains))))
        if expr.kind == "forall":
            if q_bounds:
                body_z3 = z3.Implies(z3.And(*q_bounds), body_z3)
            return z3.ForAll(q_vars, body_z3)
        else:
            if q_bounds:
                body_z3 = z3.And(*q_bounds, body_z3)
            return z3.Exists(q_vars, body_z3)
    if isinstance(expr, IfExpr):
        c = evaluate(expr.cond, env, old_env, types, reg, spec_fns)
        t = evaluate(expr.then_expr, env, old_env, types, reg, spec_fns, c)
        e = evaluate(expr.else_expr, env, old_env, types, reg, spec_fns, z3.Not(c))
        return z3.If(c, t, e)
    raise TypeError(f"Unsupported spec expression: {expr!r}")


def _expr_type(
    expr: Expr,
    types: dict[str, TypeNode],
    structs: dict[str, StructDecl],
    spec_fns: dict[str, SpecFnDecl],
) -> TypeNode:
    inferred = getattr(expr, "inferred_type", None)
    if inferred is not None:
        return inferred
    if isinstance(expr, VarExpr) and expr.name in types:
        return types[expr.name]
    if isinstance(expr, OldExpr):
        return _expr_type(expr.expr, types, structs, spec_fns)
    if isinstance(expr, FieldExpr):
        obj_t = _expr_type(expr.target, types, structs, spec_fns)
        assert isinstance(obj_t, StructType)
        for f in structs[obj_t.name].fields:
            if f.name == expr.field:
                return f.type_ann
    if isinstance(expr, IndexExpr):
        arr_t = _expr_type(expr.target, types, structs, spec_fns)
        if isinstance(arr_t, MapType):
            return arr_t.val
        assert isinstance(arr_t, ArrayType)
        return arr_t.elem
    if isinstance(expr, EnumLit):
        return StructType(expr.enum_name, expr.span)
    if isinstance(expr, CallExpr):
        if expr.callee == "len":
            return PrimitiveType("int", expr.span)
        if expr.callee == "has_key":
            return PrimitiveType("bool", expr.span)
        if expr.callee == "get_or":
            mt = _expr_type(expr.args[0], types, structs, spec_fns)
            if isinstance(mt, MapType):
                return mt.val
        if expr.callee == "remove":
            return _expr_type(expr.args[0], types, structs, spec_fns)
        if expr.callee in spec_fns:
            return spec_fns[expr.callee].return_type
    return PrimitiveType("int", expr.span)


# ---------------------------------------------------------------------------
# Verifier
# ---------------------------------------------------------------------------


# Every `if` doubles the symbolic paths of the code after it. Separate paths give the clearest
# counterexamples, so a block joins them only after it has carried more than this many, and from then on
# after every statement.
MAX_LIVE_PATHS = 64


class Verifier:
    def __init__(self, program: Program, timeout_ms: int = 5000) -> None:
        self.program = program
        self.timeout_ms = timeout_ms
        self.structs: dict[str, StructDecl] = {}
        self.enums: dict[str, EnumDecl] = {}
        self.spec_fns: dict[str, SpecFnDecl] = {}
        self.fns: dict[str, FnDecl] = {}
        self.reg: Optional[Z3TypeRegistry] = None
        self._current_fn: Optional[FnDecl | SpecFnDecl] = None
        self._old_env: dict[str, z3.ExprRef] = {}
        self._caller_decreases: Optional[z3.ExprRef] = None
        self._recursive_scc: dict[str, int] = {}
        self._array_elem_axioms: list[z3.BoolRef] = []
        self._obligations: list[ProofObligation] = []

    def verify(self) -> VerificationReport:
        # Defense-in-depth: block forbidden constructs even if verifier called directly
        forbidden = check_forbidden(self.program)
        if forbidden:
            return VerificationReport(
                passed=False,
                errors=[v.to_dict() for v in forbidden],
            )

        try:
            checker = typecheck_program(self.program)
        except TypeCheckError as exc:
            return VerificationReport(
                passed=False,
                errors=[{"rule": "TYPE_ERROR", **e.to_dict()} for e in exc.errors],
            )

        self.load(checker, Z3TypeRegistry.of(checker))

        if not self.fns and not self.spec_fns:
            return VerificationReport(
                passed=False,
                errors=[{"rule": "EMPTY_PROGRAM", "message": "Nothing to verify: the file declares no fn or spec fn"}],
            )

        # Soundness check: reject body-less fn declarations in implementation files (prevents axiom injection)
        unimplemented = [fn for fn in self.fns.values() if fn.body is None]
        if unimplemented:
            return VerificationReport(
                passed=False,
                errors=[
                    {
                        "rule": "UNIMPLEMENTED_FUNCTION",
                        "message": f"Function '{fn.name}' has no body; body-less declarations are forbidden in verified implementations",
                        "line": fn.span.line,
                        "col": fn.span.col,
                    }
                    for fn in unimplemented
                ],
            )

        # Soundness check: allow direct/mutual recursion ONLY when EVERY fn in the cycle declares `decreases { ... }`
        rec_cycles = self._find_fn_recursion_cycles()
        unmeasured = [name for name in rec_cycles if self.fns[name].decreases is None]
        if unmeasured:
            return VerificationReport(
                passed=False,
                errors=[
                    {
                        "rule": "UNSUPPORTED_RECURSION",
                        "message": f"Recursive function call cycle involving '{name}' must declare a 'decreases {{ ... }}' clause to prove termination",
                        "line": self.fns[name].span.line,
                        "col": self.fns[name].span.col,
                    }
                    for name in unmeasured
                ],
            )

        fn_results: list[FunctionVerificationResult] = []
        all_passed = True

        for fn in self.fns.values():
            if fn.body is None:
                continue
            res = self._verify_function(fn)
            fn_results.append(res)
            if not res.passed:
                all_passed = False

        for spec in self.spec_fns.values():
            res = self._verify_function(spec)
            if not res.passed:
                fn_results.append(res)
                all_passed = False
        return VerificationReport(passed=all_passed, functions=fn_results)

    def load(self, checker: TypeChecker, reg: Z3TypeRegistry) -> None:
        self.structs = checker.structs
        self.enums = checker.enums
        self.spec_fns = checker.spec_fns
        self.fns = checker.fns
        self.reg = reg

    def verify_spec_fn(self, spec: SpecFnDecl) -> FunctionVerificationResult:
        """Check one spec fn on its own: defined on every input it requires, and true to its ensures."""
        return self._verify_function(spec)

    def prove(
        self, rule: str, message: str, span: Span, condition: z3.BoolRef, assumptions: list[z3.BoolRef],
        tracked: dict[str, tuple[z3.ExprRef, TypeNode]],
    ) -> Optional[VerificationFailure]:
        """Discharge a stand-alone obligation. Returns None only when Z3 proves it."""
        return self._solve_obligation(ProofObligation(
            fn_name="", rule=rule, message=message, line=span.line, col=span.col,
            condition=condition, assumptions=assumptions, array_elem_axioms=[], tracked=tracked))

    def _find_fn_recursion_cycles(self) -> list[str]:
        """Compute strongly connected components (Tarjan) of the `fn` call graph.

        Populates `self._recursive_scc` mapping each recursive function name to its SCC id,
        and returns all function names participating in any direct or mutual recursion cycle.
        """
        graph: dict[str, set[str]] = {}
        for name, fn in self.fns.items():
            callees: set[str] = set()
            if fn.body is not None:
                self._collect_fn_calls_stmts(fn.body, callees)
            graph[name] = callees

        index_counter = 0
        stack: list[str] = []
        on_stack: set[str] = set()
        indices: dict[str, int] = {}
        lowlink: dict[str, int] = {}
        sccs: list[list[str]] = []

        def strongconnect(v: str) -> None:
            nonlocal index_counter
            indices[v] = lowlink[v] = index_counter
            index_counter += 1
            stack.append(v)
            on_stack.add(v)
            for w in sorted(graph.get(v, set())):
                if w not in indices:
                    strongconnect(w)
                    lowlink[v] = min(lowlink[v], lowlink[w])
                elif w in on_stack:
                    lowlink[v] = min(lowlink[v], indices[w])
            if lowlink[v] == indices[v]:
                comp: list[str] = []
                while True:
                    w = stack.pop()
                    on_stack.remove(w)
                    comp.append(w)
                    if w == v:
                        break
                sccs.append(comp)

        for name in self.fns:
            if name not in indices:
                strongconnect(name)

        self._recursive_scc = {}
        cyclic: list[str] = []
        for scc_id, comp in enumerate(sccs):
            is_rec = len(comp) > 1 or (len(comp) == 1 and comp[0] in graph.get(comp[0], set()))
            if is_rec:
                for name in comp:
                    self._recursive_scc[name] = scc_id
                    cyclic.append(name)
        return cyclic

    def _collect_fn_calls_stmts(self, stmts: list[Stmt], out: set[str]) -> None:
        for s in stmts:
            if isinstance(s, LetStmt):
                self._collect_fn_calls_expr(s.value, out)
            elif isinstance(s, AssignStmt):
                self._collect_fn_calls_expr(s.target, out)
                self._collect_fn_calls_expr(s.value, out)
            elif isinstance(s, IfStmt):
                self._collect_fn_calls_expr(s.cond, out)
                self._collect_fn_calls_stmts(s.then_block, out)
                if s.else_block:
                    self._collect_fn_calls_stmts(s.else_block, out)
            elif isinstance(s, WhileStmt):
                self._collect_fn_calls_expr(s.cond, out)
                self._collect_fn_calls_stmts(s.body, out)
            elif isinstance(s, ReturnStmt) and s.value is not None:
                self._collect_fn_calls_expr(s.value, out)
            elif isinstance(s, ExprStmt):
                self._collect_fn_calls_expr(s.expr, out)

    def _collect_fn_calls_expr(self, e: Expr, out: set[str]) -> None:
        if isinstance(e, CallExpr):
            if e.callee in self.fns:
                out.add(e.callee)
            for a in e.args:
                self._collect_fn_calls_expr(a, out)
        elif isinstance(e, BinOp):
            self._collect_fn_calls_expr(e.left, out)
            self._collect_fn_calls_expr(e.right, out)
        elif isinstance(e, UnaryOp):
            self._collect_fn_calls_expr(e.operand, out)
        elif isinstance(e, IndexExpr):
            self._collect_fn_calls_expr(e.target, out)
            self._collect_fn_calls_expr(e.index, out)
        elif isinstance(e, FieldExpr):
            self._collect_fn_calls_expr(e.target, out)
        elif isinstance(e, StructLit):
            for _, v in e.fields:
                self._collect_fn_calls_expr(v, out)
        elif isinstance(e, ArrayLit):
            for el in e.elements:
                self._collect_fn_calls_expr(el, out)
        elif isinstance(e, CastExpr):
            self._collect_fn_calls_expr(e.expr, out)
        elif isinstance(e, IfExpr):
            self._collect_fn_calls_expr(e.cond, out)
            self._collect_fn_calls_expr(e.then_expr, out)
            self._collect_fn_calls_expr(e.else_expr, out)
        elif isinstance(e, MatchExpr):
            self._collect_fn_calls_expr(e.scrutinee, out)
            for arm in e.arms:
                self._collect_fn_calls_expr(arm.body, out)
        elif isinstance(e, MapLit):
            for k, v in e.entries:
                self._collect_fn_calls_expr(k, out)
                self._collect_fn_calls_expr(v, out)

    # ------------------------------------------------------------------
    # Single-Function Verification
    # ------------------------------------------------------------------

    def _verify_function(self, fn: FnDecl | SpecFnDecl) -> FunctionVerificationResult:
        assert self.reg is not None
        assert fn.body is not None

        self._current_fn = fn
        self._obligations = []
        self._array_elem_axioms = []

        env: dict[str, z3.ExprRef] = {}
        types: dict[str, TypeNode] = {}
        path_conds: list[z3.BoolRef] = []
        tracked: dict[str, tuple[z3.ExprRef, TypeNode]] = {}
        recursion = self.reg.recursion(fn, self.spec_fns) if isinstance(fn, SpecFnDecl) else None

        for p in fn.params:
            zv = self.reg.fresh_const(p.name, p.type_ann)
            env[p.name] = zv
            types[p.name] = p.type_ann
            tracked[p.name] = (zv, p.type_ann)
            # Keep quantifier-free bounds in base path_conds; defer Array<T> quantified element bounds to Stage 2
            stored = isinstance(fn, FnDecl)
            # Who calls a recursive spec fn proves the ranges of the numbers among its arguments, and nothing about those inside an array.
            ranges = recursion is None or isinstance(p.type_ann, PrimitiveType)
            qf_b = self.reg.type_bounds(zv, p.type_ann, stored=stored, include_array_quantifier=False, ranges=ranges)
            path_conds.extend(qf_b)
            full_b = self.reg.type_bounds(zv, p.type_ann, stored=stored, include_array_quantifier=True, ranges=ranges)
            if len(full_b) > len(qf_b):
                self._array_elem_axioms.extend(full_b)

        self._old_env = dict(env)

        init_state = SymState(env=env, types=types, path_conds=path_conds, tracked=tracked)
        # Assume requires clauses
        for req in fn.requires:
            req_z3 = self._spec(init_state, req, env, self._old_env, types)
            path_conds.append(req_z3)

        if fn.requires and self._is_unsatisfiable(path_conds, self._array_elem_axioms):
            # Every obligation would hold vacuously. Only a definite UNSAT counts: this is a guard against
            # meaningless PASS results, and an undecided query proves nothing about the contract.
            return FunctionVerificationResult(
                name=fn.name, passed=False, obligations_checked=1,
                failures=[VerificationFailure(
                    fn_name=fn.name, rule="contradictory_precondition",
                    message=f"The requires clauses of '{fn.name}' contradict each other, so any body would verify",
                    line=fn.span.line, col=fn.span.col)])

        self._caller_decreases = None
        if isinstance(fn, FnDecl) and fn.decreases is not None:
            self._caller_decreases = self._spec(init_state, fn.decreases, env, self._old_env, types)
            self._add_obligation(
                rule="fn_decreases_nonneg",
                message=f"Termination measure 'decreases' of '{fn.name}' may be negative on entry",
                span=fn.decreases.span,
                condition=self._caller_decreases >= 0,
                state=init_state,
            )

        if isinstance(fn, SpecFnDecl):
            if fn.decreases is not None:
                measure = self._spec(init_state, fn.decreases, env, env, types)
            if recursion is not None:
                self.reg.inside = replace(recursion, measure=measure)
            result = self._spec(init_state, fn.body, env, env, types)
            self.reg.inside = None
            self._check_ensures(init_state, result, fn.span)
            end_states = []
        else:
            end_states = self._exec_block(fn.body, [init_state])

        # Void fallthrough postcondition check
        is_void = isinstance(fn.return_type, PrimitiveType) and fn.return_type.name == "void"
        if is_void:
            for st in end_states:
                if not st.returned:
                    self._check_ensures(st, None, fn.span)

        # Solve all collected obligations
        failures: list[VerificationFailure] = []
        for ob in self._obligations:
            fail = self._solve_obligation(ob)
            if fail is not None:
                failures.append(fail)

        return FunctionVerificationResult(
            name=fn.name,
            passed=len(failures) == 0,
            obligations_checked=len(self._obligations),
            failures=failures,
        )

    def _is_unsatisfiable(self, conds: list[z3.BoolRef], about_types: list[z3.BoolRef]) -> bool:
        solver = z3.Solver()
        solver.set("timeout", min(self.timeout_ms, 1000))
        solver.add(*conds)
        if solver.check() == z3.unsat:
            return True
        solver.add(*about_types)
        return bool(about_types) and solver.check() == z3.unsat

    def _spec(self, state, expr, env, old, types, prior=()):
        """Evaluate a spec expression and require it to be defined.

        `prior` holds the earlier clauses of the same block. Clauses are read left to right, so a clause
        may rely on them for its own domain. That is sound because each one is an obligation of its own.
        """
        checks = []
        value = eval_spec_expr(expr, env, old, types, self.reg, self.spec_fns, checks)
        if checks:
            self._add_obligation(
                "spec_domain",
                "Specification may be undefined (index out of bounds, zero divisor, cast out of range, "
                "or unmet spec fn precondition)" if self.reg.inside is None else
                f"The body of '{self._current_fn.name}' may be undefined (index out of bounds, zero divisor, cast out of range, "
                "unmet spec fn precondition, or a call of itself whose `decreases` is negative or does not go down)",
                expr.span, z3.And(*checks), state, extra_conds=list(prior))
        return value

    def _add_obligation(
        self,
        rule: str,
        message: str,
        span: Span,
        condition: z3.BoolRef,
        state: SymState,
        extra_conds: Optional[list[z3.BoolRef]] = None,
    ) -> None:
        assert self._current_fn is not None
        assumptions = list(state.path_conds)
        if extra_conds:
            assumptions.extend(extra_conds)
        self._obligations.append(
            ProofObligation(
                fn_name=self._current_fn.name,
                rule=rule,
                message=message,
                line=span.line,
                col=span.col,
                condition=condition,
                assumptions=assumptions,
                array_elem_axioms=list(self._array_elem_axioms),
                tracked=dict(state.tracked),
            )
        )

    def _run_solver(
        self,
        assumptions: list[z3.BoolRef],
        negated_cond: z3.BoolRef,
        *,
        use_smt_tactic: bool = False,
        timeout_ms: Optional[int] = None,
    ) -> tuple[z3.CheckSatResult, z3.Solver]:
        solver = z3.Tactic("smt").solver() if use_smt_tactic else z3.Solver()
        solver.set("timeout", self.timeout_ms if timeout_ms is None else timeout_ms)
        solver.set("random_seed", 0)
        solver.set("smt.random_seed", 0)
        for a in assumptions:
            solver.add(a)
        solver.add(negated_cond)
        return solver.check(), solver

    def _minimize_counterexample(
        self,
        assumptions: list[z3.BoolRef],
        neg_cond: z3.BoolRef,
        tracked: dict[str, tuple[z3.ExprRef, TypeNode]],
        fallback_model: z3.ModelRef,
    ) -> z3.ModelRef:
        """Try a short Z3 Optimize pass to produce smaller, human-readable counterexamples.

        Soundness: Optimize only searches models satisfying the exact same constraints
        `assumptions + [neg_cond]`; any timeout, unknown, or Z3 error falls back to `fallback_model`.
        """
        assert self.reg is not None
        all_c = [*assumptions, neg_cond]
        if any(_contains_quantifier(e) for e in all_c):
            return fallback_model
        terms: list[z3.ArithRef] = []

        def collect_metrics(val: z3.ExprRef, t: TypeNode) -> None:
            if isinstance(t, PrimitiveType) and t.name != "bool" and t.name != "void":
                terms.append(z3.If(val >= 0, val, -val))
            elif isinstance(t, ArrayType):
                terms.append(self.reg.array_sort_info(t).len_acc(val))
            elif isinstance(t, StructType) and t.name not in self.enums:
                sinfo = self.reg.struct_sort_info(t.name)
                for f in sinfo.decl.fields:
                    collect_metrics(sinfo.accessors[f.name](val), f.type_ann)

        for _, (z3_val, tnode) in tracked.items():
            collect_metrics(z3_val, tnode)
        if not terms:
            return fallback_model
        try:
            opt = z3.Optimize()
            opt.set("timeout", min(250, self.timeout_ms))
            for a in assumptions:
                opt.add(a)
            opt.add(neg_cond)
            opt.minimize(z3.Sum(terms) if len(terms) > 1 else terms[0])
            if opt.check() == z3.sat:
                return opt.model()
        except z3.Z3Exception:
            return fallback_model
        return fallback_model

    def _solve_obligation(self, ob: ProofObligation) -> Optional[VerificationFailure]:
        assert self.reg is not None
        neg_cond = z3.Not(ob.condition)

        # Stage 0 (optional fast-path): if formula contains `mod` AND quantifiers, try sound EUF abstraction
        # of `mod` first (weakens theory -> UNSAT is 100% sound; avoids nonlinear mod + MBQI stalls).
        all_stage1 = ob.assumptions + [neg_cond]
        if any(_contains_mod(e) for e in all_stage1) and any(_contains_quantifier(e) for e in all_stage1):
            fn_mod = z3.Function(f"_zeta_umod_{self.reg._reg_id}", z3.IntSort(), z3.IntSort(), z3.IntSort())
            cache: dict[int, z3.ExprRef] = {}
            abs_assumptions = [_abstract_mod_expr(a, fn_mod, cache) for a in ob.assumptions]
            abs_neg = _abstract_mod_expr(neg_cond, fn_mod, cache)
            res0, _ = self._run_solver(abs_assumptions, abs_neg, use_smt_tactic=False)
            if res0 == z3.unsat:
                return None

        # Stage 1: fast SMT tactic without global Array<T> quantified element axioms.
        # Soundness: weaker assumptions -> UNSAT mathematically implies UNSAT under full assumptions.
        res, solver = self._run_solver(ob.assumptions, neg_cond, use_smt_tactic=True)
        if res == z3.unsat:
            return None

        # A counterexample whose maps have a few keys. Nobody has to invent a map with any number of keys for it, which the
        # solver often does not manage. Soundness: only an answer SAT counts, and it is a model of the full assumptions.
        few = self._few_keys([*ob.assumptions, *ob.array_elem_axioms, neg_cond])
        if few:
            full = [*ob.assumptions, *ob.array_elem_axioms, *few]
            example, its_solver = self._run_solver(full, neg_cond, timeout_ms=min(1_000, self.timeout_ms))
            if example == z3.sat:
                return self._counterexample(ob, full, neg_cond, its_solver)

        # Stage 2: fall back to full Z3 solver (with deferred array element axioms if any)
        # so counterexamples strictly obey element bounds and nonlinear/MBQI proofs get full power.
        used_assumptions = ob.assumptions
        if ob.array_elem_axioms or res == z3.unknown:
            used_assumptions = ob.assumptions + ob.array_elem_axioms
            res2, solver2 = self._run_solver(used_assumptions, neg_cond, use_smt_tactic=False)
            if res2 == z3.unsat:
                return None
            res, solver = res2, solver2

        if res == z3.sat:
            return self._counterexample(ob, used_assumptions, neg_cond, solver)

        # Never treat unknown as PASS!
        return VerificationFailure(
            fn_name=ob.fn_name,
            rule=f"{ob.rule}_unknown",
            message=f"{ob.message} (Z3 returned unknown: {solver.reason_unknown()})",
            line=ob.line,
            col=ob.col,
            counterexample={"_solver_reason": solver.reason_unknown()},
        )

    def _counterexample(self, ob: ProofObligation, assumptions: list[z3.BoolRef], neg_cond: z3.BoolRef, solver: z3.Solver) -> VerificationFailure:
        assert self.reg is not None
        model = self._minimize_counterexample(assumptions, neg_cond, ob.tracked, solver.model())
        return VerificationFailure(
            fn_name=ob.fn_name,
            rule=ob.rule,
            message=ob.message,
            line=ob.line,
            col=ob.col,
            counterexample={name: self.reg.extract_model_value(model, z3_val, tnode) for name, (z3_val, tnode) in ob.tracked.items()},
        )

    def _few_keys(self, formulas: list[z3.BoolRef]) -> list[z3.BoolRef]:
        """"No map that the formulas speak of has more than two keys." Nothing if they speak of no map."""
        assert self.reg is not None
        maps: dict[int, tuple[z3.ExprRef, MapSortInfo]] = {}

        def note(term: z3.ExprRef) -> bool:
            if z3.is_const(term) and term.decl().kind() == z3.Z3_OP_UNINTERPRETED and (info := self.reg.map_of_sort(term.sort())):
                maps[term.get_id()] = term, info
            return False

        for formula in formulas:
            _any_subterm(formula, note)
        found = []
        for term, info in maps.values():
            whole = info.empty()
            for _ in range(2):
                whole = z3.Store(whole, z3.Const(self.reg.fresh_name("key"), info.key_sort), z3.Const(self.reg.fresh_name("entry"), info.option))
            found.append(term == whole)
        return found

    def _check_ensures(self, state: SymState, ret_val: Optional[z3.ExprRef], span: Span) -> None:
        assert self._current_fn is not None and self.reg is not None
        # Only function parameters (post-state for mut params, entry-state for immutable params) and `result` are visible in ensures.
        ens_env: dict[str, z3.ExprRef] = {}
        ens_types: dict[str, TypeNode] = {}
        for p in self._current_fn.params:
            ens_env[p.name] = state.env[p.name] if p.mutable else self._old_env[p.name]
            ens_types[p.name] = p.type_ann
        ens_state = state.clone()
        if ret_val is not None:
            ens_env["result"] = ret_val
            ens_types["result"] = self._current_fn.return_type
            ens_state.tracked["result"] = (ret_val, self._current_fn.return_type)

        prior: list[z3.BoolRef] = []
        for idx, ens in enumerate(self._current_fn.ensures, start=1):
            ens_z3 = self._spec(ens_state, ens, ens_env, self._old_env, ens_types, prior)
            prior.append(ens_z3)
            self._add_obligation(
                rule="postcondition",
                message=f"Postcondition #{idx} of '{self._current_fn.name}' may not hold",
                span=ens.span,
                condition=ens_z3,
                state=ens_state,
            )

    # ------------------------------------------------------------------
    # Statement Symbolic Execution
    # ------------------------------------------------------------------

    def _exec_block(self, stmts: list[Stmt], states: list[SymState]) -> list[SymState]:
        # Track outer variable bindings per incoming state so inner `let` bindings never leak or overwrite shadowed outer vars
        declared_in_block: set[str] = {s.name for s in stmts if isinstance(s, LetStmt)}
        all_results: list[SymState] = []

        for init_st in states:
            base_env = dict(init_st.env)
            base_types = dict(init_st.types)
            shared_conds = len(init_st.path_conds)
            path_limit = MAX_LIVE_PATHS
            current = [init_st]
            for stmt in stmts:
                next_states: list[SymState] = []
                for st in current:
                    if st.returned:
                        next_states.append(st)
                    else:
                        next_states.extend(self._exec_stmt(stmt, st))
                live = [st for st in next_states if not st.returned]
                if len(live) > path_limit:
                    path_limit = 1
                    next_states = [st for st in next_states if st.returned] + [self._join(live, shared_conds)]
                current = next_states

            if declared_in_block:
                for st in current:
                    if st.returned:
                        continue
                    for name in declared_in_block:
                        if name in base_env:
                            st.env[name] = base_env[name]
                            st.types[name] = base_types[name]
                        else:
                            st.env.pop(name, None)
                            st.types.pop(name, None)
            all_results.extend(current)

        return all_results

    @staticmethod
    def _join(states: list[SymState], shared_conds: int) -> SymState:
        """Merge the live paths of one block into a single state.

        All of them extend the same first `shared_conds` conditions. Any two diverged at some `if`, where
        one assumed its condition and the other the negation, so at most one path condition is true and the
        nested If below selects exactly the values of the path that was taken.
        """
        guards = [z3.And(*st.path_conds[shared_conds:]) for st in states]
        joined = states[-1].clone()
        joined.path_conds = states[0].path_conds[:shared_conds] + [z3.Or(*guards)]
        for name in joined.env:
            value = joined.env[name]
            for guard, st in zip(reversed(guards[:-1]), reversed(states[:-1])):
                if not st.env[name].eq(value):
                    value = z3.If(guard, st.env[name], value)
            joined.env[name] = value
            if name in joined.tracked:
                joined.tracked[name] = (value, joined.types[name])
        return joined

    def _exec_stmt(self, stmt: Stmt, state: SymState) -> list[SymState]:
        assert self.reg is not None

        if isinstance(stmt, LetStmt):
            val_z3 = self._eval_exec_expr(stmt.value, state)
            var_type = stmt.inferred_type or stmt.type_ann or PrimitiveType("int", stmt.span)
            state.env[stmt.name] = val_z3
            state.types[stmt.name] = var_type
            state.tracked[stmt.name] = (val_z3, var_type)
            return [state]

        if isinstance(stmt, AssignStmt):
            val_z3 = self._eval_exec_expr(stmt.value, state)
            self._assign_target(stmt.target, val_z3, state)
            return [state]

        if isinstance(stmt, IfStmt):
            cond_z3 = self._eval_exec_expr(stmt.cond, state)
            then_st = state.clone()
            then_st.path_conds.append(cond_z3)
            then_out = self._exec_block(stmt.then_block, [then_st])

            else_st = state.clone()
            else_st.path_conds.append(z3.Not(cond_z3))
            if stmt.else_block is not None:
                else_out = self._exec_block(stmt.else_block, [else_st])
            else:
                else_out = [else_st]
            return then_out + else_out

        if isinstance(stmt, WhileStmt):
            return self._exec_while(stmt, state)

        if isinstance(stmt, AssertStmt):
            cond_z3 = self._spec(state, stmt.expr, state.env, self._old_env, state.types)
            self._add_obligation(
                rule="assert",
                message="Assertion may fail",
                span=stmt.span,
                condition=cond_z3,
                state=state,
            )
            state.path_conds.append(cond_z3)
            return [state]

        if isinstance(stmt, ReturnStmt):
            ret_val = self._eval_exec_expr(stmt.value, state) if stmt.value is not None else None
            self._check_ensures(state, ret_val, stmt.span)
            state.returned = True
            return [state]

        if isinstance(stmt, ExprStmt):
            self._eval_exec_expr(stmt.expr, state)
            return [state]

        return [state]

    def _assign_target(self, target: Expr, new_val: z3.ExprRef, state: SymState) -> None:
        """Every index is evaluated once, from the variable inwards, like the program does it. Then the parts are put back together."""
        assert self.reg is not None
        path: list[Expr] = []
        while isinstance(target, (IndexExpr, FieldExpr)):
            path.append(target)
            target = target.target
        if not isinstance(target, VarExpr):
            raise ValueError(f"Unsupported assignment target: {target!r}")

        inner = state.env[target.name]
        rebuild: list[Callable[[z3.ExprRef], z3.ExprRef]] = []
        for depth, step in enumerate(reversed(path)):
            is_last = depth == len(path) - 1
            of = _expr_type(step.target, state.types, self.structs, self.spec_fns)
            if isinstance(step, FieldExpr):
                assert isinstance(of, StructType)
                sinfo = self.reg.struct_sort_info(of.name)
                rebuild.append(lambda new, sinfo=sinfo, whole=inner, field=step.field: sinfo.ctor(
                    *(new if f.name == field else sinfo.accessors[f.name](whole) for f in sinfo.decl.fields)))
                inner = sinfo.accessors[step.field](inner)
                continue
            assert isinstance(step, IndexExpr)
            idx_val = self._eval_exec_expr(step.index, state)
            if isinstance(of, MapType):
                minfo = self.reg.map_sort_info(of)
                rebuild.append(lambda new, minfo=minfo, whole=inner, key=idx_val: minfo.put(whole, key, new))
                if not is_last:  # writing a new key is what maps are for, but a part of a missing value is nothing
                    inner = self._read_part(step, of, inner, idx_val, state)
                continue
            assert isinstance(of, ArrayType)
            info = self.reg.array_sort_info(of)
            rebuild.append(lambda new, info=info, whole=inner, i=idx_val: info.ctor(z3.Store(info.data_acc(whole), i, new), info.len_acc(whole)))
            if is_last:
                self._add_obligation(
                    rule="array_bounds",
                    message="Array index write may be out of bounds (requires 0 <= index < len(array))",
                    span=step.span,
                    condition=z3.And(idx_val >= 0, idx_val < info.len_acc(inner)),
                    state=state,
                )
            else:
                inner = self._read_part(step, of, inner, idx_val, state)

        for put in reversed(rebuild):
            new_val = put(new_val)
        state.env[target.name] = new_val
        if target.name in state.types:
            state.tracked[target.name] = (new_val, state.types[target.name])

    def _read_part(self, expr: IndexExpr, of: TypeNode, whole: z3.ExprRef, place: z3.ExprRef, state: SymState,
                   ec: Optional[list[z3.BoolRef]] = None) -> z3.ExprRef:
        """`whole[place]` in a program, where the place has to be proved to hold something."""
        assert self.reg is not None
        if isinstance(of, MapType):
            minfo = self.reg.map_sort_info(of)
            present, part, held = minfo.has(whole, place), minfo.get(whole, place), of.val
            rule, message = "map_key_present", "Map lookup key may not be present (requires has_key(map, key))"
        else:
            assert isinstance(of, ArrayType)
            info = self.reg.array_sort_info(of)
            present, part, held = z3.And(place >= 0, place < info.len_acc(whole)), z3.Select(info.data_acc(whole), place), of.elem
            rule, message = "array_bounds", "Array index read may be out of bounds (requires 0 <= index < len(array))"
        self._add_obligation(rule=rule, message=message, span=expr.span, condition=present, state=state, extra_conds=ec)
        # Explicitly propagate the limits of the part under a valid index for fast Z3 reasoning
        limits = self.reg.type_bounds(part, held, stored=True, include_array_quantifier=False)
        if limits:
            state.path_conds.append(z3.Implies(present, z3.And(*limits)))
        return part

    # ------------------------------------------------------------------
    # While Loop Verification (Invariant + Decreases + Havoc)
    # ------------------------------------------------------------------

    def _collect_modified_vars(self, stmts: list[Stmt], out: set[str], local: frozenset[str] = frozenset()) -> None:
        """Variables from outside `stmts` that they may write to. A `let` in them hides an outer variable of the same name."""
        for s in stmts:
            named: set[str] = set()
            if isinstance(s, AssignStmt):
                root = self._root_var(s.target)
                if root is not None:
                    named.add(root)
                self._collect_mut_call_args(s.value, named)
            elif isinstance(s, IfStmt):
                self._collect_mut_call_args(s.cond, named)
                self._collect_modified_vars(s.then_block, out, local)
                self._collect_modified_vars(s.else_block or [], out, local)
            elif isinstance(s, WhileStmt):
                self._collect_mut_call_args(s.cond, named)
                self._collect_modified_vars(s.body, out, local)
            elif isinstance(s, ExprStmt):
                self._collect_mut_call_args(s.expr, named)
            elif isinstance(s, (LetStmt, ReturnStmt)) and s.value is not None:
                self._collect_mut_call_args(s.value, named)
            out |= named - local
            if isinstance(s, LetStmt):
                local |= {s.name}

    def _collect_mut_call_args(self, expr: Expr, out: set[str]) -> None:
        # Only direct calls at statement boundaries can have effects.
        # TypeChecker rejects all nested effects before symbolic execution.
        if isinstance(expr, CallExpr) and expr.callee in self.fns:
            for arg, param in zip(expr.args, self.fns[expr.callee].params):
                if param.mutable and isinstance(arg, VarExpr):
                    out.add(arg.name)

    def _root_var(self, target: Expr) -> Optional[str]:
        if isinstance(target, VarExpr):
            return target.name
        if isinstance(target, (IndexExpr, FieldExpr)):
            return self._root_var(target.target)
        return None

    def _havoc_state(self, base: SymState, mod_vars: set[str], suffix: str) -> SymState:
        assert self.reg is not None
        st = base.clone()
        for v in sorted(mod_vars):
            if v in st.env and v in st.types:
                fresh = self.reg.fresh_const(self.reg.fresh_name(f"{v}_{suffix}"), st.types[v])
                st.env[v] = fresh
                st.tracked[v] = (fresh, st.types[v])
                qf_b = self.reg.type_bounds(fresh, st.types[v], stored=True, include_array_quantifier=False)
                st.path_conds.extend(qf_b)
                full_b = self.reg.type_bounds(fresh, st.types[v], stored=True, include_array_quantifier=True)
                if len(full_b) > len(qf_b):
                    self._array_elem_axioms.extend(full_b)
        return st

    def _exec_while(self, stmt: WhileStmt, state: SymState) -> list[SymState]:
        assert self.reg is not None

        # 0. Enforce presence of decreases clause for termination soundness
        if stmt.decreases is None:
            self._add_obligation(
                rule="loop_decreases_missing",
                message="while loop must declare a 'decreases { ... }' clause to prove termination",
                span=stmt.span,
                condition=z3.BoolVal(False),
                state=state,
            )

        # 1. Check loop invariants on entry
        prior: list[z3.BoolRef] = []
        for idx, inv in enumerate(stmt.invariants, start=1):
            inv_entry = self._spec(state, inv, state.env, self._old_env, state.types, prior)
            prior.append(inv_entry)
            self._add_obligation(
                rule="loop_invariant_entry",
                message=f"Loop invariant #{idx} may not hold on loop entry",
                span=inv.span,
                condition=inv_entry,
                state=state,
            )

        # Find all existing variables modified by the loop body
        mod_vars: set[str] = set()
        self._collect_modified_vars(stmt.body, mod_vars)
        mod_vars = {v for v in mod_vars if v in state.env}

        # 2. Arbitrary iteration state: havoc modified vars & assume invariants
        iter_state = self._havoc_state(state, mod_vars, "loop")
        for inv in stmt.invariants:
            inv_iter = eval_spec_expr(inv, iter_state.env, self._old_env, iter_state.types, self.reg, self.spec_fns)
            iter_state.path_conds.append(inv_iter)

        # Evaluate loop condition (safety checks inside cond must hold under invariant!)
        cond_iter = self._eval_exec_expr(stmt.cond, iter_state)
        iter_state.path_conds.append(cond_iter)

        # 3. Check decreases >= 0 at start of arbitrary iteration
        d_before: Optional[z3.ExprRef] = None
        if stmt.decreases is not None:
            d_before = self._spec(iter_state, stmt.decreases, iter_state.env, self._old_env, iter_state.types)
            self._add_obligation(
                rule="loop_decreases_nonneg",
                message="Loop termination measure 'decreases' may be negative while loop condition holds",
                span=stmt.decreases.span,
                condition=d_before >= 0,
                state=iter_state,
            )

        # 4. Execute loop body symbolically
        body_end_states = self._exec_block(stmt.body, [iter_state])

        # 5. For non-returning body paths, verify invariant preservation and strict decrease
        for end_st in body_end_states:
            if end_st.returned:
                continue
            prior = []
            for idx, inv in enumerate(stmt.invariants, start=1):
                inv_after = self._spec(end_st, inv, end_st.env, self._old_env, end_st.types, prior)
                prior.append(inv_after)
                self._add_obligation(
                    rule="loop_invariant_preserve",
                    message=f"Loop invariant #{idx} may not be preserved by loop body",
                    span=inv.span,
                    condition=inv_after,
                    state=end_st,
                )
            if stmt.decreases is not None and d_before is not None:
                d_after = self._spec(end_st, stmt.decreases, end_st.env, self._old_env, end_st.types, prior)
                self._add_obligation(
                    rule="loop_decreases_strict",
                    message="Loop termination measure 'decreases' does not strictly decrease on every iteration",
                    span=stmt.decreases.span,
                    condition=d_after < d_before,
                    state=end_st,
                )

        # 6. Post-loop exit state: havoc modified vars, assume invariants AND !cond
        exit_state = self._havoc_state(state, mod_vars, "after")
        for inv in stmt.invariants:
            inv_exit = eval_spec_expr(inv, exit_state.env, self._old_env, exit_state.types, self.reg, self.spec_fns)
            exit_state.path_conds.append(inv_exit)
        # Evaluate cond with executable semantics (without duplicating obligations already proved in iter_state)
        saved_ob_len = len(self._obligations)
        cond_exit = self._eval_exec_expr(stmt.cond, exit_state)
        del self._obligations[saved_ob_len:]
        exit_state.path_conds.append(z3.Not(cond_exit))
        return [exit_state]

    # ------------------------------------------------------------------
    # Executable Expression Evaluation (with Safety Checks & Short-Circuit)
    # ------------------------------------------------------------------

    def _eval_exec_expr(
        self,
        expr: Expr,
        state: SymState,
        extra_conds: Optional[list[z3.BoolRef]] = None,
    ) -> z3.ExprRef:
        assert self.reg is not None
        ec = list(extra_conds) if extra_conds else []

        if isinstance(expr, IntLit):
            return z3.IntVal(expr.value)

        if isinstance(expr, BoolLit):
            return z3.BoolVal(expr.value)

        if isinstance(expr, VarExpr):
            return state.env[expr.name]

        if isinstance(expr, CastExpr):
            v = self._eval_exec_expr(expr.expr, state, ec)
            if is_fixed_int_type(expr.target_type):
                assert isinstance(expr.target_type, PrimitiveType)
                lo, hi = INT_BOUNDS[expr.target_type.name]
                self._add_obligation(
                    rule="int_overflow",
                    message=f"Cast to {expr.target_type.name} may overflow [{lo}, {hi}]",
                    span=expr.span,
                    condition=z3.And(v >= lo, v <= hi),
                    state=state,
                    extra_conds=ec,
                )
            return v

        if isinstance(expr, UnaryOp):
            v = self._eval_exec_expr(expr.operand, state, ec)
            if expr.op == "!":
                return z3.Not(v)
            if expr.op == "-":
                res = -v
                t = expr.inferred_type
                if t is not None and is_fixed_int_type(t):
                    assert isinstance(t, PrimitiveType)
                    lo, hi = INT_BOUNDS[t.name]
                    self._add_obligation(
                        rule="int_overflow",
                        message=f"Unary negation overflow for {t.name} (must stay within [{lo}, {hi}])",
                        span=expr.span,
                        condition=z3.And(res >= lo, res <= hi),
                        state=state,
                        extra_conds=ec,
                    )
                return res
            raise ValueError(f"Unknown unary op: {expr.op}")

        if isinstance(expr, BinOp):
            op = expr.op
            # Short-circuit boolean operators propagate guards to RHS safety checks!
            if op == "&&":
                l = self._eval_exec_expr(expr.left, state, ec)
                r = self._eval_exec_expr(expr.right, state, ec + [l])
                return z3.And(l, r)
            if op == "||":
                l = self._eval_exec_expr(expr.left, state, ec)
                r = self._eval_exec_expr(expr.right, state, ec + [z3.Not(l)])
                return z3.Or(l, r)

            l = self._eval_exec_expr(expr.left, state, ec)
            r = self._eval_exec_expr(expr.right, state, ec)

            if op in ("+", "-", "*"):
                res = l + r if op == "+" else (l - r if op == "-" else l * r)
                t = expr.inferred_type
                if t is not None and is_fixed_int_type(t):
                    assert isinstance(t, PrimitiveType)
                    lo, hi = INT_BOUNDS[t.name]
                    self._add_obligation(
                        rule="int_overflow",
                        message=f"Fixed-width integer overflow on '{op}' for {t.name} (must stay within [{lo}, {hi}])",
                        span=expr.span,
                        condition=z3.And(res >= lo, res <= hi),
                        state=state,
                        extra_conds=ec,
                    )
                return res

            if op in ("/", "%"):
                self._add_obligation(
                    rule="div_by_zero",
                    message=f"Potential division/modulo by zero on '{op}'",
                    span=expr.span,
                    condition=r != 0,
                    state=state,
                    extra_conds=ec,
                )
                t = expr.inferred_type
                signed = isinstance(t, PrimitiveType) and t.name in SIGNED_FIXED_INT_TYPES
                if signed:
                    assert isinstance(t, PrimitiveType)
                    lo, _ = INT_BOUNDS[t.name]
                    self._add_obligation(
                        rule="int_overflow",
                        message=f"Signed division/modulo overflow ({t.name} MIN {op} -1)",
                        span=expr.span,
                        condition=z3.Not(z3.And(l == lo, r == -1)),
                        state=state,
                        extra_conds=ec + [r != 0],
                    )
                return z3_trunc_div(l, r, True) if op == "/" else z3_trunc_rem(l, r, True)

            if op == "==":
                return l == r
            if op == "!=":
                return l != r
            if op == "<":
                return l < r
            if op == "<=":
                return l <= r
            if op == ">":
                return l > r
            if op == ">=":
                return l >= r
            raise ValueError(f"Unsupported binary op: {op}")

        if isinstance(expr, IndexExpr):
            whole = self._eval_exec_expr(expr.target, state, ec)
            place = self._eval_exec_expr(expr.index, state, ec)
            return self._read_part(expr, _expr_type(expr.target, state.types, self.structs, self.spec_fns), whole, place, state, ec)

        if isinstance(expr, EnumLit):
            return self.reg.enum_sort_info(expr.enum_name).ctors[expr.variant]

        if isinstance(expr, MapLit):
            mt = expr.inferred_type
            assert isinstance(mt, MapType)
            minfo = self.reg.map_sort_info(mt)
            made = minfo.empty()
            for k_e, v_e in expr.entries:
                kv = self._eval_exec_expr(k_e, state, ec)
                made = minfo.put(made, kv, self._eval_exec_expr(v_e, state, ec))
            return made

        if isinstance(expr, MatchExpr):
            scrut = self._eval_exec_expr(expr.scrutinee, state, ec)
            arm_conds: list[z3.BoolRef] = []
            prior_miss: list[z3.BoolRef] = []
            arm_vals: list[z3.ExprRef] = []
            for arm in expr.arms:
                if arm.pattern is None:
                    arm_vals.append(self._eval_exec_expr(arm.body, state, ec + prior_miss))
                    arm_conds.append(z3.BoolVal(True))
                else:
                    ctor = self.reg.enum_sort_info(arm.pattern[0]).ctors[arm.pattern[1]]
                    hit = scrut == ctor
                    arm_vals.append(self._eval_exec_expr(arm.body, state, ec + prior_miss + [hit]))
                    arm_conds.append(hit)
                    prior_miss.append(z3.Not(hit))
            res_expr = arm_vals[-1]
            for cond_a, val_a in zip(reversed(arm_conds[:-1]), reversed(arm_vals[:-1])):
                res_expr = z3.If(cond_a, val_a, res_expr)
            return res_expr

        if isinstance(expr, FieldExpr):
            obj_val = self._eval_exec_expr(expr.target, state, ec)
            obj_t = _expr_type(expr.target, state.types, self.structs, self.spec_fns)
            assert isinstance(obj_t, StructType)
            sinfo = self.reg.struct_sort_info(obj_t.name)
            return sinfo.accessors[expr.field](obj_val)

        if isinstance(expr, StructLit):
            sinfo = self.reg.struct_sort_info(expr.struct_name)
            fmap = {fname: self._eval_exec_expr(fval, state, ec) for fname, fval in expr.fields}
            return sinfo.ctor(*[fmap[f.name] for f in sinfo.decl.fields])

        if isinstance(expr, ArrayLit):
            at = expr.inferred_type
            assert isinstance(at, ArrayType)
            info = self.reg.array_sort_info(at)
            data = z3.K(z3.IntSort(), self.reg.default_value(at.elem))
            for i, el in enumerate(expr.elements):
                data = z3.Store(data, z3.IntVal(i), self._eval_exec_expr(el, state, ec))
            return info.ctor(data, z3.IntVal(len(expr.elements)))

        if isinstance(expr, IfExpr):
            c = self._eval_exec_expr(expr.cond, state, ec)
            t = self._eval_exec_expr(expr.then_expr, state, ec + [c])
            e = self._eval_exec_expr(expr.else_expr, state, ec + [z3.Not(c)])
            return z3.If(c, t, e)

        if isinstance(expr, CallExpr):
            if expr.callee == "len":
                arr_val = self._eval_exec_expr(expr.args[0], state, ec)
                arr_t = _expr_type(expr.args[0], state.types, self.structs, self.spec_fns)
                assert isinstance(arr_t, ArrayType)
                info = self.reg.array_sort_info(arr_t)
                return info.len_acc(arr_val)

            if expr.callee == "has_key":
                mv = self._eval_exec_expr(expr.args[0], state, ec)
                kv = self._eval_exec_expr(expr.args[1], state, ec)
                mt = _expr_type(expr.args[0], state.types, self.structs, self.spec_fns)
                assert isinstance(mt, MapType)
                return self.reg.map_sort_info(mt).has(mv, kv)

            if expr.callee == "get_or":
                mv = self._eval_exec_expr(expr.args[0], state, ec)
                kv = self._eval_exec_expr(expr.args[1], state, ec)
                dv = self._eval_exec_expr(expr.args[2], state, ec)
                mt = _expr_type(expr.args[0], state.types, self.structs, self.spec_fns)
                assert isinstance(mt, MapType)
                minfo = self.reg.map_sort_info(mt)
                pres, val_e = minfo.has(mv, kv), minfo.get(mv, kv)
                vb = self.reg.type_bounds(val_e, mt.val, stored=True, include_array_quantifier=False)
                if vb:
                    state.path_conds.append(z3.Implies(pres, z3.And(*vb)))
                return z3.If(pres, val_e, dv)

            if expr.callee == "remove":
                mv = self._eval_exec_expr(expr.args[0], state, ec)
                kv = self._eval_exec_expr(expr.args[1], state, ec)
                mt = _expr_type(expr.args[0], state.types, self.structs, self.spec_fns)
                assert isinstance(mt, MapType)
                return self.reg.map_sort_info(mt).remove(mv, kv)

            if expr.callee in self.fns:
                callee = self.fns[expr.callee]
                arg_vals = [self._eval_exec_expr(a, state, ec) for a in expr.args]
                callee_pre_env = {p.name: v for p, v in zip(callee.params, arg_vals)}
                callee_types = {p.name: p.type_ann for p in callee.params}

                # Check callee preconditions
                for idx, req in enumerate(callee.requires, start=1):
                    req_z3 = eval_spec_expr(req, callee_pre_env, callee_pre_env, callee_types, self.reg, self.spec_fns)
                    self._add_obligation(
                        rule="call_precondition",
                        message=f"Precondition #{idx} of callee '{callee.name}' may not hold at call site",
                        span=expr.span,
                        condition=req_z3,
                        state=state,
                        extra_conds=ec,
                    )

                # Recursive call termination proof: measure must be >= 0 and strictly decrease
                if (
                    isinstance(self._current_fn, FnDecl)
                    and self._current_fn.name in self._recursive_scc
                    and self._recursive_scc.get(callee.name) == self._recursive_scc[self._current_fn.name]
                    and callee.decreases is not None
                    and self._caller_decreases is not None
                ):
                    domain: list[z3.BoolRef] = []
                    callee_dec = eval_spec_expr(
                        callee.decreases, callee_pre_env, callee_pre_env, callee_types, self.reg, self.spec_fns, domain
                    )
                    if domain:
                        self._add_obligation(
                            rule="spec_domain",
                            message=f"Termination measure 'decreases' of '{callee.name}' may be undefined for these arguments",
                            span=expr.span,
                            condition=z3.And(*domain),
                            state=state,
                            extra_conds=ec,
                        )
                    self._add_obligation(
                        rule="fn_decreases_nonneg",
                        message=f"Recursive call to '{callee.name}' has negative termination measure",
                        span=expr.span,
                        condition=callee_dec >= 0,
                        state=state,
                        extra_conds=ec,
                    )
                    self._add_obligation(
                        rule="fn_decreases_strict",
                        message=f"Recursive call to '{callee.name}' does not strictly decrease termination measure",
                        span=expr.span,
                        condition=callee_dec < self._caller_decreases,
                        state=state,
                        extra_conds=ec,
                    )

                # Modular abstraction: fresh symbolic return value + post-state for mut params
                callee_post_env = dict(callee_pre_env)
                for arg_expr, param in zip(expr.args, callee.params):
                    if param.mutable and isinstance(arg_expr, VarExpr):
                        new_v = self.reg.fresh_const(self.reg.fresh_name(f"{arg_expr.name}_call"), param.type_ann)
                        callee_post_env[param.name] = new_v
                        state.env[arg_expr.name] = new_v
                        state.tracked[arg_expr.name] = (new_v, param.type_ann)
                        state.path_conds.extend(self.reg.type_bounds(new_v, param.type_ann, stored=True))

                is_void = isinstance(callee.return_type, PrimitiveType) and callee.return_type.name == "void"
                if is_void:
                    ret_sym = z3.IntVal(0)
                else:
                    ret_sym = self.reg.fresh_const(self.reg.fresh_name(f"ret_{callee.name}"), callee.return_type)
                    callee_post_env["result"] = ret_sym
                    callee_types["result"] = callee.return_type
                    state.path_conds.extend(self.reg.type_bounds(ret_sym, callee.return_type, stored=True))

                # Assume callee postconditions
                for ens in callee.ensures:
                    ens_z3 = eval_spec_expr(ens, callee_post_env, callee_pre_env, callee_types, self.reg, self.spec_fns)
                    if ec:
                        state.path_conds.append(z3.Implies(z3.And(*ec), ens_z3))
                    else:
                        state.path_conds.append(ens_z3)
                return ret_sym

            raise ValueError(f"Unsupported call in executable expression: {expr.callee}")

        raise TypeError(f"Unsupported executable expression: {expr!r}")


def same_by_induction(one: SpecFnDecl, other: SpecFnDecl, beside_one: dict[str, SpecFnDecl], beside_other: dict[str, SpecFnDecl], reg: Z3TypeRegistry,
                      timeout_ms: int) -> bool:
    """Have two recursive spec fns with the same parameters, `requires` and `decreases` the same value wherever `requires` holds?

    `one` has to be proved on its own before. Here the values of inner calls come from unknown functions, and the two bodies have to
    agree whatever these are. So `other` is the body of `one` with the values of `other` inside. Every inner call of `one` is allowed
    and has a smaller measure, where the values are the same by induction."""
    assert one.decreases is not None
    sorts = [*(reg.z3_sort(p.type_ann) for p in one.params), reg.z3_sort(one.return_type)]
    inner, outer = (z3.Function(reg.fresh_name(f"{one.name}!{what}"), *sorts) for what in ("inner", "outer"))
    inputs = {p.name: reg.fresh_const(reg.fresh_name(p.name), p.type_ann) for p in one.params}
    types = {p.name: p.type_ann for p in one.params}
    measure = eval_spec_expr(one.decreases, inputs, inputs, types, reg, beside_one)
    shared = Recursion(one.name, inner, outer, list(inputs.values()), measure, measure)
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    for p in one.params:
        solver.add(*reg.type_bounds(inputs[p.name], p.type_ann, ranges=isinstance(p.type_ann, PrimitiveType)))
    solver.add(*[eval_spec_expr(r, inputs, inputs, types, reg, beside_one) for r in one.requires])
    solver.add(reg.read_body(one, beside_one, shared) != reg.read_body(other, beside_other, shared))
    return solver.check() == z3.unsat


def verify_program(program: Program, timeout_ms: int = 5000) -> VerificationReport:
    return Verifier(program, timeout_ms=timeout_ms).verify()
