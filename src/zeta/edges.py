"""Situations that only just pass, and how far each input can move from there until the answer is no longer yes.

A contract may use the age and the amount, and still lack the rule "above 300, buyers have to be 21". No near miss points
there, and in the usual questions the buyer is 500 years old. But take a case in which every limit of the contract is met
exactly, so that everything about it is borderline: 18 years, 500 to pay, 21 points. Whoever knows one more rule will most
likely say no here, or give another range when asked "nothing else changes: for which ages is the answer still yes?".

A contract can also be too strict: it always refuses country 3, although small amounts are fine. For that the question is
turned around: "everything else is as favourable as you like: for which countries can the answer be yes at all?".

This works for functions that answer yes or no, and for those that answer with a code: 0 = no, 1 = a clerk decides, 2 = yes.
There "yes" is replaced by one of the codes, the `aim`: "for which ages is it still 2?". `Span` is the question, see
scenes.py; without a situation it is the second kind. This module works out the values for which a contract says yes, as a range with a few exceptions, and judges what
a person said about it. Whatever the solver cannot settle is reported as undecided, never as agreement.
"""

from __future__ import annotations

from typing import TYPE_CHECKING, Any, Iterable, Iterator, Optional

import z3

from zeta.ast_nodes import ArrayType, MapType, PrimitiveType, StructType, TypeNode, is_bool_type, is_int_type
from zeta.contract_checks import MAX_LONG_ARRAY, ContractModel, Leaf, Outcome, Typed, equals, find_alike, to_z3, written_out
from zeta.instances import _parts
from zeta.interp import Undecided
from zeta.mutate import answers_with_code

if TYPE_CHECKING:
    from zeta.scenes import Answer, Env, Explorer, Fact, Path, Question

MAX_ANSWERS = 6  # a function with more different results than this calculates something, see scales.py
MAX_GAPS = 4  # with more exceptions than this it is no longer "a range, except for ..."
_MAX_LENGTHS = 12  # how many lengths of an empty array are looked at one by one
_MAX_PARTS = 8  # how many situations are combined to see for which values the answer can be yes at all
_COMPARISONS = (z3.Z3_OP_LE, z3.Z3_OP_LT, z3.Z3_OP_GE, z3.Z3_OP_GT)


Aim = Optional[int | str]  # the result that is asked about, a number or a value of an enum; None is "yes"


def answers_yes(model: ContractModel) -> bool:
    return model.returns_value and is_bool_type(model.fn.return_type)


def can_answer(model: ContractModel, aim: Aim) -> bool:
    """Is this a result that the function could have at all, going by its type?"""
    return answers_yes(model) if aim is None else model.returns_value and is_int_type(model.fn.return_type)


def has_result(model: ContractModel, aim: Aim) -> bool:
    """The same for a result by name, which is a value of an enum."""
    from zeta.scenes import variants

    return aim in variants(model.fn.return_type, model.reg.enums) if isinstance(aim, str) else can_answer(model, aim)


def _hits(post: Outcome, aim: Aim) -> z3.BoolRef:
    return post["result"] if aim is None else equals(post["result"], aim)


def _is(result: Any, aim: Aim) -> bool:
    return result is True if aim is None else result == aim and not isinstance(result, bool)


def _named(aim: Aim) -> str:
    return "say yes" if aim is None else f"give {aim}"


def _is_len_path(path: Path) -> bool:
    return bool(path) and path[-1] == "#"


class Edges:
    """Answers for one contract, remembered per question."""

    def __init__(self, explorer: Explorer) -> None:
        self.explorer = explorer
        self._aims: dict[str, list[Aim]] = {}
        self._limits: dict[tuple[str, Aim], list[z3.BoolRef]] = {}
        self._kinds: dict[tuple[str, Aim], range] = {}
        self._conditions: dict[str, list[z3.BoolRef]] = {}
        self._corners: dict[tuple[str, Aim], list[Env]] = {}
        self._vast: dict[tuple[str, Aim], list[tuple[Env, dict[Path, int], list[int]]]] = {}
        self._lines: dict[str, Optional[Answer]] = {}
        self._parts: dict[tuple[str, Path, Aim], Optional[list[Answer]]] = {}

    # ------------------------------------------------------------------
    # Yes, or one of the codes
    # ------------------------------------------------------------------

    def aims(self, function: str) -> list[Aim]:
        """The results to ask about: "yes", or every code that can come out except for one. If somebody means something else
        than the contract, two results differ, and at most one of them is the one that is left out. Raises Undecided."""
        if function not in self._aims:
            model = self.explorer.models[function]
            codes = [] if answers_yes(model) else self.results(function)
            # The result with the most borderline cases is usually "none of the others".
            spare = max(codes, key=lambda v: (len(self.corners(function, v)), -codes.index(v)), default=None)
            self._aims[function] = [None] if answers_yes(model) else [v for v in codes if v != spare]
        return self._aims[function]

    def results(self, function: str) -> list[Any]:
        """All results of a function that answers with a code; empty for any other function. Raises Undecided."""
        from zeta.scenes import MAX_CODES, variants

        ex, model = self.explorer, self.explorer.models[function]
        if named := variants(model.fn.return_type, ex.enums):
            return [] if ex.examples[function] is None or not model.returns_value or len(named) > MAX_CODES else [v for v in named if self._occurs(model, v)]
        if answers_yes(model) or not can_answer(model, 0) or ex.examples[function] is None or not answers_with_code(ex.items, model.fn):
            return []
        post = model.after
        variables, claims, x = [*model.typed(model.inputs), *model.typed(post)], [model.requires, model.ensures(post)], post["result"]
        found: list[int] = []
        while len(found) <= MAX_ANSWERS:
            values = ex._find(variables, *claims, *[x != v for v in found])
            if not isinstance(values, list):
                if ex._never(variables, *claims, *[x != v for v in found]) is True:
                    return sorted(found)
                # It may take thousands of items to get this result.
                values = find_alike(ex.reg, variables, [*claims, *[x != v for v in found]], 1000)
                if values is None:
                    raise Undecided(f"Z3 cannot tell which results {function} can have")
            found.append(int(values[-1]))
        return []

    def _occurs(self, model: ContractModel, result: str) -> bool:
        post = model.after
        never = self.explorer._never([*model.typed(model.inputs), *model.typed(post)], model.requires, model.ensures(post), _hits(post, result))
        if never is None:
            raise Undecided(f"Z3 cannot tell whether {model.fn.name} can {_named(result)}")
        return not never

    # ------------------------------------------------------------------
    # Borderline situations
    # ------------------------------------------------------------------

    def limits(self, function: str, aim: Aim = None) -> list[z3.BoolRef]:
        """For each comparison of inputs in an ensures clause: "it is met or missed by nothing, and the answer depends on it"."""
        if (function, aim) in self._limits:
            return self._limits[function, aim]
        model = self.explorer.models[function]
        inputs, seen, found = {v.get_id() for v in model.inputs.values()}, set(), []
        tests = self._conditions[function] = []

        def about_inputs(e: z3.ExprRef) -> bool:
            """No outcome, no bound variable, and at least one input."""
            known, todo, some = set(), [e], False
            while todo:
                n = todo.pop()
                if n.get_id() in known:
                    continue
                known.add(n.get_id())
                if not z3.is_app(n):
                    return False
                if z3.is_const(n) and n.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                    if n.get_id() not in inputs:
                        return False
                    some = True
                todo += n.children()
            return some

        def visit(e: z3.ExprRef) -> None:
            if e.get_id() in seen or z3.is_quantifier(e):
                return
            seen.add(e.get_id())
            kind = e.decl().kind() if z3.is_app(e) else None
            if z3.is_bool(e) and not any(map(z3.is_bool, e.children())) and about_inputs(e):
                tests.append(e)
            if kind in _COMPARISONS and about_inputs(e):
                left, right = e.children()
                step = {z3.Z3_OP_LE: 1, z3.Z3_OP_LT: -1, z3.Z3_OP_GE: -1, z3.Z3_OP_GT: 1}[kind]
                decides = [z3.Not(z3.substitute(allowed, (e, z3.Not(e)))) for allowed in conditions if not z3.is_true(e) and not z3.is_false(e)]
                claim = z3.And(z3.Or(left == right, left == right + step), *decides)
                if not any(claim.eq(other) for other in found):
                    found.append(claim)
            for child in e.children():
                visit(child)

        post = model.after
        promises = [c for whole in [model.ensures(post)] for c in (whole.children() if z3.is_and(whole) else [whole])]
        # Usually a clause says `result == E`. Then E without one of its comparisons shows whether that one matters here:
        # the limit for members is of no interest while we look at somebody who is not a member.
        sides = [c.children() for c in promises if z3.is_eq(c) and any(side.eq(post["result"]) for side in c.children())]
        conditions = [other for pair in sides for other in pair if not other.eq(post["result"]) and about_inputs(other)][:1]
        if aim is not None:  # codes are described in many ways; the promises must not allow this result without the comparison
            conditions = [z3.substitute(model.ensures(post), (post["result"], _hits(post, aim).arg(1)))]
        visit(model.ensures(post))
        self._kinds[function, aim] = range(len(found), len(found) + len(kinds := self._values(function, aim, has_limits=bool(found))))
        found += kinds
        self._limits[function, aim] = found
        return found

    def _values(self, function: str, aim: Aim, *, has_limits: bool = False) -> list[z3.BoolRef]:
        """"It is a member", "it is no member", "it is of kind 2": one claim for each value of a flag or code that the promises
        look at. Includes compact codes (<= 6 values) for code-returning functions with numeric limits so 2-wise pairs are covered."""
        ex, model = self.explorer, self.explorer.models[function]
        used, codes, found = ex.influence.mentions(function).ensures, ex.codes(function), []
        for path, t in ex._leaves(model):
            if path in used and ((is_bool_type(t) or aim is None and path in codes) or (has_limits and path in codes and len(codes[path]) <= 6)) and ex.influence.changes(function, path) is not False:
                value = model.get(model.inputs, Leaf(path[0], path[1:], t))
                found += [value, z3.Not(value)] if is_bool_type(t) else [equals(value, v) for v in codes[path]]
        return found

    def corners(self, function: str, aim: Aim = None) -> list[Env]:
        """Situations with this answer, each with as many limits met exactly as possible. Together they show every limit
        that can be met exactly at all, plus 2-wise covering pairs of discrete conditions. Raises Undecided."""
        if (function, aim) not in self._corners:
            ex, model = self.explorer, self.explorer.models[function]
            if not has_result(model, aim):
                return self._corners.setdefault((function, aim), [])
            limits, post = self.limits(function, aim), model.after
            variables = [*model.typed(model.inputs), *model.typed(post)]
            yes, found, kinds = [model.requires, model.ensures(post), _hits(post, aim)], [], self._kinds[function, aim]
            # Everything can be borderline for people of one kind only, and the rule that is missing may be about the others.
            # Also pair discrete flags/codes pairwise (2-wise covering) so forgotten "A && B ==> reject" rules are caught.
            pairs_2wise = [[k1, k2] for k1 in kinds for k2 in range(k1 + 1, kinds.stop)] if len(kinds) <= 8 else []
            # What takes more items than anybody can be shown is no situation to ask about. The number of items still is.
            lengths = {path: ex.reg.array_sort_info(t).len_acc(model.get(model.inputs, Leaf(path[0], path[1:], t))) for path, t in ex._leaves(model) if isinstance(t, ArrayType)}
            vast = bool(lengths) and any(z3.is_int_value(p) and p.as_long() >= MAX_LONG_ARRAY for p in _parts(limits))
            short, far = [n <= MAX_LONG_ARRAY for n in lengths.values()] if vast else [], self._vast.setdefault((function, aim), [])
            left = [[k, i] for k in kinds for i in range(kinds.start)] + pairs_2wise + [[i] for i in range(len(limits))]
            while left or not found:
                held = left[0] if left else []
                left = left[1:]
                never = ex._never(variables, *yes, *short, *(limits[i] for i in held))
                if never is None:
                    raise Undecided(f"Z3 cannot tell whether {function} can only just {_named(aim)}")
                if never:  # cannot be met exactly with the answer yes, or nothing can
                    if held and vast and not any(set(held) <= set(met_) for _, _, met_ in far):
                        if (found_ := self._beyond(model, [*yes, *(limits[i] for i in held)])) is not None:
                            far.append((*found_, held))
                    if held:
                        continue
                    break
                for i in range(len(limits)):
                    if i not in held and ex._attempts(variables, [*yes, *short, *(limits[j] for j in (*held, i))], [(0, 300), (1, 300)]) == z3.sat:
                        held.append(i)
                example = ex.examples[function]
                guide = [*example.values(), *(ex._guess(t, example, model) for t in model.output_types.values())] if example is not None else None
                claims = [*yes, *short, *(limits[i] for i in held)]
                inputs = ex.near(variables, claims, guide) if guide is not None else ex._find(variables, *claims)
                if not isinstance(inputs, list):
                    raise Undecided(f"Z3 finds no values with which {function} can only just {_named(aim)}")
                found.append(dict(zip(model.inputs, inputs)))
                met = self.met(function, found[-1], aim)
                left = [goal for goal in left if not met.issuperset(goal)]
            self._corners[function, aim] = found
        return self._corners[function, aim]

    def _beyond(self, model: ContractModel, claims: list[z3.BoolRef]) -> Optional[tuple[Env, dict[Path, int]]]:
        """A situation with more equal items than anybody can be shown, with only one of them written down, and how many it has."""
        from zeta.scenes import get

        ex, inputs = self.explorer, model.typed(model.inputs)
        example = ex.examples[model.fn.name] or {}
        usual = [model.get(model.inputs, leaf) == to_z3(ex.reg, get(example, path), t, "example") for path, t in ex._leaves(model)
                 if example and not isinstance(t, (ArrayType, MapType)) for leaf in [Leaf(path[0], path[1:], t)]]
        for wishes in (usual, []):
            found = find_alike(ex.reg, inputs, [*claims, *wishes], 1000, model.typed(model.after))
            if found is not None:
                values = dict(zip(model.inputs, found))
                lengths = {(*path, "#"): get(values, path).length for path, t in ex._leaves(model) if isinstance(t, ArrayType)}
                return {n: written_out(v, 1) for n, v in values.items()}, {path: n for path, n in lengths.items() if n > MAX_LONG_ARRAY}
        return None

    def met(self, function: str, inputs: Env, aim: Aim = None) -> frozenset[int]:
        """The limits that this situation meets exactly."""
        model = self.explorer.models[function]
        here = list(zip(model.inputs.values(), self.explorer.constants(model, inputs).values()))
        return frozenset(i for i, limit in enumerate(self.limits(function, aim)) if z3.is_true(z3.simplify(z3.substitute(limit, *here))))

    # ------------------------------------------------------------------
    # One line through a situation
    # ------------------------------------------------------------------

    def _on_line(self, model: ContractModel, inputs: Env, path: Path, valid_only: bool = False, aim: Aim = None) -> tuple[z3.ArithRef, Any, Any]:
        """x, and two functions: can the answer be yes for some x with these properties, and can it be anything else?

        With `valid_only` the question is whether the input is acceptable, whatever comes out."""
        from zeta.scenes import get

        ex, t = self.explorer, self._type(model, path)
        x = ex.reg.fresh_const(ex.reg.fresh_name("line"), t) if isinstance(t, StructType) else z3.Int(ex.reg.fresh_name("line"))
        if not inputs:
            return self._anywhere(model, path, x, aim)
        if _is_len_path(path) and not get(inputs, path[:-1]):
            return self._any_items(model, inputs, path[:-1], x, valid_only, aim)
        if _is_len_path(path):
            env, flag = self._stretched(model, inputs, path, x), [x >= 0]
        else:
            env = model.replace(ex.constants(model, inputs), Leaf(path[0], path[1:], t), x == 1 if is_bool_type(t) else x)
            flag = [x >= 0, x <= 1] if is_bool_type(t) else []
        valid = z3.And(*[model.clause(r, env, env) for r in model.fn.requires])
        post: Outcome = {} if valid_only else model.after
        hit = z3.BoolVal(True) if valid_only else _hits(post, aim)
        permitted = z3.BoolVal(True) if valid_only else model.ensures(post, env)
        variables = [(x, PrimitiveType("int", None) if flag else t), *([] if valid_only else model.typed(post))]  # type: ignore[arg-type]

        def exists(claims: Iterable[z3.BoolRef], *where: z3.BoolRef) -> Optional[bool]:
            never = ex._never(variables, *[z3.simplify(c) for c in claims], *flag, *where)
            return None if never is None else not never

        def yes(*where: z3.BoolRef) -> Optional[bool]:
            return exists([valid, permitted, hit], *where)

        def no(*where: z3.BoolRef) -> Optional[bool]:
            return exists([z3.Or(z3.Not(valid), z3.And(permitted, z3.Not(hit)))], *where)

        return x, yes, no

    def _stretched(self, model: ContractModel, inputs: Env, path: Path, length: z3.ArithRef) -> Outcome:
        """The situation with an array of this length. Every item that is not there yet is like the first one."""
        from zeta.scenes import get

        ex, base = self.explorer, path[:-1]
        arr_t, items = self._type(model, base), get(inputs, base)
        assert isinstance(arr_t, ArrayType) and items
        data = z3.K(z3.IntSort(), to_z3(ex.reg, items[0], arr_t.elem, "fill"))
        for i, item in enumerate(items):
            data = z3.Store(data, z3.IntVal(i), to_z3(ex.reg, item, arr_t.elem, "item"))
        return model.replace(ex.constants(model, inputs), Leaf(base[0], base[1:], arr_t), ex.reg.array_sort_info(arr_t).ctor(data, length))

    def _meets(self, function: str, fact: Fact, length: int, goal: list[int], aim: Aim) -> bool:
        """Is somebody's situation exactly at these limits with so many items?"""
        from zeta.scenes import get

        model = self.explorer.models[function]
        if not get(fact.inputs, fact.path[:-1]):
            return False
        here = list(zip(model.inputs.values(), self._stretched(model, fact.inputs, fact.path, z3.IntVal(length)).values()))
        return all(z3.is_true(z3.simplify(z3.substitute(self.limits(function, aim)[i], *here))) for i in goal)

    def _any_items(self, model: ContractModel, inputs: Env, base: Path, x: z3.ArithRef, valid_only: bool, aim: Aim) -> tuple[z3.ArithRef, Any, Any]:
        """The same for the length of an array that is empty here. What is in a longer one is not said anywhere, so a length
        counts if the answer can be yes for some items. That it cannot is only said where it is proved for all items."""
        ex, t = self.explorer, self._type(model, base)
        assert isinstance(t, ArrayType)
        info, array = ex.reg.array_sort_info(t), ex.reg.fresh_const(ex.reg.fresh_name("items"), t)
        post: Outcome = {} if valid_only else model.after

        def claims(items: z3.ExprRef) -> list[z3.BoolRef]:
            env = model.replace(ex.constants(model, inputs), Leaf(base[0], base[1:], t), items)
            return [*(model.clause(r, env, env) for r in model.fn.requires), *([] if valid_only else [model.ensures(post, env), _hits(post, aim)])]

        after: Typed = [] if valid_only else model.typed(post)
        number = PrimitiveType("int", None)  # type: ignore[arg-type]
        here = [info.len_acc(array) == x, *(z3.simplify(c) for c in claims(array))]
        # Most of the time equal items will do.
        item = ex.reg.fresh_const(ex.reg.fresh_name("item"), t.elem)
        alike = [x >= 0, *(z3.simplify(c) for c in claims(info.ctor(z3.K(z3.IntSort(), item), x)))]
        found = ex._find([(x, number), (item, t.elem), *after], *alike, x >= 1)
        one = to_z3(ex.reg, found[1], t.elem, "item") if isinstance(found, list) else ex.reg.default_value(t.elem)
        *valid, permitted, hit = [*(z3.substitute(c, (item, one)) for c in alike[1:]), *([z3.BoolVal(True)] * 2 if valid_only else [])]

        def yes(*where: z3.BoolRef) -> Optional[bool]:
            if ex._attempts([(x, number), (item, t.elem), *after], [*alike, *where], [(0, 300)]) == z3.sat:
                return True
            never = ex._never([(x, number), (array, t), *after], *here, *where)
            return None if never is None else not never

        def no(*where: z3.BoolRef) -> Optional[bool]:
            left = list(where)
            for _ in range(_MAX_LENGTHS):
                doubtful = ex._find([(x, number), *after], x >= 0, z3.Or(z3.Not(z3.And(*valid)), z3.And(permitted, z3.Not(hit))), *left)
                if not isinstance(doubtful, list):
                    return False if doubtful == z3.unsat else None
                if (possible := yes(x == doubtful[0])) is not True:
                    return None if possible is None else True
                left.append(x != doubtful[0])
            return None

        return x, yes, no

    def _anywhere(self, model: ContractModel, path: Path, x: z3.ArithRef, aim: Aim) -> tuple[z3.ArithRef, Any, Any]:
        """The same if everything else may be chosen freely: can it be yes, and are there acceptable inputs at all?"""
        ex, post, t = self.explorer, model.after, self._type(model, path)
        if _is_len_path(path):
            base = path[:-1]
            arr_t = self._type(model, base)
            assert isinstance(arr_t, ArrayType)
            value = ex.reg.array_sort_info(arr_t).len_acc(model.get(model.inputs, Leaf(base[0], base[1:], arr_t)))
            here = z3.And(x == value, x >= 0)
        else:
            value = model.get(model.inputs, Leaf(path[0], path[1:], t))
            here = x == (z3.If(value, z3.IntVal(1), z3.IntVal(0)) if is_bool_type(t) else value)
        inputs = [(x, t if isinstance(t, StructType) else PrimitiveType("int", None)), *model.typed(model.inputs)]  # type: ignore[arg-type]

        def yes(*where: z3.BoolRef) -> Optional[bool]:
            never = ex._never([*inputs, *model.typed(post)], here, model.requires, model.ensures(post), _hits(post, aim), *where)
            return None if never is None else not never

        def acceptable(*where: z3.BoolRef) -> Optional[bool]:
            never = ex._never(inputs, here, model.requires, *where)
            return None if never is None else not never

        return x, yes, acceptable

    def _together(self, function: str, path: Path, ends: Iterable[int], aim: Aim = None) -> Optional[list[Answer]]:
        """Ranges that are together all values for which the answer can be yes; None if they are too many. Raises Undecided.

        The situations with the most extreme values (`ends`) usually show the most."""
        if (function, path, aim) in self._parts:
            return self._parts[function, path, aim]
        ex, model, found = self.explorer, self.explorer.models[function], []
        x, yes, _ = self._anywhere(model, path, z3.Int(ex.reg.fresh_name("part")), aim)
        if _is_len_path(path):
            base = path[:-1]
            arr_t = self._type(model, base)
            assert isinstance(arr_t, ArrayType)
            value = ex.reg.array_sort_info(arr_t).len_acc(model.get(model.inputs, Leaf(base[0], base[1:], arr_t)))
        else:
            value = model.get(model.inputs, Leaf(path[0], path[1:], self._type(model, path)))
        post = model.after
        result: Optional[list[Answer]] = found
        first = [value == v for v in ends]
        while True:
            more = yes(*(z3.Not(self.inside(x, part)) for part in found))
            if more is None:
                raise Undecided(f"Z3 cannot tell for which values of {'.'.join(path)} {function} can {_named(aim)}")
            if not more:
                break
            claims = [model.requires, model.ensures(post), _hits(post, aim), *(z3.Not(self.inside(value, part)) for part in found)]
            while first and yes(x == first[0].arg(1), *(z3.Not(self.inside(x, part)) for part in found)) is not True:
                first.pop(0)
            claims += [first.pop(0)] if first else []
            inputs = ex._find([*model.typed(model.inputs), *model.typed(post)], *claims) if len(found) < _MAX_PARTS else None
            if inputs is not None and not isinstance(inputs, list):
                raise Undecided(f"Z3 finds no example in which {function} can {_named(aim)}")
            part = self.line(function, dict(zip(model.inputs, inputs)), path, aim=aim) if inputs is not None else None
            if part is None or part.other:
                result = None
                break
            found.append(part)
        self._parts[function, path, aim] = result
        return result

    @staticmethod
    def inside(x: z3.ExprRef, says: Answer, of: Optional[Iterable[int | str]] = None) -> z3.BoolRef:
        """x is one of the values for which this answer says yes."""
        if of is not None:
            return z3.Or(*[equals(x, v) for v in sorted(says.values)])
        return z3.And(z3.BoolVal(says.allowed and not says.other), *([x >= says.low] if says.low is not None else []),
                      *([x <= says.high] if says.high is not None else []), *[x != g for g in sorted(says.gaps)])

    def _type(self, model: ContractModel, path: Path) -> TypeNode:
        if _is_len_path(path):
            return PrimitiveType("int", None)  # type: ignore[arg-type]
        return next(t for p, t in self.explorer._leaves(model) if p == path)

    def line(self, function: str, inputs: Env, path: Path, values: Optional[list[int] | list[str]] = None, valid: bool = False, aim: Aim = None) -> Optional[Answer]:
        """For which values the answer is yes, or can be yes if there are no `inputs`. Raises Undecided.
        With `valid`: which values are acceptable.

        None if the contract permits both answers somewhere, or if there is no simple way to tell."""
        from zeta.scenes import Answer, get, type_range

        key = repr((function, inputs, path, values, valid, aim))
        if key in self._lines:
            return self._lines[key]
        model = self.explorer.models[function]
        x, yes, no = self._on_line(model, inputs, path, valid, aim)

        def sure(answer: Optional[bool]) -> bool:
            if answer is None:
                raise Undecided(f"Z3 cannot tell for which values of {'.'.join(path)} {function} can {_named(aim)}")
            return answer

        result: Optional[Answer]
        start = get(inputs, path) if inputs else 0
        if values is None and sure(yes()) and not sure(yes(x == start)):
            start = self._first(yes, x, [], [], start)
        if values is not None:
            right = [v for v in values if sure(yes(equals(x, v)))]
            result = None if inputs and any(sure(no(equals(x, v))) for v in right) else Answer(True, values=frozenset(right))
        elif not sure(yes()):
            result = Answer(False)
        else:
            ends, bounds = [], (0, None) if _is_len_path(path) else type_range(self._type(model, path))
            for sign, end in zip((-1, 1), bounds):
                def beyond(distance: int) -> bool:
                    return sure(yes(sign * (x - start) > distance))
                far = abs(end - start) if end is not None else 10**30
                if far == 0 or beyond(far - 1):
                    ends.append(None)
                    continue
                good, step = 0, 1  # beyond(good - 1) is true, and beyond(bad) is not
                while beyond(good + step - 1):
                    good, step = good + step, step * 2
                bad = good + step - 1
                while good < bad:
                    middle = (good + bad) // 2
                    good, bad = (middle + 1, bad) if beyond(middle) else (good, middle)
                ends.append(start + sign * good)
            if not inputs:
                parts = self._together(function, path, [v for v in (e if e is not None else b for e, b in zip(ends, bounds)) if v is not None], aim)
                if parts is None:
                    self._lines[key] = None
                    return None
                refused = [z3.Not(self.inside(x, part)) for part in parts]

                def no(*where: z3.BoolRef) -> Optional[bool]:  # all other values are refused, whatever the rest is
                    answer = self.explorer._attempts([], [*refused, *where], [(0, 1000)])
                    return None if answer == z3.unknown else answer == z3.sat
            low, high = ends
            inside = [*([x >= low] if low is not None else []), *([x <= high] if high is not None else [])]
            gaps: list[int] = []
            while (v := self._first(no, x, inside, gaps, start)) is not None and len(gaps) <= MAX_GAPS:
                gaps.append(v)
            result = None if any(sure(yes(x == g)) for g in gaps) else Answer(True, other=True) if len(gaps) > MAX_GAPS else Answer(
                True, low=low, high=high, gaps=frozenset(gaps))
        self._lines[key] = result
        return result

    @staticmethod
    def _first(no: Any, x: z3.ArithRef, inside: list[z3.BoolRef], gaps: list[int], start: int) -> Optional[int]:
        """The value for which `no` holds that is closest to `start` and not known yet."""
        others = [*inside, *(x != g for g in gaps)]

        def within(distance: Optional[int]) -> bool:
            answer = no(*others, *([x - start <= distance, start - x <= distance] if distance is not None else []))
            if answer is None:
                raise Undecided("Z3 cannot tell whether there are exceptions")
            return answer

        if not within(None):
            return None
        step = 1
        while not within(step):
            step *= 2
        low, high = step // 2, step  # not within(low), but within(high)
        while high - low > 1:
            middle = (low + high) // 2
            low, high = (low, middle) if within(middle) else (middle, high)
        below = no(*others, x == start - high)
        if below is None:
            raise Undecided("Z3 cannot tell whether there are exceptions")
        return start - high if below else start + high

    # ------------------------------------------------------------------
    # What a person said
    # ------------------------------------------------------------------

    def agrees(self, fact: Fact, model: Optional[ContractModel] = None) -> Optional[bool]:
        """Is the fact true of this contract, or of `model`, a near miss of it?"""
        function, says = fact.function, fact.says
        if says.other:  # "more complicated than a range with exceptions"
            if model is not None:
                return None
            try:
                line = self.line(function, fact.inputs, fact.path, valid=fact.kind == "limit", aim=fact.aim)
                return None if line is None else line.other
            except Undecided:
                return None
        x, yes, no = self._on_line(self.explorer.models[function] if model is None else model, fact.inputs, fact.path, fact.kind == "limit", fact.aim)
        claimed = self.inside(x, says, fact.of)
        asked = [z3.Or(*[equals(x, v) for v in fact.of])] if fact.of is not None else []
        wrong = [yes(*asked, z3.Not(claimed))]
        if fact.inputs:
            wrong.append(no(*asked, claimed))
        else:
            ends = says.values if fact.of is not None else {v for v in (says.low, says.high) if v is not None}
            wrong += [None if (can := yes(equals(x, v))) is None else not can for v in sorted(ends)]
            if True not in wrong and fact.of is None:
                if model is not None:
                    return None
                try:
                    mine = self.line(function, {}, fact.path, aim=fact.aim)
                except Undecided:
                    return None
                if mine is None or mine.other:
                    return None
                bounds = [x >= 0] if _is_len_path(fact.path) else self.explorer.reg.type_bounds(x, self._type(self.explorer.models[function], fact.path))
                same = self.explorer._never([], *bounds, z3.Xor(claimed, self.inside(x, mine)))
                wrong.append(None if same is None else not same)
        return False if True in wrong else None if None in wrong else True

    @staticmethod
    def claims(says: Answer, value: int | str, of: Optional[Iterable[int | str]]) -> bool:
        """Does this answer say yes for the value?"""
        if of is not None:
            return value in says.values
        return (says.allowed and not says.other and value not in says.gaps
                and (says.low is None or says.low <= value) and (says.high is None or value <= says.high))

    # ------------------------------------------------------------------
    # What has to be asked
    # ------------------------------------------------------------------

    def paths(self, function: str) -> list[Path]:
        """The numbers, flags, and range-constrained array lengths that the promises look at."""
        ex, model = self.explorer, self.explorer.models[function]
        aims = self.aims(function)
        if not aims:
            return []
        used = ex.influence.mentions(function).ensures
        result: list[Path] = []
        for path, t in ex._leaves(model):
            if path not in used or ex.influence.changes(function, path) is False:
                continue
            if isinstance(t, MapType):
                continue  # neither a number nor one of a few values
            if not isinstance(t, ArrayType):
                result.append(path)
            else:
                len_path = (*path, "#")
                # Include len(a) Span questions when ensures constrains len(a) beyond mere non-emptiness (len > 0 / >= 1)
                self.limits(function, aims[0])
                info = ex.reg.array_sort_info(t)
                len_term = info.len_acc(model.get(model.inputs, Leaf(path[0], path[1:], t)))
                if self._has_nontrivial_len_comparison(function, len_path, len_term):
                    result.append(len_path)
        return result

    def _has_nontrivial_len_comparison(self, function: str, len_path: Path, len_term: z3.ExprRef) -> bool:
        """True if ensures compares len(a) against a bound beyond mere emptiness (len > 0, len >= 1, len <= 0, len < 1)."""
        for c in self._conditions.get(function, ()):
            if not z3.is_app(c) or c.decl().kind() not in _COMPARISONS or not self._depends(function, c, len_path):
                continue
            kind = c.decl().kind()
            left, right = c.children()
            is_empty_guard = (
                (left.eq(len_term) and z3.is_int_value(right) and (
                    (kind in (z3.Z3_OP_GT, z3.Z3_OP_LE) and right.as_long() == 0)
                    or (kind in (z3.Z3_OP_GE, z3.Z3_OP_LT) and right.as_long() == 1)
                ))
                or (right.eq(len_term) and z3.is_int_value(left) and (
                    (kind in (z3.Z3_OP_LT, z3.Z3_OP_GE) and left.as_long() == 0)
                    or (kind in (z3.Z3_OP_LE, z3.Z3_OP_GT) and left.as_long() == 1)
                ))
            )
            if not is_empty_guard:
                return True
        return False

    def _confirmed(self, function: str, known: Iterable[Fact], aim: Aim) -> Iterator[Env]:
        """Situations for which somebody has given this answer."""
        from zeta.scenes import get, put

        for fact in known:
            if fact.function != function or not fact.inputs:
                continue
            if fact.kind == "case" and fact.outcome is not None and _is(fact.outcome.get("result"), aim):
                yield fact.inputs
            elif fact.kind == "span" and fact.aim == aim:
                values = [get(fact.inputs, fact.path), fact.says.low, fact.says.high, *sorted(fact.says.values)]
                yield from (put(fact.inputs, fact.path, v) for v in values if v is not None and self.claims(fact.says, v, fact.of)
                            and not (_is_len_path(fact.path) and v > MAX_LONG_ARRAY))

    def missing(self, function: str, known: list[Fact]) -> Iterator[tuple[Question, Answer]]:
        """Questions about borderline situations that nobody has answered yet. Raises Undecided."""
        known = list(known)
        for aim in self.aims(function):
            for question, answer in self._missing(function, known, aim):
                yield question, answer

    def _missing(self, function: str, known: list[Fact], aim: Aim) -> Iterator[tuple[Question, Answer]]:
        """The same for one of the results. What is asked here is added to `known`."""
        from zeta.scenes import Case, Span, facts_of, get

        ex = self.explorer
        if not (corners := self.corners(function, aim)) and not self._vast.get((function, aim)):
            return
        limits, codes, model = [self.met(function, c, aim) for c in corners], ex.codes(function), ex.models[function]
        for path in self.paths(function):
            flag = is_bool_type(self._type(model, path))
            values = [0, 1] if flag else self.shown(codes[path], self._type(model, path)) if path in codes else None
            if self._alone(function, path) and not any(f.kind == "span" and f.function == function and f.path == path and f.aim == aim and not f.inputs
                       and (f.of is None if values is None else set(values) <= set(f.of or ())) for f in known):
                answer = self.line(function, {}, path, values, aim=aim)
                if answer is not None and not answer.other:
                    x, _, acceptable = self._on_line(model, {}, path, aim=aim)
                    refused = acceptable(z3.Not(self.inside(x, answer, values)))
                    if refused is None:
                        raise Undecided(f"Z3 cannot tell whether {function} always refuses some values of {'.'.join(path)}")
                    if refused:  # otherwise nothing is refused for this reason alone
                        question = Span(function, {}, path, values, aim)
                        known += facts_of(question, answer)
                        yield question, answer
            if flag:
                continue
            about = [self._mentions(function, path, met, aim) for met in limits]
            for i in sorted(range(len(corners)), key=lambda i: (not about[i], -len(limits[i]), i)):
                corner = self._alike(function, corners[i], path, limits[i], aim) if _is_len_path(path) else corners[i]
                answer = self.line(function, corner, path, values, aim=aim)
                if answer is None or answer.other or values is None and answer.low is not None and answer.low == answer.high:
                    continue  # no simple answer, or no room to move
                # Whoever chose the question: it only counts if the situation is as borderline as this one.
                if not any(f.kind == "span" and f.function == function and f.path == path and f.aim == aim and f.inputs and limits[i] <= self.met(function, f.inputs, aim)
                           and self.claims(f.says, get(f.inputs, path), f.of) and (f.of is None if values is None else set(values) <= set(f.of or ()))
                           for f in known):
                    question = Span(function, corner, path, values, aim)
                    known += facts_of(question, answer)
                    yield question, answer
                break
        for inputs, lengths, goal in self._vast.get((function, aim), ()):
            for path, length in lengths.items():
                if path not in self.paths(function) or any(f.kind == "span" and f.function == function and f.path == path and f.aim == aim and f.inputs
                                                           and self.claims(f.says, length, None) and self._meets(function, f, length, goal, aim) for f in known):
                    continue
                answer = self.line(function, inputs, path, None, aim=aim)
                if answer is None or answer.other or not answer.allowed or answer.low is not None and answer.low == answer.high:
                    continue
                question = Span(function, inputs, path, None, aim)
                known += facts_of(question, answer)
                yield question, answer
        said = [self.met(function, inputs, aim) for inputs in self._confirmed(function, known, aim)]
        for inputs, met in zip(corners, limits):
            if not any(met <= other for other in said):
                asked_ = ex.ask(function, inputs)
                if asked_ is None:
                    raise Undecided(f"Z3 cannot tell what {function} does in a borderline situation")
                if isinstance(asked_[0], Case) and asked_[1].outcome is not None:
                    said.append(met)
                    known += facts_of(*asked_)
                    yield asked_

    def _alike(self, function: str, inputs: Env, path: Path, met: frozenset[int], aim: Aim) -> Env:
        """A situation like this one in which all items of the array are equal, if there is one. Then nothing that is shown
        about the items says how many there are."""
        from zeta.scenes import get, put

        items = get(inputs, path[:-1])
        for item in items[:3]:
            other = put(inputs, path[:-1], [item] * len(items))
            if self.explorer._accepts(function, other) and met <= self.met(function, other, aim):
                outcome = self.explorer.right_outcome(self.explorer.models[function], other)
                if outcome is not None and _is(outcome.get("result"), aim):
                    return other
        return inputs

    def shown(self, values: list[Any], t: TypeNode) -> list[Any]:
        """The values to choose from. Where the possible ones end gives nothing away."""
        from zeta.scenes import type_range, variants

        if named := variants(t, self.explorer.enums):
            return named
        bottom = type_range(t)[0]
        return [v for v in range(min(values[0], 0) - 1, values[-1] + 4) if bottom is None or bottom <= v]

    def _mentions(self, function: str, path: Path, met: frozenset[int], aim: Aim) -> bool:
        """Does one of these limits depend on the input?"""
        limits = self.limits(function, aim)
        return any(self._depends(function, limits[i], path) for i in met)

    def _alone(self, function: str, path: Path) -> bool:
        """Is there a condition about this input and nothing else? Only then people think of values that are always refused."""
        if function not in self._conditions:
            self.limits(function)
        others = [p for p, _ in self.explorer._leaves(self.explorer.models[function]) if p != path]
        return any(self._depends(function, c, path) and not any(self._depends(function, c, p) for p in others) for c in self._conditions[function])

    def _depends(self, function: str, e: z3.BoolRef, path: Path) -> bool:
        model = self.explorer.models[function]
        if _is_len_path(path):
            base = path[:-1]
            arr_t = self._type(model, base)
            assert isinstance(arr_t, ArrayType)
            info = self.explorer.reg.array_sort_info(arr_t)
            orig = model.get(model.inputs, Leaf(base[0], base[1:], arr_t))
            altered = info.ctor(info.data_acc(orig), self.explorer.reg.fresh_const("elsewhere_len", PrimitiveType("int", None)))  # type: ignore[arg-type]
            other = model.replace(model.inputs, Leaf(base[0], base[1:], arr_t), altered)
            return not z3.simplify(e).eq(z3.simplify(z3.substitute(e, *zip(model.inputs.values(), other.values()))))
        t = self._type(model, path)
        other = model.replace(model.inputs, Leaf(path[0], path[1:], t), self.explorer.reg.fresh_const("elsewhere", t))
        return not z3.simplify(e).eq(z3.simplify(z3.substitute(e, *zip(model.inputs.values(), other.values()))))
