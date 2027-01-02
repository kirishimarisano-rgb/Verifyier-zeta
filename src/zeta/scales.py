"""Rows of a decision table: does the rule hold for small, medium and large numbers alike?

"The fee is 3%, but never more than 500." If the contract lacks the second half, no near miss of it mentions 500, and all
other questions use amounts for which it makes no difference. But whoever knows the rule writes 500 instead of 30,000 as
soon as a large amount is asked about. The same goes for a minimum, for steps ("2% above 10,000") and for discounts.

So for functions that calculate numbers, every number they use is seen small, medium and large, and every flag and code with
each of its values. Rules often combine two inputs ("members pay nothing above 1000"), so every pair of such levels has to
occur in some row, which is known as pairwise testing. Few rows are enough for that. If the function also changes
structures, a row means a lot to fill in, and then every number is only seen small and large.

A row is an ordinary question about one situation (`Case`), so its answer is a fact like all others. Whether a level was seen
is decided by the values in the answers, never by what the record says about them.
"""

from __future__ import annotations

import itertools
from typing import TYPE_CHECKING, Any, Iterable, Iterator, Optional

import z3

from zeta.ast_nodes import ArrayType, MapType, is_bool_type, is_int_type
from zeta.contract_checks import ContractModel, Leaf, equals
from zeta.instances import limit_work
from zeta.interp import Undecided

if TYPE_CHECKING:
    from zeta.scenes import Answer, Env, Explorer, Fact, Path, Question

LARGE = 10**6  # what "a large number" is if nothing limits it
_VAST = 10**15  # nobody has such a limit in mind
MAX_COLUMNS = 3  # results that are easy to fill in, row by row
MAX_FACTORS = 5  # with more inputs than this, all pairs would be too many rows

Level = tuple[Any, Any, Any]  # smallest and largest value, and the one to ask about


class Scales:
    """The levels of every input and the rows that are still missing, for one contract."""

    def __init__(self, explorer: Explorer) -> None:
        self.explorer = explorer
        self._factors: dict[str, dict[Path, list[Level]]] = {}

    # ------------------------------------------------------------------
    # Small, medium, large
    # ------------------------------------------------------------------

    def simple(self, function: str) -> bool:
        """Is a row easy to fill in? Then all pairs of levels are asked about."""
        model = self.explorer.models[function]
        return model.returns_value and len(model.output_types) == 1 and len(self.explorer._output_leaves(model)) <= MAX_COLUMNS

    def factors(self, function: str) -> dict[Path, list[Level]]:
        """The levels of each input that makes a difference; empty if this function does not calculate anything. Raises Undecided."""
        if function not in self._factors:
            self._factors[function] = self._levels(function)
        return self._factors[function]

    def _levels(self, function: str) -> dict[Path, list[Level]]:
        ex, model = self.explorer, self.explorer.models[function]
        leaves = ex._leaves(model)
        example = ex.examples[function]
        # The size of an array limits the numbers that go with it, and nobody fills in a million elements. The same for maps.
        amounts = [path for path, t in ex._output_leaves(model) if is_int_type(t)]
        if example is None or not amounts or any(isinstance(t, (ArrayType, MapType)) for _, t in [*leaves, *ex._output_leaves(model)]):
            return {}
        if amounts == [("result",)] and ex.edges.results(function):  # a code and no amount, see edges.py
            return {}
        used, codes = ex.influence.mentions(function).ensures, ex.codes(function)
        paths = [(path, t) for path, t in leaves if path in used and ex.influence.changes(function, path) is not False]
        numbers = [path for path, t in paths if is_int_type(t) and path not in codes]
        found: dict[Path, list[Level]] = {}
        for path in numbers:
            found[path] = self._sizes(function, path, 3 if len(paths) == 1 else 1)
        if not numbers or not self.simple(function):
            return {path: [levels[0], levels[-1]] if len(levels) > 1 else levels for path, levels in found.items()}
        for path, t in paths:
            if path not in found:
                found[path] = [(v, v, v) for v in ((0, 1) if is_bool_type(t) else codes[path])]
        return found

    def _end(self, model: ContractModel, path: Path, sign: int) -> Optional[int]:
        """The largest acceptable value (or the smallest, if `sign` is -1), or None if it is vast."""
        ex = self.explorer
        value = model.get(model.inputs, Leaf(path[0], path[1:], dict(ex._leaves(model))[path]))

        quick = z3.Solver()  # keeps what all these questions have in common
        limit_work(quick, 100)
        quick.add(*ex.bounds(model.typed(model.inputs)), model.requires)

        def beyond(distance: int) -> bool:
            if (answer := quick.check(sign * value > distance)) != z3.unknown:
                return answer == z3.sat
            never = ex._never(model.typed(model.inputs), model.requires, sign * value > distance)
            if never is None:
                raise Undecided(f"Z3 cannot tell how large {'.'.join(path)} can be in {model.fn.name}")
            return not never

        if beyond(_VAST):
            return None
        low, high = -_VAST, _VAST  # beyond(low - 1) is true unless all values are vast, beyond(high) is not
        while low < high:
            middle = (low + high) // 2
            low, high = (middle + 1, high) if beyond(middle) else (low, middle)
        return sign * low

    def _sizes(self, function: str, path: Path, between: int) -> list[Level]:
        """Small, up to `between` levels in the middle, and large; also a large negative number if that is acceptable."""
        ex, model = self.explorer, self.explorer.models[function]
        top, bottom = self._end(model, path, 1), self._end(model, path, -1)
        top = LARGE if top is None else top
        start = 0 if bottom is None or bottom < 0 <= top else bottom
        room = top - start
        if room <= 1:
            return [(v, v, v) for v in range(start, top + 1)]
        first = self._first(function, path, start, top)
        levels = [(first, first + (first - start) // 4, first)]
        small, steps = first - start, 0
        while steps < between and small * 10 ** (steps + 1) <= room:
            steps += 1
        for i in range(1, steps + 1):  # evenly spaced as far as the number of digits is concerned
            size = _root(small ** (steps + 1 - i) * room ** i, steps + 1)
            levels.append((start + size // 2, start + size * 2, _round(start + size)))
        levels.append((top - room // 2, top, top))
        if bottom is None or bottom < -1:
            lowest = -LARGE if bottom is None else bottom
            levels.append((lowest, lowest // 2, lowest))
        return levels

    def _first(self, function: str, path: Path, start: int, top: int) -> int:
        """A small number for which something else comes out than for `start`: 3% of 10 is still nothing. If there is room, it
        is not too small to see a percentage at all."""
        from zeta.scenes import put

        ex, model, example = self.explorer, self.explorer.models[function], self.explorer.examples[function]
        assert example is not None
        outcomes = []
        digits = range(1 if top - start >= 1000 else 0, 5)
        for distance in (0, *(d * 10**e for e in digits for d in (1, 2, 4))):
            inputs = put(example, path, start + distance)
            if start + distance > top or not ex._accepts(function, inputs):
                continue
            outcomes.append(ex.right_outcome(model, inputs))
            if distance and None not in outcomes and outcomes[-1] != outcomes[0]:
                return start + distance
        return start + 10 ** digits[0]

    # ------------------------------------------------------------------
    # Rows
    # ------------------------------------------------------------------

    def goals(self, function: str) -> list[dict[Path, int]]:
        """What has to occur in some row: one or two inputs, each with the number of its level."""
        factors = self.factors(function)
        size = 2 if self.simple(function) and 2 <= len(factors) <= MAX_FACTORS else 1
        return [dict(zip(paths, levels)) for paths in itertools.combinations(factors, size)
                for levels in itertools.product(*(range(len(factors[p])) for p in paths))]

    def _seen(self, function: str, inputs: Env, goal: dict[Path, int]) -> bool:
        from zeta.scenes import get

        factors = self.factors(function)
        def at(value: Any, level: Level) -> bool:
            return value == level[0] if isinstance(value, str) else level[0] <= int(value) <= level[1]

        return all(at(get(inputs, p), factors[p][i]) for p, i in goal.items())

    def _counts(self, fact: Fact) -> bool:
        """Did a person say what comes out here? If the contract leaves a choice, judging some outcomes is all that can be asked."""
        from zeta.scenes import Choice

        if fact.kind == "case":
            return True
        if fact.kind == "outcome":
            asked = self.explorer.ask(fact.function, fact.inputs)
            return asked is not None and isinstance(asked[0], Choice)
        return False

    def missing(self, function: str, known: Iterable[Fact]) -> Iterator[tuple[Question, Answer]]:
        """Rows that nobody has filled in yet. Raises Undecided."""
        ex, model = self.explorer, self.explorer.models[function]
        if not self.factors(function):
            return
        answered = [f.inputs for f in known if f.function == function and f.kind in ("case", "outcome") and self._counts(f)]
        left = [g for g in self.goals(function) if not any(self._seen(function, inputs, g) for inputs in answered)]
        while left:
            row = self._row(function, left)
            if row is None:  # no acceptable input is like that
                left.pop(0)
                continue
            asked = ex.ask(function, row)
            if asked is None:
                raise Undecided(f"Z3 cannot tell what {function} does with numbers of another size")
            left = [g for g in left if not self._seen(function, row, g)]
            yield asked

    def _row(self, function: str, left: list[dict[Path, int]]) -> Optional[Env]:
        """An input for the first of these goals, and for as many others as possible."""
        from zeta.scenes import put

        ex, model, factors = self.explorer, self.explorer.models[function], self.factors(function)
        types, variables, chosen = dict(ex._leaves(model)), model.typed(model.inputs), dict(left[0])

        def claims(levels: dict[Path, int]) -> list[z3.BoolRef]:
            found = [model.requires]
            for path, i in levels.items():
                value = model.get(model.inputs, Leaf(path[0], path[1:], types[path]))
                low, high, _ = factors[path][i]
                found += [value == bool(low)] if is_bool_type(types[path]) else [equals(value, low)] if isinstance(low, str) else [value >= low, value <= high]
            return found

        def possible(levels: dict[Path, int]) -> bool:
            never = ex._never(variables, *claims(levels))
            if never is None:
                raise Undecided(f"Z3 cannot tell whether {function} accepts numbers of this size")
            return not never

        if not possible(chosen):
            return None
        while others := [p for p in factors if p not in chosen]:
            options = [(sum(all(({**chosen, p: i}).get(q) == j for q, j in g.items()) for g in left), -i, p, i) for p in others for i in range(len(factors[p]))]
            for _, _, p, i in sorted(options, key=lambda o: (-o[0], -o[1])):
                if possible({**chosen, p: i}):
                    chosen[p] = i
                    break
            else:
                break
        guide = ex.examples[function]
        assert guide is not None
        for path, i in chosen.items():
            wish = factors[path][i][2]
            guide = put(guide, path, bool(wish) if is_bool_type(types[path]) else wish)
        found = ex.near(variables, claims(chosen), list(guide.values()))
        if not isinstance(found, list):
            raise Undecided(f"Z3 finds no input of this size for {function}")
        return dict(zip(model.inputs, found))


def _root(value: int, degree: int) -> int:
    """The largest integer whose power is not larger. Without floats, so that every computer finds the same rows."""
    low, high = 0, 1 << (value.bit_length() // degree + 1)
    while low < high:
        middle = (low + high + 1) // 2
        low, high = (middle, high) if middle ** degree <= value else (low, middle - 1)
    return low


def _round(value: int) -> int:
    """To one digit, which makes it easy to calculate with."""
    unit = 10 ** (len(str(value)) - 1)
    return (value + unit // 2) // unit * unit
