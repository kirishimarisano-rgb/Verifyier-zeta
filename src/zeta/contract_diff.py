"""`zeta diff`: where do two contracts for the same functions disagree?

A person who reads two contracts has to compare formulas. Here the contracts argue with each other instead: for every
clause of one, Z3 looks for a situation that this clause forbids and the other contract allows. What comes out is a
short list of concrete situations. If there is none, the contracts are proved to mean the same.

Two uses:
  - a new version of a contract: exactly these situations changed,
  - two contracts written independently from the same wish, for example by two AIs: wherever at least one author went
    wrong and the other did not make the same mistake, there is a situation to show to the person who had the wish.

In each situation the two contracts permit different sets of outcomes, so whatever the person answers, at least one
contract is wrong there. The answers are ordinary review answers and count for whichever contract survives.

What this cannot see is a mistake that both contracts share. That is what `zeta review ask` is for.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Optional

import z3

from zeta.ast_nodes import Expr, FnDecl, Program, StructDecl, type_to_str
from zeta.contract_checks import ContractModel, Typed
from zeta.interp import Env
from zeta.mutate import contract_items
from zeta.pretty import format_expr
from zeta.review import Record, opinion_of, standing, unhinted
from zeta.scenes import Case, Choice, Explorer, Question, same, shaped

SIDES = ("A", "B")


@dataclass
class Situation:
    function: str
    inputs: Env
    # (side whose clause objects, line, clause, outcome the other side permits or None if the input itself is refused)
    objections: list[tuple[str, int, str, Optional[Env]]] = field(default_factory=list)


@dataclass
class Comparison:
    situations: list[Situation] = field(default_factory=list)
    interface: list[str] = field(default_factory=list)  # differences that make a comparison impossible
    undecided: list[str] = field(default_factory=list)

    explorers: dict[str, Explorer] = field(default_factory=dict)

    @property
    def same(self) -> bool:
        return not self.situations and not self.interface and not self.undecided

    def questions(self) -> list[Question]:
        """One question per situation. No two contracts that differ there can both agree with an answer."""
        found: list[Question] = []
        for s in self.situations:
            asked = [explorer.ask(s.function, s.inputs) for explorer in self.explorers.values()]
            if not any(a is not None and isinstance(a[0], Choice) for a in asked):
                found.append(Case(s.function, s.inputs))
                continue
            # A contract permits several outcomes that cannot be written down as one. Then people tick what is right.
            options: list[Env] = []
            for option in [*(shaped(o) for _, _, _, o in s.objections if o is not None),
                           *(o for a in asked if a is not None and isinstance(a[0], Choice) for o in a[0].options),
                           *(a[1].outcome for a in asked if a is not None and a[1].outcome is not None)]:
                if not any(same(option, other) for other in options):
                    options.append(option)
            found.append(unhinted(Choice(s.function, s.inputs, options)))
        return found

    def verdicts(self, record: Record) -> dict[str, dict[str, Any]]:
        """How many answers in these situations speak for and against each contract."""
        inputs = [(s.function, s.inputs) for s in self.situations]
        result = {}
        for side, explorer in self.explorers.items():
            opinions = [opinion_of(explorer, standing(sessions)) for sessions in record.people().values()]
            here = {kind: [g for o in opinions for g in getattr(o, kind)
                           if isinstance(g.question, (Case, Choice)) and any(f == g.question.function and same(i, g.question.inputs) for f, i in inputs)]
                    for kind in ("usable", "against", "unclear", "unsure")}
            result[side] = {"agree": len(here["usable"]), "disagree": len(here["against"]), "open": len(here["unclear"]) + len(here["unsure"])}
        return result


def _shape(program: Program) -> dict[str, str]:
    """What has to be equal before two contracts can be compared: every struct and every fn signature."""
    found = {}
    for it in program.items:
        if isinstance(it, StructDecl):
            found[f"struct {it.name}"] = ", ".join(f"{f.name}: {type_to_str(f.type_ann)}" for f in it.fields)
        elif isinstance(it, FnDecl):
            params = ", ".join(f"{'mut ' if p.mutable else ''}{p.name}: {type_to_str(p.type_ann)}" for p in it.params)
            found[f"fn {it.name}"] = f"({params}) -> {type_to_str(it.return_type)}"
    return found


def compare_contracts(a: Program, b: Program, examples: Optional[dict[str, Env]] = None, query_ms: int = 3000) -> Comparison:
    result = Comparison()
    one, two = _shape(a), _shape(b)
    for name in sorted(one.keys() | two.keys()):
        if one.get(name) != two.get(name):
            result.interface.append(f"{name}: A has {one.get(name, 'nothing')}, B has {two.get(name, 'nothing')}")
    if result.interface:
        return result
    result.explorers = {side: Explorer(contract_items(p), query_ms, examples) for side, p in zip(SIDES, (a, b))}
    for side, explorer in result.explorers.items():
        if (undefined := explorer._undefined(explorer.models)) is not False:
            result.undecided.append(f"{side}: a clause {'reads' if undefined else 'may read'} outside an array or {'divides' if undefined else 'divide'} by zero for some input; see zeta audit")
    if result.undecided:
        return result
    explorer, other = result.explorers[SIDES[0]], contract_items(b)
    for model in explorer.models.values():
        _compare(explorer, model, explorer._twin(model, other), result)
    return result


def _compare(explorer: Explorer, a: ContractModel, b: ContractModel, result: Comparison) -> None:
    name = a.fn.name
    situations: list[Situation] = []
    inputs, post = a.typed(a.inputs), a.outcome("post")
    both = inputs + a.typed(post)

    def look(side: str, clause: Expr, variables: Typed, claims: list[z3.BoolRef]) -> None:
        with_outcome = len(variables) > len(inputs)
        found: Any = None
        for s in situations:  # a situation that is on the list anyway is better than a new one
            fixed = explorer.constants(a, s.inputs)
            found = explorer._find(variables, *claims, *[term == fixed[k] for k, term in a.inputs.items()])
            if isinstance(found, list):
                break
        else:
            never = explorer._never(variables, *claims)
            if never:
                return
            example = explorer.examples[name]
            guide = [*example.values(), *[explorer._guess(t, example, a) for t in a.output_types.values()]] if example is not None else None
            found = explorer.near(variables, claims, guide[:len(variables)]) if guide is not None else explorer._find(variables, *claims)
            if not isinstance(found, list):
                result.undecided.append(f"{name}, clause of {side} on line {clause.span.line}: {format_expr(clause)}")
                return
            situations.append(Situation(name, dict(zip(a.inputs, found))))
            s = situations[-1]
        outcome = dict(zip(a.output_types, found[len(inputs):])) if with_outcome else None
        s.objections.append((side, clause.span.line, format_expr(clause), outcome))

    for side, strict, loose in ((SIDES[0], a, b), (SIDES[1], b, a)):
        known: list[z3.BoolRef] = [loose.requires]
        for clause in strict.fn.requires:
            holds = strict.clause(clause, a.inputs, a.inputs)
            look(side, clause, inputs, [*known, z3.Not(holds)])
            known.append(holds)
        if not a.output_types:
            continue
        known = [a.requires, b.requires, loose.ensures(post)]
        for clause in strict.fn.ensures:
            holds = strict.clause(clause, {**a.inputs, **post}, a.inputs)
            look(side, clause, both, [*known, z3.Not(holds)])
            known.append(holds)
    result.situations += situations
