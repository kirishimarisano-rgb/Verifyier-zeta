"""Rules that nobody wrote down, and that no clause of the contract hints at. Does the review notice?

The person knows the rule and answers truthfully; the contract lacks it. The first column leaves out the two kinds of
questions that look for such rules: "which of these can change what comes out?" (src/zeta/influence.py) and "this only just
passes; for which values of this one is the answer still yes?" (src/zeta/edges.py). With --strict the contract has the rule,
but not the exceptions to it: it refuses country 3, and the person knows that small amounts are fine there. With --numbers
the contract calculates a fee, and the person knows a cap, a minimum, a step or a discount that it lacks. There the first
column leaves out the table with small, medium and large numbers (src/zeta/scales.py). With --valid the person knows that
some data must never be sent in, such as more than 700 for country 3, and the contract accepts it. There the first column
leaves out "which of these have to be compared?" and the exceptions within a range. With --codes the function does not answer
yes or no, but 0, 1 or 2: no, a clerk decides, yes. There the first column leaves out "for which values of this one is it
still 2?". With --parts the function sets several things, and one of them lacks a rule about something that matters for
another one, or is said to stay as it is. There the first column leaves out "what can change afterwards?" and "which of these
can change this part?". --own does the same with a condition about the old value of the thing itself.

    python benchmarks/forgotten_rules.py                       rules written by hand
    python benchmarks/forgotten_rules.py --random 60 --seed 1  random contracts that lack a random rule
    python benchmarks/forgotten_rules.py --random 60 --strict  random contracts that lack a random exception
    python benchmarks/forgotten_rules.py --numbers [--random 60]
    python benchmarks/forgotten_rules.py --valid --random 60
    python benchmarks/forgotten_rules.py --codes --random 60
    python benchmarks/forgotten_rules.py --parts --random 60
    python benchmarks/forgotten_rules.py --own --random 60
"""

from __future__ import annotations

import argparse
import random
import re
import sys
from concurrent.futures import ProcessPoolExecutor
from contextlib import ExitStack
from pathlib import Path
from typing import Any, Optional
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from zeta.ast_nodes import Program  # noqa: E402
from zeta.edges import Edges  # noqa: E402
from zeta.mutate import contract_items  # noqa: E402
from zeta.parser import parse_source  # noqa: E402
from zeta.review import Record, check, deck, make_session  # noqa: E402
from zeta.scales import Scales  # noqa: E402
from zeta.scenes import Answer, Changes, Compared, Explorer, Limit, Matters  # noqa: E402

SALE = """
struct Buyer { id: i64, country: u32, age: u32, blocked: bool, score: i64, }
fn sell(b: Buyer, amount: i64) -> bool
    requires { amount >= 0; }
    ensures { result == (RULES); };
"""
SETS = {
    # The contract says nothing about the buyer at all.
    "input never used": ("amount <= 500", (
        "b.country != 7", "b.country == 1", "b.age >= 18", "b.age < 65", "!b.blocked", "b.blocked", "b.score > 80", "b.score >= 0", "b.score != 13",
        "b.id != 4", "b.id > 1000", "b.country != 7 || b.age >= 21", "amount <= 100 || b.age >= 18", "amount <= 100 || b.score > 50", "b.score % 2 == 0",
        "b.id % 10 != 3")),
    # The contract uses everything, but one more rule is missing.
    "one more rule": ("amount <= 500 && b.age >= 18 && b.country != 7 && !b.blocked && b.score > 20 && b.id > 0", (
        "b.age < 65", "b.score < 900", "amount >= 10", "b.id < 1000000", "b.country != 8", "b.score != 100", "b.age != 40", "amount % 10 == 0",
        "b.country < 200", "amount <= 100 || b.score > 50", "amount <= 300 || b.age >= 21", "b.age < 65 || amount <= 200", "b.score > 30 || b.age >= 25",
        "b.country != 3 || b.age >= 21", "b.country != 3 || amount <= 50", "b.score * 10 >= amount", "amount + b.age <= 510", "b.country != 9 || b.score > 100")),
}


FEE = """
fn fee(amount: i64, days: i64, member: bool, country: u32) -> i64
    requires { amount >= 0; amount <= 1000000; days >= 0; days <= 3650; country <= 200; }
    ensures { RULES; };
"""
PERCENT = "amount * 3 / 100"
MEMBERS = "member && result == amount * 2 / 100 || !member && result == amount * 3 / 100"
LATE = "days <= 30 && result == 0 || days > 30 && result == (days - 30) * 2"
BULK = "result == days * country"  # pieces and price

# The contract, and for each rule that is missing: its name, when it applies, and what comes out then.
NUMBERS = {
    f"result == {PERCENT}": (
        ("never more than 500", f"{PERCENT} > 500", "500"), ("never more than 20000", f"{PERCENT} > 20000", "20000"), ("at least 5", f"{PERCENT} < 5", "5"),
        ("2% above 10000", "amount > 10000", "amount * 2 / 100"), ("free below 50", "amount < 50", "0"), ("members pay nothing", "member", "0"),
        ("exactly 777 is free", "amount == 777", "0")),
    MEMBERS: (
        ("members pay nothing above 1000", "member && amount > 1000", "0"), ("others pay at least 5", f"!member && {PERCENT} < 5", "5"),
        ("members never pay more than 900", "member && amount * 2 / 100 > 900", "900"), ("country 3 is free", "country == 3", "0")),
    LATE: (
        ("never more than 100", "days > 80", "100"), ("1000 after a year", "days > 365", "1000"), ("members pay nothing", "member", "0"),
        ("5 from the fourth day", "days > 3 && days <= 30", "5")),
    BULK: (
        ("10% off from 10 pieces", "days >= 10", "days * country * 9 / 10"), ("5% off above 50000", "days * country > 50000", "days * country * 95 / 100"),
        ("at least 100", "days * country < 100", "100"), ("never more than 500000", "days * country > 500000", "500000"),
        ("12 for the price of 11", "days == 12", "11 * country")),
}


def instead(written: str, when: str, value: str) -> str:
    return f"({when}) && result == {value} || !({when}) && ({written})"


CHECK = """
struct Buyer { id: i64, country: u32, age: u32, blocked: bool, score: i64, }
fn check(b: Buyer, amount: i64) -> u32
    requires { amount >= 0; }
    ensures { result <= 2; RULES; };
"""


CASE = """
struct Buyer { id: i64, country: u32, age: u32, blocked: bool, score: i64, }
struct Case { open: bool, urgent: bool, free: bool, points: i64, buyer: i64, }
fn decide(mut c: Case, b: Buyer, amount: i64)
    requires { amount >= 0; }
    ensures { RULES };
"""


def parsed(rules: str) -> Program:
    if "c.urgent" in rules:
        case = CASE.replace("requires {", "requires { c.points >= 0; c.points <= 9999;") if re.search(r"old\(c\.points\) [<>]", rules) else CASE
        return parse_source(case.replace("RULES", rules))
    if "result.urgent" in rules:
        return parse_source(CASE.replace("mut c: Case, ", "").replace("amount: i64)", "amount: i64) -> Case").replace("RULES", rules))
    return parse_source((CHECK if "(result == 2)" in rules else FEE if "result" in rules else SALE).replace("RULES", rules))


_unasked = Explorer.unasked


def without(kind: type) -> Any:
    return patch.object(Explorer, "unasked", lambda self, name, questions, k: [] if k is kind else _unasked(self, name, questions, k))


def noticed(written: str, meant: str, condition: str = "") -> Optional[tuple[bool, bool, int, int]]:
    """(without the questions this is about, with them, and how many questions that makes); None if both mean the same."""
    codes, parts = "(result == 2)" in written, ".urgent" in written
    contract, wanted, numbers = parsed(written), parsed(meant), "result" in written and not codes and not parts
    if condition:
        wanted = parse_source((FEE if numbers else SALE).replace("RULES", meant).replace("requires {", f"requires {{ {condition};"))
    complete = contract_items(wanted)
    person, explorer = Explorer(complete), Explorer(contract_items(contract))
    (model,) = explorer.models.values()
    if explorer._same_meaning(model, explorer._twin(model, complete)):
        return None
    found, asked = [], []
    nothing = lambda *a: iter(())  # noqa: E731
    left_out = [without(Changes), patch.object(Explorer, "decisions", lambda *a: [])] if parts else [without(Compared)] if condition else [patch.object(Scales, "missing", nothing)] if numbers else [patch.object(Edges, "missing", nothing), without(Matters)]
    for general in (False, True):
        with ExitStack() as stack:
            for each in left_out if not general else ():
                stack.enter_context(each)
            questions = deck(contract).questions
            said = [(q, person.reply(q)) for q in questions]
            if condition and not general:  # somebody who is only asked for the ends of a range names the ends of the range
                said = [(q, Answer(True, low=itself.low, high=itself.high) if isinstance(q, Limit) and a is not None and a.allowed and (a.gaps or a.other)
                         and (itself := explorer.reply(q)) is not None else a) for q, a in said]
            findings = check(contract, Record((make_session("Somebody", "0" * 64, said),))).findings
        found.append(any(f.rule == "REVIEW_DISAGREES" for f in findings))
        asked.append(len(questions))
    return found[0], found[1], asked[0], asked[1]


def random_case(seed: int, strict: bool = False) -> tuple[str, str, str, str]:
    """(kind of rule, what differs, contract, what the person wants): some limits that belong together, and one more rule with
    one, two or three conditions."""
    rng = random.Random(seed)

    def condition(name: str) -> str:
        if name == "b.blocked":
            return rng.choice(("b.blocked", "!b.blocked"))
        if name == "b.country":
            return f"b.country {rng.choice(('!=', '!=', '=='))} {rng.randint(1, 9)}"
        most = {"amount": 1000, "b.age": 90, "b.score": 1000, "b.id": 10**6}[name]
        return f"{name} {rng.choice(('<=', '<', '>=', '>'))} {rng.randint(1, most)}"

    names = ["amount", "b.age", "b.score", "b.id", "b.country", "b.blocked"]
    written = " && ".join(condition(n) for n in rng.sample(names, rng.randint(2, 5)))
    many = rng.randint(2 if strict else 1, 3)
    first, *others = (condition(n) for n in rng.sample(names, many))
    rule = " || ".join((first, *others))
    return f"{many} condition(s)", rule, f"{written} && {first}" if strict else written, f"{written} && ({rule})"


def random_fee(seed: int) -> tuple[str, str, str, str]:
    """A formula with some rates, and one more rule: a cap, a minimum, or another formula for some of the amounts."""
    rng = random.Random(seed)

    def formula() -> str:
        rate = rng.choice((1, 2, 3, 5, 8, 10, 15, 25))
        return rng.choice((f"amount * {rate} / 100", f"{rng.choice((5, 20, 100))} + amount * {rate} / 100", f"amount - amount * {rate} / 100", f"amount * {rate} / 100 + days * {rng.randint(1, 4)}"))

    base, other = formula(), formula()
    written = f"result == {base}" if rng.random() < 0.5 else f"member && result == {base} || !member && result == {other}"
    who = "" if "member" not in written or rng.random() < 0.5 else rng.choice(("member && ", "!member && "))
    size = lambda: rng.choice((1, 2, 5)) * 10 ** rng.randint(1, 5)  # noqa: E731
    value = other if who == "!member && " else base
    limit = size() // 10
    kind = rng.choice(("a cap", "a minimum", "a step", "a discount"))
    when, then = {"a cap": (f"{value} > {limit}", str(limit)), "a minimum": (f"{value} < {limit}", str(limit)),
                  "a step": (f"amount {rng.choice(('>', '<'))} {size()}", formula()),
                  "a discount": (f"days {rng.choice(('>', '<'))} {rng.choice((7, 30, 90, 365, 1000))}", f"({value}) * 9 / 10")}[kind]
    return kind, f"{who}{when}: {then}", written, instead(written, who + when, then)


def random_check(seed: int) -> tuple[str, str, str, str]:
    """0 for some, 2 for others, 1 for the rest, and a rule that is missing in one of the two conditions."""
    rng = random.Random(seed)

    def condition(name: str) -> str:
        if name == "b.blocked":
            return rng.choice(("b.blocked", "!b.blocked"))
        if name == "b.country":
            return f"b.country {rng.choice(('!=', '=='))} {rng.randint(1, 9)}"
        most = {"amount": 1000, "b.age": 90, "b.score": 1000, "b.id": 10**6}[name]
        return f"{name} {rng.choice(('<=', '<', '>=', '>'))} {rng.randint(1, most)}"

    names = ["amount", "b.age", "b.score", "b.id", "b.country", "b.blocked"]
    never = " || ".join(condition(n) for n in rng.sample(names, rng.randint(1, 3)))
    always = " && ".join(condition(n) for n in rng.sample(names, rng.randint(1, 3)))
    many = rng.randint(1, 2)
    where, extra = rng.choice(("0", "2")), [condition(n) for n in rng.sample(names, many)]

    def rules(refused: str, accepted: str) -> str:
        return f"(result == 0) == ({refused}); (result == 2) == (!({refused}) && ({accepted}))"

    rule = f"({' && '.join(extra)})" if where == "0" else f"({' || '.join(extra)})"
    meant = rules(f"{never} || {rule}", always) if where == "0" else rules(never, f"{always} && {rule}")
    return f"{'also 0 if' if where == '0' else '2 only if'}, {many} condition(s)", rule, rules(never, always), meant


def random_part(seed: int) -> tuple[str, str, str, str]:
    """Two or three things are set, each by a rule of its own. The first one lacks a condition about something that another one
    looks at."""
    rng = random.Random(seed)

    def condition(name: str) -> str:
        if name == "b.blocked":
            return rng.choice(("b.blocked", "!b.blocked"))
        if name == "b.country":
            return f"b.country {rng.choice(('!=', '=='))} {rng.randint(1, 9)}"
        most = {"amount": 1000, "b.age": 90, "b.score": 1000, "b.id": 10**6}[name]
        return f"{name} {rng.choice(('<=', '<', '>=', '>'))} {rng.randint(1, most)}"

    names = ["amount", "b.age", "b.score", "b.id", "b.country", "b.blocked"]
    kind = rng.choice(("a flag", "a number", "a part of the result", "something that never changes"))
    others = ["urgent", "free"][:rng.randint(1, 2)]
    used = {o: rng.sample(names, rng.randint(1, 3)) for o in ("open", *others)}
    rules = {o: rng.choice((" && ", " || ")).join(condition(n) for n in used[o]) for o in used}
    if kind == "something that never changes":
        used["open"], rules["open"] = [], "old(c.open)"
    if copied := rng.random() < 0.3:  # written down, and used for nothing
        rules |= {o: condition("amount") for o in rules if "b.id" in rules[o]}
    if not (elsewhere := ["b.id"] if copied else sorted({n for o in others for n in used[o]} - set(used["open"]))):
        return random_part(seed + 10**9)
    extra, joined = condition(rng.choice(elsewhere)), rng.choice(("&&", "||"))
    root = "result" if kind == "a part of the result" else "c"

    def text(first: str) -> str:
        head = f"c.points == (if {first} {{ 10 }} else {{ 0 }}); c.open == old(c.open);" if kind == "a number" else f"{root}.open == ({first});"
        kept = "".join(f" c.{n} == old(c.{n});" for n in ("free", "points", *(["buyer"] if not copied else [])) if root == "c" and n not in others and not (n == "points" and kind == "a number"))
        kept += f" {root}.buyer == b.id;" if copied else ""
        return " ".join([head, *(f"{root}.{o} == ({rules[o]});" for o in others)]) + kept

    return f"{kind}, another one is a copy" if copied else kind, f"{joined} {extra}", text(rules["open"]), text(f"({rules['open']}) {joined} {extra}")


def random_own(seed: int) -> tuple[str, str, str, str]:
    """The forgotten condition looks at the old value of the very thing it is about: "who has many points gets no more". Something
    else looks at that value too, so it matters in any case."""
    rng = random.Random(seed)

    def condition(name: str) -> str:
        if name == "old(c.points)":
            return f"{name} {rng.choice(('<=', '<', '>=', '>'))} {rng.randint(1, 9999)}"
        if name in ("b.blocked", "old(c.open)"):
            return rng.choice((name, f"!{name}"))
        if name == "b.country":
            return f"b.country {rng.choice(('!=', '=='))} {rng.randint(1, 9)}"
        most = {"amount": 1000, "b.age": 90, "b.score": 1000, "b.id": 10**6}[name]
        return f"{name} {rng.choice(('<=', '<', '>=', '>'))} {rng.randint(1, most)}"

    names = ["amount", "b.age", "b.score", "b.id", "b.country", "b.blocked"]
    number = rng.random() < 0.5
    own = "old(c.points)" if number else "old(c.open)"
    first = rng.choice((" && ", " || ")).join(condition(n) for n in rng.sample(names, rng.randint(1, 3)))
    urgent = rng.choice((" && ", " || ")).join(condition(n) for n in (own, *rng.sample(names, rng.randint(0, 2))))
    extra, joined = condition(own), rng.choice(("&&", "||"))

    def text(rule: str) -> str:
        head = f"c.points == (if {rule} {{ 10 }} else {{ 0 }}); c.open == old(c.open);" if number else f"c.open == ({rule}); c.points == old(c.points);"
        return f"{head} c.urgent == ({urgent}); c.free == old(c.free); c.buyer == old(c.buyer);"

    return "a number and its old value" if number else "a flag and its old value", f"{joined} {extra}", text(first), text(f"({first}) {joined} {extra}")


def random_condition(seed: int) -> tuple[str, str, str, str, str]:
    """Data that must never be sent in, described by one, two or three conditions, and a contract that accepts all of it."""
    rng = random.Random(seed)
    fee = rng.random() < 0.5
    written = (random_fee(seed) if fee else random_case(seed))[2]
    names = ["amount", "days", "country", "member"] if fee else ["amount", "b.age", "b.score", "b.id", "b.country", "b.blocked"]

    def condition(name: str) -> str:
        if name in ("b.blocked", "member"):
            return rng.choice((name, f"!{name}"))
        if "country" in name:
            return f"{name} {rng.choice(('!=', '!=', '=='))} {rng.randint(1, 9)}"
        most = {"amount": 1000, "b.age": 90, "b.score": 1000, "b.id": 10**6, "days": 365}[name]
        return f"{name} {rng.choice(('<=', '<', '>=', '>'))} {rng.randint(1, most)}"

    many = rng.randint(1, 3)
    valid = " || ".join(condition(n) for n in rng.sample(names, many))
    return f"{'a fee' if fee else 'yes or no'}, {many} condition(s)", valid, written, written, valid


def run(case: tuple[str, ...]) -> Optional[tuple[bool, bool, int, int]]:
    return noticed(*case[2:])


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--random", type=int, default=0)
    parser.add_argument("--strict", action="store_true")
    parser.add_argument("--numbers", action="store_true")
    parser.add_argument("--valid", action="store_true")
    parser.add_argument("--codes", action="store_true")
    parser.add_argument("--parts", action="store_true")
    parser.add_argument("--own", action="store_true", help="like --parts, but the condition is about the old value of the thing itself")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if (args.valid or args.codes or args.parts or args.own) and not args.random:
        parser.error("--valid, --codes, --parts and --own need --random")
    make = random_own if args.own else random_part if args.parts else random_condition if args.valid else random_check if args.codes else random_fee if args.numbers else lambda seed: random_case(seed, args.strict)
    cases = [make(args.seed * 1_000_000 + i) for i in range(args.random)]
    if not cases and args.numbers:
        cases = [("a calculated number", name, written, instead(written, when, value)) for written, rules in NUMBERS.items() for name, when, value in rules]
    elif not cases:
        cases = [(name, rule, written, f"{written} && ({rule})") for name, (written, rules) in SETS.items() for rule in rules]
    missed, sets = 0, {}
    with ProcessPoolExecutor(args.jobs) as pool:
        for (name, rule, written, *_), row in zip(cases, pool.map(run, cases)):
            if row is not None:
                sets.setdefault(name, []).append(row)
                missed += not row[1]
                if not args.random or not row[1]:
                    before, after = ("noticed" if r else "MISSED" for r in row[:2])
                    print(f"  {rule:34} before: {before:8} now: {after:8}" + (f" contract: {written}" if args.random else ""), flush=True)
    for name, rows in sorted(sets.items()):
        n = len(rows)
        print(f"{name}: noticed without {'the table' if args.numbers else 'the question' if args.valid else 'the two questions'} {sum(r[0] for r in rows)} of {n}, with them {sum(r[1] for r in rows)} of {n}; "
              f"{sum(r[2] for r in rows) / n:.1f} questions without, {sum(r[3] for r in rows) / n:.1f} with them")
    return 1 if missed else 0


if __name__ == "__main__":
    sys.exit(main())
