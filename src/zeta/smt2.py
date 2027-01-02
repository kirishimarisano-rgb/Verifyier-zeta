"""Every proof obligation of a program as an SMT-LIB2 script that any solver can judge.

The scripts are printed here, not by Z3: a fixed list of operators, fresh names, and no output at all for anything
else. A script is `unsat` exactly if the obligation holds. Several scripts may exist for one obligation. All but the
last leave something out, so `unsat` counts for each of them, and `sat` counts only for the last one.

Not independent of Z3's side: the obligations come from the same symbolic execution in verifier.py.
"""

from __future__ import annotations

from typing import Any

import z3

from zeta.ast_nodes import Program
from zeta.logic import Query, digest as digest
from zeta.verifier import ProofObligation, Recursion, Verifier, _abstract_mod_expr, _contains_mod, _contains_quantifier

MAX_SCRIPT = 20_000_000
UNFOLDED = 3  # how often the meaning of a recursive spec fn is written out around the values that a question is about

_OPERATORS = {
    z3.Z3_OP_NOT: "not", z3.Z3_OP_IMPLIES: "=>", z3.Z3_OP_EQ: "=", z3.Z3_OP_DISTINCT: "distinct", z3.Z3_OP_ITE: "ite", z3.Z3_OP_XOR: "xor",
    z3.Z3_OP_LE: "<=", z3.Z3_OP_LT: "<", z3.Z3_OP_GE: ">=", z3.Z3_OP_GT: ">", z3.Z3_OP_ADD: "+", z3.Z3_OP_SUB: "-", z3.Z3_OP_UMINUS: "-",
    z3.Z3_OP_MUL: "*", z3.Z3_OP_IDIV: "div", z3.Z3_OP_MOD: "mod", z3.Z3_OP_SELECT: "select", z3.Z3_OP_STORE: "store",
}


class NotPrintable(Exception):
    """The formula uses something outside the fixed list of operators."""


class _Printer:
    def __init__(self) -> None:
        self.head: list[str] = []
        self.lines: list[str] = []
        self.size = 0
        self.sorts: dict[int, str] = {}  # by id; the objects are kept alive in self.alive
        self.names: dict[int, str] = {}  # declarations
        self.done: dict[int, str] = {}  # closed terms
        self.open: dict[int, bool] = {}
        self.bound: dict[int, str] = {}
        self.alive: list[Any] = []
        self.spelled_out = False  # inside a constant array cvc5 wants a value, not the name of one

    def _name(self, prefix: str) -> str:
        self.size += 1
        return f"{prefix}{self.size}"

    def sort(self, s: z3.SortRef) -> str:
        if s.kind() == z3.Z3_BOOL_SORT:
            return "Bool"
        if s.kind() == z3.Z3_INT_SORT:
            return "Int"
        if s.kind() == z3.Z3_ARRAY_SORT:
            return f"(Array {self.sort(s.domain())} {self.sort(s.range())})"
        if s.kind() != z3.Z3_DATATYPE_SORT:
            raise NotPrintable(f"sort {s}")
        key = s.get_id()
        if key not in self.sorts:
            name = self.sorts[key] = self._name("S")
            self.alive.append(s)
            cases = []
            for i in range(s.num_constructors()):
                constructor = s.constructor(i)
                fields = [(s.accessor(i, j), self.sort(constructor.domain(j))) for j in range(constructor.arity())]
                for decl, prefix in [(constructor, "mk"), *((f, "get") for f, _ in fields)]:
                    self.names[decl.get_id()] = self._name(prefix)
                    self.alive.append(decl)
                self.names[s.recognizer(i).get_id()] = f"(_ is {self.names[constructor.get_id()]})"
                self.alive.append(s.recognizer(i))
                cases.append(f"({' '.join([self.names[constructor.get_id()], *(f'({self.names[f.get_id()]} {of})' for f, of in fields)])})")
            self.head.append(f"(declare-datatypes (({name} 0)) (({' '.join(cases)})))")
        return self.sorts[key]

    def _function(self, decl: z3.FuncDeclRef) -> str:
        key = decl.get_id()
        if key not in self.names:
            domain = " ".join(self.sort(decl.domain(i)) for i in range(decl.arity()))
            result = self.sort(decl.range())
            self.names[key] = self._name("x")
            self.alive.append(decl)
            self.head.append(f"(declare-fun {self.names[key]} ({domain}) {result})")
        return self.names[key]

    def _is_open(self, e: z3.ExprRef) -> bool:
        key = e.get_id()
        if key not in self.open:
            self.alive.append(e)
            self.open[key] = key in self.bound or any(map(self._is_open, [e.body()] if z3.is_quantifier(e) else e.children()))
        return self.open[key]

    def term(self, e: z3.ExprRef) -> str:
        if self.spelled_out:
            return self._application(e)
        key = e.get_id()
        if key in self.bound:
            return self.bound[key]
        if key in self.done:
            return self.done[key]
        text = self._quantifier(e) if z3.is_quantifier(e) else self._application(e)
        if len(text) > MAX_SCRIPT:
            raise NotPrintable("formula too large")
        if self._is_open(e):
            return text
        if text.startswith("(") and len(text) > 40:  # shared terms get a name, so a DAG stays a DAG
            name = self._name("t")
            self.lines.append(f"(define-fun {name} () {self.sort(e.sort())} {text})")
            text = name
        self.done[key] = text
        self.alive.append(e)
        return text

    def _quantifier(self, e: z3.QuantifierRef) -> str:
        if e.is_lambda():
            raise NotPrintable("lambda")
        variables = [z3.Const(self._name("bound!"), e.var_sort(i)) for i in range(e.num_vars())]
        names = [self._name("q") for _ in variables]
        for v, name in zip(variables, names):
            self.bound[v.get_id()] = name
            self.alive.append(v)
        inside = [z3.substitute_vars(part, *reversed(variables)) for part in (e.body(), *(p for i in range(e.num_patterns()) for p in e.pattern(i).children()))]
        body, *triggers = map(self.term, inside)
        # Each trigger term is a pattern of its own: fewer conditions for an instance, and every instance is a valid one.
        patterns = "".join(f" :pattern ({t})" for t, part in zip(triggers, inside[1:]) if self._is_open(part))
        binder = " ".join(f"({name} {self.sort(v.sort())})" for v, name in zip(variables, names))
        return f"({'forall' if e.is_forall() else 'exists'} ({binder}) {f'(! {body}{patterns})' if patterns else body})"

    def _application(self, e: z3.ExprRef) -> str:
        if not z3.is_app(e):
            raise NotPrintable(e.sexpr()[:80])
        kind, args = e.decl().kind(), e.children()
        if z3.is_int_value(e):
            try:
                value = e.as_long()
                return str(value) if value >= 0 else f"(- {-value})"
            except ValueError as exc:
                raise NotPrintable("integer exceeds the decimal conversion limit") from exc
        if kind in (z3.Z3_OP_TRUE, z3.Z3_OP_FALSE):
            return "true" if kind == z3.Z3_OP_TRUE else "false"
        if kind in (z3.Z3_OP_AND, z3.Z3_OP_OR):
            conjunction = kind == z3.Z3_OP_AND
            if len(args) < 2:
                return self.term(args[0]) if args else "true" if conjunction else "false"
            return f"({'and' if conjunction else 'or'} {' '.join(map(self.term, args))})"
        if kind == z3.Z3_OP_CONST_ARRAY:
            outside, self.spelled_out = self.spelled_out, True
            value = self.term(args[0])
            self.spelled_out = outside
            return f"((as const {self.sort(e.sort())}) {value})"
        if kind in _OPERATORS:
            return f"({_OPERATORS[kind]} {' '.join(map(self.term, args))})"
        if kind in (z3.Z3_OP_DT_CONSTRUCTOR, z3.Z3_OP_DT_ACCESSOR, z3.Z3_OP_DT_RECOGNISER, z3.Z3_OP_DT_IS):
            self.sort(e.sort() if kind == z3.Z3_OP_DT_CONSTRUCTOR else args[0].sort())
            name = self.names.get(e.decl().get_id())
        elif kind in (z3.Z3_OP_UNINTERPRETED, z3.Z3_OP_RECURSIVE):  # what a recursive one means is added as facts, see unfolded()
            name = self._function(e.decl())
        else:
            name = None
        if name is None:
            raise NotPrintable(f"operator {e.decl().name()}")
        return f"({name} {' '.join(map(self.term, args))})" if args else name


class _Recursive:
    """Facts about the recursive spec fns in some formulas, which only Z3 knows without being told."""

    def __init__(self, known: list[Recursion]) -> None:
        self.known = {r.value.get_id(): r for r in known}

    def unfolded(self, formulas: list[z3.BoolRef]) -> tuple[list[z3.BoolRef], list[z3.BoolRef]]:
        """What the definitions say about the values that occur, and the definitions themselves."""
        seen: dict[int, z3.ExprRef] = {}  # the objects are kept, so that no id is used again
        used: dict[int, Recursion] = {}
        facts: list[z3.BoolRef] = []
        todo = formulas
        for _ in range(UNFOLDED if self.known else 0):
            fresh: list[z3.ExprRef] = []
            stack = list(todo)
            while stack:
                e = stack.pop()
                if e.get_id() in seen:
                    continue
                seen[e.get_id()] = e
                if z3.is_quantifier(e):
                    stack.append(e.body())
                elif z3.is_app(e):
                    stack += e.children()
                    if e.decl().get_id() in self.known:
                        used[e.decl().get_id()] = self.known[e.decl().get_id()]
                        if not _has_free(e):
                            fresh.append(e)
            todo = [e == z3.substitute(r.body, *zip(r.inputs, e.children())) for e in fresh for r in [self.known[e.decl().get_id()]]]
            facts += todo
        return facts, [z3.ForAll(r.inputs, r.value(*r.inputs) == r.body, patterns=[r.value(*r.inputs)]) for r in used.values()]


def _has_free(e: z3.ExprRef, depth: int = 0) -> bool:
    """Does the expression use the variable of a quantifier around it?"""
    if z3.is_var(e):
        return z3.get_var_index(e) >= depth
    if z3.is_quantifier(e):
        return _has_free(e.body(), depth + e.num_vars())
    return any(_has_free(c, depth) for c in e.children())


def script(formulas: list[z3.BoolRef]) -> str:
    """`unsat` exactly if no assignment satisfies all formulas."""
    printer = _Printer()
    asserted = [printer.term(f) for f in formulas]
    return "\n".join(["(set-logic ALL)", *printer.head, *printer.lines, *(f"(assert {a})" for a in asserted), "(check-sat)", ""])


class _Collector(Verifier):
    """The verifier with its solver taken out: it writes every question down instead of answering it."""

    def __init__(self, program: Program) -> None:
        super().__init__(program)
        self.queries: list[Query] = []

    def _scripts(self, *choices: list[z3.BoolRef]) -> tuple[str, ...]:
        """One text for each list of formulas, weaker ones first. Recursive spec fns are explained in all of them, and defined in the last."""
        assert self.reg is not None
        found = []
        for i, formulas in enumerate(choices, start=1):
            facts, definitions = _Recursive(self.reg.recursions()).unfolded(formulas)
            found.append(script(facts + formulas))
            if definitions and i == len(choices):
                found.append(script(definitions + facts + formulas))
        return tuple(found)

    def _is_unsatisfiable(self, conds: list[z3.BoolRef], about_types: list[z3.BoolRef]) -> bool:
        fn = self._current_fn
        assert fn is not None
        self.queries.append(Query(fn.name, "requires", "No input satisfies the requires clauses", fn.span.line, fn.span.col,
                                  self._scripts(*([conds, [*about_types, *conds]] if about_types else [conds]))))
        return False

    def _solve_obligation(self, ob: ProofObligation) -> None:
        assert self.reg is not None
        base = [*ob.assumptions, z3.Not(ob.condition)]
        choices = []
        if any(map(_contains_mod, base)) and any(map(_contains_quantifier, base)):
            unknown_mod = z3.Function(self.reg.fresh_name("mod"), z3.IntSort(), z3.IntSort(), z3.IntSort())
            cache: dict[int, z3.ExprRef] = {}
            choices.append([_abstract_mod_expr(e, unknown_mod, cache) for e in base])
        choices.append(base)
        if ob.array_elem_axioms:
            choices.append(ob.array_elem_axioms + base)
        self.queries.append(Query(ob.fn_name, ob.rule, ob.message, ob.line, ob.col, self._scripts(*choices)))


def queries(program: Program) -> list[Query]:
    """Every question `zeta verify` asks about a program that passes its other checks."""
    collector = _Collector(program)
    report = collector.verify()
    if not report.passed:
        raise NotPrintable("the program did not reach the proof stage")
    return collector.queries
