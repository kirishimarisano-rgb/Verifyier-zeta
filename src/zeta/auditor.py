"""Contract Auditor for Zeta v0.1 specs.

Checks:
1. Precondition satisfiability (detects contradictory/vacuous requires clauses).
2. Postcondition feasibility (detects impossible ensures clauses).
3. Concrete sample generation: 2 valid (requires-satisfying) and 2 invalid (requires-violating) inputs.
4. Lazy/trivial implementation smuggling tests (e.g., return 0 / 1 / -1 / false / true / [] / zero-struct / identity).
5. Constant-function search: is there any constant c with `forall valid inputs. ensures(result = c)`?
6. Spec fn sanity: contradictory requires, undefined bodies, and ensures their body does not meet.
"""

from __future__ import annotations

import json
import time
from dataclasses import dataclass, field
from typing import Any, Iterable, Optional

import z3

from zeta.anticheat import check_forbidden
from zeta.ast_nodes import (
    SIGNED_FIXED_INT_TYPES,
    ArrayType,
    Expr,
    FnDecl,
    MapType,
    Param,
    PrimitiveType,
    Program,
    SpecFnDecl,
    StructDecl,
    StructType,
    TypeNode,
    types_equal,
)
from zeta.typecheck import TypeCheckError, typecheck_program
from zeta.verifier import Verifier, Z3TypeRegistry, eval_spec_expr

# Constant-function search limits. Running out of either reports CONSTANT_SOLVER_UNKNOWN, never PASS.
MAX_CONSTANT_ROUNDS = 24
MAX_CONCRETE_ARRAY = 64
SHAPE_SIZES = (1, 2, 0, 3)
RETRY_SEEDS = (1, 2, 3)  # further attempts at a query that Z3 leaves open, each with a tenth of the time


@dataclass
class AuditFinding:
    severity: str  # "ERROR", "WARNING", "INFO"
    rule: str
    message: str
    function: Optional[str] = None
    candidate: Optional[str] = None
    line: Optional[int] = None
    col: Optional[int] = None

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {
            "severity": self.severity,
            "rule": self.rule,
            "message": self.message,
        }
        if self.function is not None:
            d["function"] = self.function
        if self.candidate is not None:
            d["candidate"] = self.candidate
        if self.line is not None:
            d["line"] = self.line
        if self.col is not None:
            d["col"] = self.col
        return d


@dataclass
class FunctionAuditResult:
    name: str
    passed: bool
    requires_satisfiable: bool
    valid_samples: list[dict[str, Any]] = field(default_factory=list)
    invalid_samples: list[dict[str, Any]] = field(default_factory=list)
    trivial_candidates_tested: list[str] = field(default_factory=list)
    smuggled_candidates: list[str] = field(default_factory=list)
    findings: list[AuditFinding] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "status": "PASS" if self.passed else "FAIL",
            "requires_satisfiable": self.requires_satisfiable,
            "valid_samples": self.valid_samples,
            "invalid_samples": self.invalid_samples,
            "trivial_candidates_tested": self.trivial_candidates_tested,
            "smuggled_candidates": self.smuggled_candidates,
            "findings": [f.to_dict() for f in self.findings],
        }


@dataclass
class AuditReport:
    passed: bool
    functions: list[FunctionAuditResult] = field(default_factory=list)
    errors: list[dict[str, Any]] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": "PASS" if self.passed else "FAIL",
            "functions": [f.to_dict() for f in self.functions],
            "errors": self.errors,
        }


class _Solver(z3.Solver):
    """Ask again from another starting point when Z3 finds no answer.

    Whether a query takes milliseconds or runs into the timeout can depend on nothing but the names in it, and then the
    same good contract passes the audit on one day and fails on the next. Every attempt decides the same assertions, so
    any definite answer counts. Without one the result stays `unknown`, which is an error.
    """

    def __init__(self) -> None:
        super().__init__()
        self._limit, self._answered = 0, None

    def set(self, *args: Any, **kwargs: Any) -> None:
        if "timeout" in kwargs:
            self._limit = kwargs["timeout"]
            args = (*args, "timeout", kwargs.pop("timeout"))
        elif args and args[0] == "timeout":
            self._limit = args[1]
        super().set(*args, **kwargs)

    def check(self, *assumptions: z3.BoolRef) -> z3.CheckSatResult:
        self._answered = None
        result = super().check(*assumptions)
        for seed in RETRY_SEEDS if result == z3.unknown else ():
            again = z3.Solver()
            again.set("timeout", max(1, self._limit // 10))
            again.set("random_seed", seed)
            again.add(*self.assertions())
            if (result := again.check(*assumptions)) != z3.unknown:
                self._answered = again
                break
        return result

    def model(self) -> z3.ModelRef:
        return self._answered.model() if self._answered is not None else super().model()


class ContractAuditor:
    def __init__(self, program: Program, timeout_ms: int = 5000) -> None:
        self.program = program
        self.timeout_ms = timeout_ms

    def audit(self) -> AuditReport:
        forbidden = check_forbidden(self.program)
        if forbidden:
            return AuditReport(passed=False, errors=[v.to_dict() for v in forbidden])

        try:
            checker = typecheck_program(self.program)
        except TypeCheckError as exc:
            return AuditReport(
                passed=False,
                errors=[{"rule": "TYPE_ERROR", **e.to_dict()} for e in exc.errors],
            )

        if not checker.fns:
            return AuditReport(
                passed=False,
                errors=[{"rule": "EMPTY_CONTRACT", "message": "The spec declares no fn, so there is no contract to audit"}],
            )

        reg = Z3TypeRegistry.of(checker)
        self._prover = Verifier(self.program, timeout_ms=self.timeout_ms)
        self._prover.load(checker, reg)
        results = [self._audit_function(fn, reg, checker.structs, checker.spec_fns) for fn in checker.fns.values()]
        # Like the verifier, list a spec fn only when something is wrong with it.
        results += [res for spec in checker.spec_fns.values() if not (res := self._audit_spec_fn(spec, reg, checker.spec_fns)).passed]
        return AuditReport(passed=all(res.passed for res in results), functions=results)

    def _audit_spec_fn(self, spec: SpecFnDecl, reg: Z3TypeRegistry, spec_fns: dict[str, SpecFnDecl]) -> FunctionAuditResult:
        findings: list[AuditFinding] = []

        def report(rule: str, message: str, line: int = spec.span.line, col: int = spec.span.col) -> None:
            findings.append(AuditFinding(severity="ERROR", rule=rule, message=message, function=spec.name, line=line, col=col))

        satisfiable = z3.sat
        if spec.requires:
            types = {p.name: p.type_ann for p in spec.params}
            env = {p.name: reg.fresh_const(p.name, p.type_ann) for p in spec.params}
            solver = _Solver()
            solver.set("timeout", self.timeout_ms)
            for name, value in env.items():
                solver.add(*reg.type_bounds(value, types[name]))
            solver.add(*[eval_spec_expr(r, env, env, types, reg, spec_fns) for r in spec.requires])
            satisfiable = self._check_with_witness(solver, [(env[n], t) for n, t in types.items()], reg)
            if satisfiable == z3.unsat:
                report("CONTRADICTORY_SPEC_FN_PRECONDITION",
                       f"Preconditions (requires) of spec fn '{spec.name}' are contradictory / unsatisfiable")
            elif satisfiable == z3.unknown:
                report("SPEC_FN_PRECONDITION_SOLVER_UNKNOWN",
                       f"Z3 could not determine satisfiability of requires for spec fn '{spec.name}': {solver.reason_unknown()}")

        if satisfiable == z3.sat:
            for fail in self._prover.verify_spec_fn(spec).failures:
                rule = "SPEC_DOMAIN" if fail.rule.startswith("spec_domain") else "SPEC_FN_POSTCONDITION"
                report(rule, f"spec fn '{spec.name}': {fail.message}; counterexample: {fail.counterexample}", fail.line, fail.col)

        return FunctionAuditResult(
            name=spec.name, passed=not findings, requires_satisfiable=satisfiable == z3.sat, findings=findings)

    def _check_with_witness(
        self, solver: z3.Solver, values: list[tuple[z3.ExprRef, TypeNode]], reg: Z3TypeRegistry
    ) -> z3.CheckSatResult:
        """Decide satisfiability, retrying an `unknown` under *stronger* constraints.

        Only SAT transfers back to the original query, so only SAT is taken from the retry.
        """
        result = solver.check()
        if result != z3.unknown:
            return result
        hints = [h for value, t in values for h in self._singleton_arrays(value, t, reg)]
        if hints:
            witness = _Solver()
            witness.set("timeout", self.timeout_ms)
            witness.add(*solver.assertions(), *hints)
            if witness.check() == z3.sat:
                return z3.sat
        return z3.sat if _small_witness(reg, values, solver.assertions(), self.timeout_ms) else z3.unknown

    def _audit_function(
        self,
        fn: FnDecl,
        reg: Z3TypeRegistry,
        structs: dict[str, StructDecl],
        spec_fns: dict[str, Any],
    ) -> FunctionAuditResult:
        findings: list[AuditFinding] = []
        env: dict[str, z3.ExprRef] = {}
        types: dict[str, TypeNode] = {}
        param_bounds: list[z3.BoolRef] = []

        for p in fn.params:
            zv = reg.fresh_const(p.name, p.type_ann)
            env[p.name] = zv
            types[p.name] = p.type_ann
            param_bounds.extend(reg.type_bounds(zv, p.type_ann))

        # Clauses are read left to right: each one may rely on the earlier ones for its own domain.
        req_exprs: list[z3.BoolRef] = []
        domains: list[tuple[Expr, list[z3.BoolRef], z3.BoolRef]] = []
        for req in fn.requires:
            checks: list[z3.BoolRef] = []
            value = eval_spec_expr(req, env, env, types, reg, spec_fns, checks)
            if checks:
                domains.append((req, list(req_exprs), z3.And(*checks)))
            req_exprs.append(value)
        req_conj = z3.And(*req_exprs) if req_exprs else z3.BoolVal(True)

        # 1. Check satisfiability of requires + generate 2 valid concrete samples
        valid_samples = self._generate_samples(
            fn=fn,
            env=env,
            reg=reg,
            base_constraints=param_bounds + [req_conj],
            count=2,
        )

        if not valid_samples:
            # Double-check without small-array hints whether truly unsat
            s = _Solver()
            s.set("timeout", self.timeout_ms)
            for c in param_bounds:
                s.add(c)
            s.add(req_conj)
            check_res = s.check()
            if check_res == z3.unsat:
                findings.append(
                    AuditFinding(
                        severity="ERROR",
                        rule="CONTRADICTORY_PRECONDITION",
                        message=f"Preconditions (requires) of '{fn.name}' are contradictory / unsatisfiable",
                        function=fn.name,
                        line=fn.span.line,
                        col=fn.span.col,
                    )
                )
                return FunctionAuditResult(
                    name=fn.name,
                    passed=False,
                    requires_satisfiable=False,
                    findings=findings,
                )
            findings.append(
                AuditFinding(
                    severity="ERROR",
                    rule="PRECONDITION_SOLVER_UNKNOWN",
                    message=f"Z3 could not determine satisfiability of requires for '{fn.name}': {s.reason_unknown()}",
                    function=fn.name,
                    line=fn.span.line,
                    col=fn.span.col,
                )
            )
            return FunctionAuditResult(
                name=fn.name,
                passed=False,
                requires_satisfiable=False,
                findings=findings,
            )

        if len(valid_samples) < 2 and len(fn.params) > 0:
            findings.append(
                AuditFinding(
                    severity="INFO",
                    rule="NARROW_PRECONDITION",
                    message=f"Only {len(valid_samples)} distinct valid input(s) exist for '{fn.name}'",
                    function=fn.name,
                )
            )

        # 2. Generate 2 invalid concrete samples (violating requires within type bounds)
        invalid_samples: list[dict[str, Any]] = []
        if fn.requires:
            invalid_samples = self._generate_samples(
                fn=fn,
                env=env,
                reg=reg,
                base_constraints=param_bounds + [z3.Not(req_conj)],
                count=2,
            )
            violated = _Solver()
            violated.set("timeout", self.timeout_ms)
            violated.add(*param_bounds, z3.Not(req_conj))
            if not invalid_samples and violated.check() == z3.unsat:
                findings.append(
                    AuditFinding(
                        severity="INFO",
                        rule="REQUIRES_TAUTOLOGY",
                        message=f"Preconditions of '{fn.name}' are always true for all well-typed inputs",
                        function=fn.name,
                    )
                )

        # 3. Check ensures presence and postcondition feasibility
        if not fn.ensures:
            findings.append(
                AuditFinding(
                    severity="WARNING",
                    rule="WEAK_CONTRACT",
                    message=f"Function '{fn.name}' has no ensures clauses — any trivial implementation passes",
                    function=fn.name,
                    candidate="<any>",
                    line=fn.span.line,
                    col=fn.span.col,
                )
            )
            return FunctionAuditResult(
                name=fn.name,
                passed=False,
                requires_satisfiable=True,
                valid_samples=valid_samples,
                invalid_samples=invalid_samples,
                trivial_candidates_tested=["<any>"],
                smuggled_candidates=["<any>"],
                findings=findings,
            )

        is_void = isinstance(fn.return_type, PrimitiveType) and fn.return_type.name == "void"

        # Check whether ANY valid input/output pair can satisfy ensures (detect impossible postcondition)
        feas_solver = _Solver()
        feas_solver.set(timeout=self.timeout_ms)
        for c in param_bounds:
            feas_solver.add(c)
        feas_solver.add(req_conj)
        feas_post_env = dict(env)
        feas_types = dict(types)
        for p in fn.params:
            if p.mutable:
                post_p = reg.fresh_const(reg.fresh_name(f"{p.name}_post"), p.type_ann)
                feas_post_env[p.name] = post_p
                for bc in reg.type_bounds(post_p, p.type_ann):
                    feas_solver.add(bc)
        if not is_void:
            ret_sym = reg.fresh_const(reg.fresh_name("result"), fn.return_type)
            feas_post_env["result"] = ret_sym
            feas_types["result"] = fn.return_type
            for bc in reg.type_bounds(ret_sym, fn.return_type):
                feas_solver.add(bc)
        feas_ens: list[z3.BoolRef] = []
        for ens in fn.ensures:
            checks = []
            value = eval_spec_expr(ens, feas_post_env, env, feas_types, reg, spec_fns, checks)
            if checks:
                domains.append((ens, [req_conj, *feas_ens], z3.And(*checks)))
            feas_ens.append(value)
        post_bounds = [
            bound for name, value in feas_post_env.items() if value is not env.get(name)
            for bound in reg.type_bounds(value, feas_types[name])
        ]
        tracked = {name: (value, feas_types[name]) for name, value in {**env, "result": feas_post_env.get("result")}.items()
                   if value is not None}
        for clause, assumptions, condition in domains:
            fail = self._prover.prove(
                "spec_domain", "Contract clause may be undefined (index out of bounds, zero divisor, cast out of range, "
                "or unmet spec fn precondition)", clause.span, condition,
                [*param_bounds, *post_bounds, *assumptions], tracked)
            if fail is not None:
                findings.append(
                    AuditFinding(
                        severity="ERROR",
                        rule="SPEC_DOMAIN",
                        message=f"{fail.message}; counterexample: {fail.counterexample}",
                        function=fn.name,
                        line=fail.line,
                        col=fail.col,
                    )
                )
        feas_solver.add(z3.And(*feas_ens))
        feasibility = self._check_with_witness(
            feas_solver,
            [(v, feas_types[n]) for n, v in feas_post_env.items()] + [(v, types[n]) for n, v in env.items()],
            reg,
        )
        if feasibility == z3.unknown:
            findings.append(AuditFinding(severity="ERROR", rule="POSTCONDITION_SOLVER_UNKNOWN",
                                         message=feas_solver.reason_unknown(), function=fn.name))
        if feasibility == z3.unsat:
            findings.append(
                AuditFinding(
                    severity="ERROR",
                    rule="UNSATISFIABLE_POSTCONDITION",
                    message=f"No valid output can satisfy ensures clauses of '{fn.name}'",
                    function=fn.name,
                    line=fn.span.line,
                    col=fn.span.col,
                )
            )

        # 4. Test common lazy/trivial implementations against ensures
        candidates = self._build_trivial_candidates(fn, env, reg, structs)
        tested_labels: list[str] = []
        smuggled: list[str] = []

        for label, ret_val_opt in candidates:
            tested_labels.append(label)
            cand_env = dict(env)
            cand_types = dict(types)
            if ret_val_opt is not None:
                cand_env["result"] = ret_val_opt
                cand_types["result"] = fn.return_type
            ens_exprs = [eval_spec_expr(e, cand_env, env, cand_types, reg, spec_fns) for e in fn.ensures]
            ens_conj = z3.And(*ens_exprs)

            # Lazy impl smuggles through iff NO valid input violates ensures with this candidate!
            s = _Solver()
            s.set("timeout", self.timeout_ms)
            for c in param_bounds:
                s.add(c)
            s.add(req_conj)
            s.add(z3.Not(ens_conj))
            res = s.check()
            if res == z3.unknown and not _small_witness(
                    reg, [(env[p.name], p.type_ann) for p in fn.params], s.assertions(), self.timeout_ms):
                findings.append(AuditFinding(severity="ERROR", rule="CANDIDATE_SOLVER_UNKNOWN",
                                             message=s.reason_unknown(), function=fn.name, candidate=label))
            if res == z3.unsat:
                smuggled.append(label)
                findings.append(
                    AuditFinding(
                        severity="WARNING",
                        rule="WEAK_CONTRACT",
                        message=f"Weak contract on '{fn.name}': trivial/lazy implementation ({label}) satisfies all ensures clauses for every valid input",
                        function=fn.name,
                        candidate=label,
                        line=fn.span.line,
                        col=fn.span.col,
                    )
                )

        # 5. The catalog above only knows a few constants; search all of them.
        if feasibility == z3.sat and not smuggled:
            search = _ConstantSearch(self, fn, env, types, param_bounds, req_conj, reg, spec_fns)
            for label, finding in search.run():
                tested_labels.append(label)
                if finding is not None:
                    findings.append(finding)
                    if finding.rule == "WEAK_CONTRACT":
                        smuggled.append(finding.candidate or label)

        has_blocker = any(f.severity == "ERROR" or f.rule == "WEAK_CONTRACT" for f in findings)

        return FunctionAuditResult(
            name=fn.name,
            passed=not has_blocker,
            requires_satisfiable=True,
            valid_samples=valid_samples,
            invalid_samples=invalid_samples,
            trivial_candidates_tested=tested_labels,
            smuggled_candidates=smuggled,
            findings=findings,
        )

    def _build_trivial_candidates(
        self,
        fn: FnDecl,
        env: dict[str, z3.ExprRef],
        reg: Z3TypeRegistry,
        structs: dict[str, StructDecl],
    ) -> list[tuple[str, Optional[z3.ExprRef]]]:
        ret = fn.return_type
        cands: list[tuple[str, Optional[z3.ExprRef]]] = []

        if isinstance(ret, PrimitiveType):
            if ret.name == "void":
                cands.append(("no-op body", None))
                return cands
            if ret.name == "bool":
                cands.append(("return false", z3.BoolVal(False)))
                cands.append(("return true", z3.BoolVal(True)))
            elif ret.name in ("int",) or ret.name in SIGNED_FIXED_INT_TYPES:
                cands.append(("return 0", z3.IntVal(0)))
                cands.append(("return 1", z3.IntVal(1)))
                cands.append(("return -1", z3.IntVal(-1)))
            else:  # u32, u64
                cands.append(("return 0", z3.IntVal(0)))
                cands.append(("return 1", z3.IntVal(1)))
        elif isinstance(ret, ArrayType):
            cands.append(("return [] (empty array)", reg.default_value(ret)))
        elif isinstance(ret, MapType):
            cands.append(("return Map {} (empty map)", reg.default_value(ret)))
        elif isinstance(ret, StructType):
            if ret.name in reg.enums:
                einfo = reg.enum_sort_info(ret.name)
                for variant in einfo.decl.variants:
                    cands.append((f"return {ret.name}::{variant}", einfo.ctors[variant]))
            else:
                cands.append((f"return zero-initialized {ret.name}", reg.default_value(ret)))
                # Check if struct fields match parameter names/types (no-op struct construction)
                sdecl = structs.get(ret.name)
                if sdecl is not None:
                    param_map = {p.name: p for p in fn.params}
                    if all(f.name in param_map and types_equal(param_map[f.name].type_ann, f.type_ann) for f in sdecl.fields):
                        sinfo = reg.struct_sort_info(ret.name)
                        noop_val = sinfo.ctor(*[env[f.name] for f in sdecl.fields])
                        cands.append((f"return unchanged {ret.name} {{ ... }} (no-op)", noop_val))

        # Also test returning any parameter with identical type unchanged
        for p in fn.params:
            if types_equal(p.type_ann, ret):
                cands.append((f"return param '{p.name}' unchanged", env[p.name]))

        return cands

    def _small_map_hint(self, val: z3.ExprRef, t: MapType, reg: Z3TypeRegistry) -> z3.BoolRef:
        minfo = reg.map_sort_info(t)
        small = minfo.empty()
        for _ in range(2):
            small = z3.Store(small, reg.fresh_const(reg.fresh_name("_mk"), t.key), z3.Const(reg.fresh_name("_me"), minfo.option))
        return val == small

    def _singleton_arrays(self, val: z3.ExprRef, t: TypeNode, reg: Z3TypeRegistry) -> list[z3.BoolRef]:
        if isinstance(t, ArrayType):
            info = reg.array_sort_info(t)
            return [info.len_acc(val) == 1, info.data_acc(val) == z3.K(z3.IntSort(), reg.default_value(t.elem))]
        if isinstance(t, MapType):
            return [self._small_map_hint(val, t, reg)]
        hints = []
        if isinstance(t, StructType) and t.name not in reg.enums:
            info = reg.struct_sort_info(t.name)
            for field in info.decl.fields:
                hints.extend(self._singleton_arrays(info.accessors[field.name](val), field.type_ann, reg))
        return hints

    def _blocking_clause(
        self,
        model: z3.ModelRef,
        fn: FnDecl,
        env: dict[str, z3.ExprRef],
        reg: Z3TypeRegistry,
    ) -> z3.BoolRef:
        diffs: list[z3.BoolRef] = []
        for p in fn.params:
            diffs.extend(self._value_diff_clauses(model, env[p.name], p.type_ann, reg))
        return z3.Or(*diffs) if diffs else z3.BoolVal(False)

    def _value_diff_clauses(
        self,
        model: z3.ModelRef,
        val: z3.ExprRef,
        t: TypeNode,
        reg: Z3TypeRegistry,
    ) -> list[z3.BoolRef]:
        if isinstance(t, PrimitiveType):
            ev = model.eval(val, model_completion=True)
            return [val != ev]
        if isinstance(t, ArrayType):
            info = reg.array_sort_info(t)
            len_expr = info.len_acc(val)
            len_ev = model.eval(len_expr, model_completion=True)
            clauses: list[z3.BoolRef] = [len_expr != len_ev]
            if z3.is_int_value(len_ev):
                concrete_len = min(max(len_ev.as_long(), 0), 8)
                data_expr = info.data_acc(val)
                for idx in range(concrete_len):
                    el_expr = z3.Select(data_expr, z3.IntVal(idx))
                    clauses.extend(self._value_diff_clauses(model, el_expr, t.elem, reg))
            return clauses
        if isinstance(t, MapType):
            return [val != reg.concrete_map_expr(model, val, t)]
        if isinstance(t, StructType):
            if t.name in reg.enums:
                ev = model.eval(val, model_completion=True)
                return [val != ev]
            sinfo = reg.struct_sort_info(t.name)
            clauses = []
            for f in sinfo.decl.fields:
                clauses.extend(self._value_diff_clauses(model, sinfo.accessors[f.name](val), f.type_ann, reg))
            return clauses
        return []

    def _generate_samples(
        self,
        fn: FnDecl,
        env: dict[str, z3.ExprRef],
        reg: Z3TypeRegistry,
        base_constraints: list[z3.BoolRef],
        count: int,
    ) -> list[dict[str, Any]]:
        if not fn.params:
            # 0-parameter function: either satisfiable once or not at all
            s = _Solver()
            s.set("timeout", self.timeout_ms)
            for c in base_constraints:
                s.add(c)
            return [{}] if s.check() == z3.sat else []

        samples: list[dict[str, Any]] = []
        blocking: list[z3.BoolRef] = []

        # Prefer small readable arrays (len <= 4) first, including arrays inside structs
        small_array_hints: list[z3.BoolRef] = []

        def collect_array_hints(val: z3.ExprRef, t: TypeNode) -> None:
            if isinstance(t, ArrayType):
                info = reg.array_sort_info(t)
                small_array_hints.append(info.len_acc(val) <= 4)
            elif isinstance(t, MapType):
                small_array_hints.append(self._small_map_hint(val, t, reg))
            elif isinstance(t, StructType) and t.name not in reg.enums:
                sinfo = reg.struct_sort_info(t.name)
                for f in sinfo.decl.fields:
                    collect_array_hints(sinfo.accessors[f.name](val), f.type_ann)

        for p in fn.params:
            collect_array_hints(env[p.name], p.type_ann)

        for _ in range(count):
            model: Optional[z3.ModelRef] = None
            for use_hints in ([True, False] if small_array_hints else [False]):
                s = _Solver()
                s.set("timeout", self.timeout_ms)
                for c in base_constraints:
                    s.add(c)
                for b in blocking:
                    s.add(b)
                if use_hints:
                    for h in small_array_hints:
                        s.add(h)
                if s.check() == z3.sat:
                    model = s.model()
                    break
            if model is None:
                witness = _small_witness(reg, [(env[p.name], p.type_ann) for p in fn.params],
                                         [*base_constraints, *blocking], self.timeout_ms)
                if witness is None:
                    break
                shape, found = witness
                pinned = _Solver()
                pinned.add(*[value == found.eval(filled, model_completion=True) for value, filled in shape])
                pinned.check()
                model = pinned.model()
            sample = {p.name: reg.extract_model_value(model, env[p.name], p.type_ann) for p in fn.params}
            samples.append(sample)
            blocking.append(self._blocking_clause(model, fn, env, reg))

        return samples


def _blank(reg: Z3TypeRegistry, t: TypeNode, size: int) -> z3.ExprRef:
    """A value of type `t` in which every array and map, at every depth, has `size` elements, or as many as there are keys."""
    if isinstance(t, ArrayType):
        return reg.array_sort_info(t).ctor(z3.K(z3.IntSort(), _blank(reg, t.elem, size)), z3.IntVal(size))
    if isinstance(t, MapType):
        info, made = reg.map_sort_info(t), reg.default_value(t)
        for key in _some_keys(reg, t.key, size):
            made = info.put(made, key, _blank(reg, t.val, size))
        return made
    if isinstance(t, StructType) and t.name not in reg.enums:
        info = reg.struct_sort_info(t.name)
        if info.decl.fields:
            return info.ctor(*[_blank(reg, f.type_ann, size) for f in info.decl.fields])
    return reg.default_value(t)


def _some_keys(reg: Z3TypeRegistry, t: TypeNode, count: int) -> list[z3.ExprRef]:
    if isinstance(t, StructType):
        return list(reg.enum_sort_info(t.name).ctors.values())[:count]
    return [z3.BoolVal(b) for b in (False, True)][:count] if isinstance(t, PrimitiveType) and t.name == "bool" else [z3.IntVal(i) for i in range(count)]


def map_entries(constant: z3.ExprRef) -> Optional[list[tuple[z3.ExprRef, z3.ExprRef]]]:
    """Keys and values of a map that is written out, one `put` after the other. None if it is anything else."""
    found: dict[int, tuple[z3.ExprRef, z3.ExprRef]] = {}
    dropped: set[int] = set()
    term = z3.simplify(constant)
    while z3.is_store(term):
        term, key, entry = term.children()
        if key.get_id() not in found and key.get_id() not in dropped:
            if not z3.is_app(entry) or entry.decl().kind() != z3.Z3_OP_DT_CONSTRUCTOR:
                return None
            if entry.num_args():
                found[key.get_id()] = key, entry.arg(0)
            else:
                dropped.add(key.get_id())
    return list(found.values()) if z3.is_K(term) and term.arg(0).num_args() == 0 else None


def _symbolic(
    reg: Z3TypeRegistry, constant: z3.ExprRef, t: TypeNode, leaves: list[tuple[z3.ExprRef, TypeNode]]
) -> z3.ExprRef:
    """Keep the array lengths of `constant` and replace every scalar in it by a fresh variable, listed in `leaves`.

    The keys of a map become variables as well. Some of them may be equal, so this covers the smaller maps, too."""
    if isinstance(t, MapType):
        entries = map_entries(constant)
        if entries is None or len(entries) > MAX_CONCRETE_ARRAY:
            return constant
        minfo, made = reg.map_sort_info(t), reg.default_value(t)
        for key, value in entries:
            made = minfo.put(made, _symbolic(reg, key, t.key, leaves), _symbolic(reg, value, t.val, leaves))
        return made
    if isinstance(t, ArrayType):
        info = reg.array_sort_info(t)
        length = z3.simplify(info.len_acc(constant))
        if not z3.is_int_value(length) or length.as_long() > MAX_CONCRETE_ARRAY:
            return constant
        data = z3.K(z3.IntSort(), reg.default_value(t.elem))
        for i in range(length.as_long()):
            data = z3.Store(data, i, _symbolic(reg, z3.Select(info.data_acc(constant), i), t.elem, leaves))
        return info.ctor(data, length)
    if isinstance(t, StructType) and t.name not in reg.enums:
        info = reg.struct_sort_info(t.name)
        if not info.decl.fields:
            return constant
        return info.ctor(*[_symbolic(reg, info.accessors[f.name](constant), f.type_ann, leaves) for f in info.decl.fields])
    leaves.append((reg.fresh_const(reg.fresh_name("shape"), t), t))
    return leaves[-1][0]


def _small_witness(
    reg: Z3TypeRegistry, values: list[tuple[z3.ExprRef, TypeNode]], constraints: Iterable[z3.BoolRef], timeout_ms: int
) -> Optional[tuple[list[tuple[z3.ExprRef, z3.ExprRef]], z3.ModelRef]]:
    """Look for a model in which every array is short, leaving all elements symbolic.

    Without unbounded arrays Z3 no longer gives up on element ranges such as those of Array<i64>. Finding
    nothing proves nothing: only SAT transfers to the original query.
    """
    if any(_has_array(reg, t) for _, t in values):
        constraints = list(constraints)
        for size in SHAPE_SIZES:
            shape = [(value, _symbolic(reg, _blank(reg, t, size), t, [])) for value, t in values]
            solver = _Solver()
            solver.set("timeout", max(1, timeout_ms // 10))
            solver.add(*[z3.simplify(z3.substitute(c, *shape)) for c in constraints])
            if solver.check() == z3.sat:
                return shape, solver.model()
    return None


def _has_array(reg: Z3TypeRegistry, t: TypeNode) -> bool:
    if isinstance(t, StructType):
        if t.name in reg.enums:
            return False
        return any(_has_array(reg, f.type_ann) for f in reg.struct_sort_info(t.name).decl.fields)
    return isinstance(t, (ArrayType, MapType))


class _ConstantSearch:
    """Decide `exists c. forall valid inputs. ensures(outputs = c)` by counterexample-guided search.

    Each round asks for a constant that satisfies ensures on every input seen so far, then for a valid
    input that refutes it. The constraints collected on c are necessary conditions, so UNSAT proves that
    no constant works. A constant with no refuting input is a complete implementation that ignores its
    arguments.
    """

    def __init__(self, auditor: ContractAuditor, fn: FnDecl, env: dict[str, z3.ExprRef], types: dict[str, TypeNode],
                 param_bounds: list[z3.BoolRef], requires: z3.BoolRef, reg: Z3TypeRegistry, spec_fns: dict[str, SpecFnDecl]) -> None:
        self.auditor, self.fn, self.env, self.types = auditor, fn, env, types
        self.requires, self.valid, self.reg, self.spec_fns = requires, [*param_bounds, requires], reg, spec_fns
        self.has_result = not (isinstance(fn.return_type, PrimitiveType) and fn.return_type.name == "void")
        self.mutable = [p for p in fn.params if p.mutable]

    def run(self) -> list[tuple[str, Optional[AuditFinding]]]:
        outcomes: list[tuple[str, Optional[AuditFinding]]] = []
        is_bool = isinstance(self.fn.return_type, PrimitiveType) and self.fn.return_type.name == "bool"
        is_enum = isinstance(self.fn.return_type, StructType) and self.fn.return_type.name in self.reg.enums
        if self.has_result and not is_bool and not is_enum:  # the catalog already tries all booleans and enum variants
            outcomes.append(self._search("return any constant", []))
        if self.mutable and not any(f and f.rule == "WEAK_CONTRACT" for _, f in outcomes):
            outcomes.append(self._search("set every output to a constant", self.mutable))
        return outcomes

    def _solver(self, *constraints: z3.BoolRef) -> z3.Solver:
        solver = _Solver()
        solver.set("timeout", self.auditor.timeout_ms)
        solver.add(*constraints)
        return solver

    def _search(self, label: str, written: list[Param]) -> tuple[str, Optional[AuditFinding]]:
        outputs: dict[str, tuple[z3.ExprRef, TypeNode]] = {
            p.name: (self.reg.fresh_const(self.reg.fresh_name("const_out"), p.type_ann), p.type_ann) for p in written
        }
        if self.has_result:
            outputs["result"] = (self.reg.fresh_const(self.reg.fresh_name("const_out"), self.fn.return_type), self.fn.return_type)
        post = {**self.env, **{name: value for name, (value, _) in outputs.items()}}
        types = {**self.types, **{name: t for name, (_, t) in outputs.items()}}
        ensures = z3.And(*[eval_spec_expr(e, post, self.env, types, self.reg, self.spec_fns) for e in self.fn.ensures])
        bounds = [b for value, t in outputs.values() for b in self.reg.type_bounds(value, t)]

        constants = self._find_constants(outputs, ensures, bounds)
        if isinstance(constants, str):
            return label, AuditFinding(
                severity="ERROR", rule="CONSTANT_SOLVER_UNKNOWN", function=self.fn.name, candidate=label,
                message=f"Could not decide whether a constant implementation of '{self.fn.name}' exists: {constants}",
                line=self.fn.span.line, col=self.fn.span.col)
        if constants is None:
            return label, None

        shown = self._describe(outputs, constants)
        if (written or not self.fn.params) and self._is_only_output(outputs, constants, ensures, bounds):
            # e.g. `fn reset(mut x: int) ensures { x == 0; }`: the constant is the full specification.
            return label, AuditFinding(
                severity="INFO", rule="CONSTANT_CONTRACT", function=self.fn.name, candidate=shown,
                message=f"'{self.fn.name}' is fully specified as a constant ({shown})")
        return label, AuditFinding(
            severity="WARNING", rule="WEAK_CONTRACT", function=self.fn.name, candidate=shown,
            message=f"Weak contract on '{self.fn.name}': a constant implementation ({shown}) that ignores every input "
                    "satisfies all ensures clauses for every valid input",
            line=self.fn.span.line, col=self.fn.span.col)

    def _find_constants(
        self, outputs: dict[str, tuple[z3.ExprRef, TypeNode]], ensures: z3.BoolRef, bounds: list[z3.BoolRef]
    ) -> dict[str, z3.ExprRef] | str | None:
        """Return the constants, None when provably none exist, or a reason when undecided."""
        deadline = time.monotonic() + 4 * self.auditor.timeout_ms / 1000
        # Quantified element bounds make Z3 answer `unknown`. Leaving them out only weakens the query, so
        # UNSAT still transfers; they are checked on the concrete candidate before it is accepted.
        synth = self._solver(*[
            b for value, t in outputs.values() for b in self.reg.type_bounds(value, t, include_array_quantifier=False)])
        seen: list[list[tuple[z3.ExprRef, z3.ExprRef]]] = []
        reason = f"no answer within {MAX_CONSTANT_ROUNDS} rounds"
        for _ in range(MAX_CONSTANT_ROUNDS):
            if time.monotonic() > deadline:
                reason = "time budget exhausted"
                break
            res = synth.check()
            if res == z3.unsat:
                return None
            if res == z3.sat:
                model = synth.model()
                constants = {name: self._concrete(model, value, t) for name, (value, t) in outputs.items()}
                chosen = [(value, constants[name]) for name, (value, _) in outputs.items()]
                refuter = self._refuting_input(z3.substitute(ensures, *chosen))
                if refuter == z3.unsat:
                    if self._solver(z3.Not(z3.substitute(z3.And(*bounds), *chosen))).check() == z3.unsat:
                        return constants
                    reason = "candidate constant outside its type"
                    break
            else:
                # No candidate, but any further valid input still adds a necessary condition.
                reason = synth.reason_unknown()
                refuter = self._refuting_input(z3.Or(*[self._same_input(known) for known in seen]))
            if not isinstance(refuter, list):
                if res == z3.sat:
                    reason = "refutation query undecided"
                break
            seen.append(refuter)
            synth.add(z3.substitute(ensures, *refuter))

        # Search did not converge, for example `result > x` over unbounded int: ask the quantified question.
        inputs = [self.env[p.name] for p in self.fn.params]
        body = z3.Implies(z3.And(*self.valid), ensures)
        # Z3 rarely answers it for unbounded arrays, so first ask it for the array lengths seen above, with every
        # element left symbolic. That covers fewer inputs, so again only UNSAT transfers.
        shapes: dict[str, z3.BoolRef] = {}
        for known in seen:
            leaves: list[tuple[z3.ExprRef, TypeNode]] = []
            shape = [(value, _symbolic(self.reg, constant, p.type_ann, leaves)) for (value, constant), p in zip(known, self.fn.params)]
            in_range = [b for leaf, t in leaves for b in self.reg.type_bounds(leaf, t)]
            claim = z3.simplify(z3.substitute(z3.Implies(z3.And(*in_range, self.requires), ensures), *shape))
            shapes.setdefault(self._shape_key(known), z3.ForAll([leaf for leaf, _ in leaves], claim) if leaves else claim)
        for direct in (self._solver(*synth.assertions(), *shapes.values()),
                       self._solver(*bounds, z3.ForAll(inputs, body) if inputs else body)):
            res = direct.check()
            if res == z3.unsat:
                return None
            if res != z3.sat:
                continue
            model = direct.model()
            constants = {name: self._concrete(model, value, t) for name, (value, t) in outputs.items()}
            claim = z3.substitute(ensures, *[(value, constants[name]) for name, (value, _) in outputs.items()])
            in_type = z3.substitute(z3.And(*bounds), *[(value, constants[name]) for name, (value, _) in outputs.items()])
            if self._refuting_input(claim) == z3.unsat and self._solver(z3.Not(in_type)).check() == z3.unsat:
                return constants
        return reason

    def _refuting_input(self, claim: z3.BoolRef) -> list[tuple[z3.ExprRef, z3.ExprRef]] | z3.CheckSatResult | None:
        """A concrete valid input that violates `claim`, z3.unsat when none exists, or None when undecided."""
        small = [h for p in self.fn.params for h in self._small_arrays(self.env[p.name], p.type_ann)]
        params = [(self.env[p.name], p.type_ann) for p in self.fn.params]
        if witness := _small_witness(self.reg, params, [*self.valid, z3.Not(claim)], self.auditor.timeout_ms):
            shape, model = witness
            return [(value, self._concrete(model, filled, p.type_ann)) for (value, filled), p in zip(shape, self.fn.params)]
        for hints in ([small, []] if small else [[]]):
            solver = self._solver(*self.valid, z3.Not(claim), *hints)
            res = solver.check()
            if res == z3.sat:
                model = solver.model()
                return [(self.env[p.name], self._concrete(model, self.env[p.name], p.type_ann)) for p in self.fn.params]
            if res == z3.unsat and not hints:
                return z3.unsat
        return None

    def _same_input(self, known: list[tuple[z3.ExprRef, z3.ExprRef]]) -> z3.BoolRef:
        diffs = [d for (value, constant), p in zip(known, self.fn.params) for d in self._differences(value, constant, p.type_ann)]
        return z3.Not(z3.Or(*diffs))

    def _small_arrays(self, value: z3.ExprRef, t: TypeNode) -> list[z3.BoolRef]:
        if isinstance(t, ArrayType):
            return [self.reg.array_sort_info(t).len_acc(value) <= 4]
        if isinstance(t, StructType) and t.name not in self.reg.enums:
            info = self.reg.struct_sort_info(t.name)
            return [h for f in info.decl.fields for h in self._small_arrays(info.accessors[f.name](value), f.type_ann)]
        return []

    def _shape_key(self, known: list[tuple[z3.ExprRef, z3.ExprRef]]) -> str:
        def lengths(constant: z3.ExprRef, t: TypeNode) -> str:
            if isinstance(t, ArrayType):
                info = self.reg.array_sort_info(t)
                n = z3.simplify(info.len_acc(constant))
                if not z3.is_int_value(n) or n.as_long() > MAX_CONCRETE_ARRAY:
                    return "?"
                return f"[{','.join(lengths(z3.Select(info.data_acc(constant), i), t.elem) for i in range(n.as_long()))}]"
            if isinstance(t, MapType):
                entries = map_entries(constant)
                return "?" if entries is None else f"{{{','.join(lengths(value, t.val) for _, value in entries)}}}"
            if isinstance(t, StructType) and t.name not in self.reg.enums:
                info = self.reg.struct_sort_info(t.name)
                return f"({','.join(lengths(info.accessors[f.name](constant), f.type_ann) for f in info.decl.fields)})"
            return "."
        return ";".join(lengths(constant, p.type_ann) for (_, constant), p in zip(known, self.fn.params))

    def _concrete(self, model: z3.ModelRef, value: z3.ExprRef, t: TypeNode) -> z3.ExprRef:
        """Rebuild a model value from literals, dropping whatever Z3 stored outside array bounds."""
        if isinstance(t, ArrayType):
            info = self.reg.array_sort_info(t)
            length = model.eval(info.len_acc(value), model_completion=True)
            if z3.is_int_value(length) and 0 <= length.as_long() <= MAX_CONCRETE_ARRAY:
                data = z3.K(z3.IntSort(), self.reg.default_value(t.elem))
                for i in range(length.as_long()):
                    data = z3.Store(data, i, self._concrete(model, z3.Select(info.data_acc(value), i), t.elem))
                return info.ctor(data, length)
        if isinstance(t, MapType):
            minfo, made = self.reg.map_sort_info(t), self.reg.concrete_map_expr(model, value, t)
            for key, inside in map_entries(made) or []:
                made = minfo.put(made, key, self._concrete(model, inside, t.val))
            return made
        if isinstance(t, StructType) and t.name not in self.reg.enums:
            info = self.reg.struct_sort_info(t.name)
            if info.decl.fields:
                return info.ctor(*[self._concrete(model, info.accessors[f.name](value), f.type_ann) for f in info.decl.fields])
        return model.eval(value, model_completion=True)

    def _is_only_output(self, outputs: dict[str, tuple[z3.ExprRef, TypeNode]], constants: dict[str, z3.ExprRef],
                        ensures: z3.BoolRef, bounds: list[z3.BoolRef]) -> bool:
        other = z3.Or(*[d for name, (value, t) in outputs.items() for d in self._differences(value, constants[name], t)])
        return self._solver(*self.valid, *bounds, ensures, other).check() == z3.unsat

    def _differences(self, value: z3.ExprRef, constant: z3.ExprRef, t: TypeNode) -> list[z3.BoolRef]:
        if isinstance(t, ArrayType):
            info = self.reg.array_sort_info(t)
            length = z3.simplify(info.len_acc(constant))
            diffs = [info.len_acc(value) != length]
            if z3.is_int_value(length) and length.as_long() <= MAX_CONCRETE_ARRAY:
                for i in range(length.as_long()):
                    diffs += self._differences(z3.Select(info.data_acc(value), i), z3.Select(info.data_acc(constant), i), t.elem)
            return diffs
        if isinstance(t, StructType) and t.name not in self.reg.enums:
            info = self.reg.struct_sort_info(t.name)
            return [d for f in info.decl.fields
                    for d in self._differences(info.accessors[f.name](value), info.accessors[f.name](constant), f.type_ann)]
        return [value != constant]

    def _describe(self, outputs: dict[str, tuple[z3.ExprRef, TypeNode]], constants: dict[str, z3.ExprRef]) -> str:
        solver = _Solver()
        solver.check()
        model = solver.model()

        def text(name: str) -> str:
            return json.dumps(self.reg.extract_model_value(model, constants[name], outputs[name][1]))

        parts = [f"{name} = {text(name)}" for name in outputs if name != "result"]
        return "; ".join(parts + ([f"return {text('result')}"] if "result" in outputs else []))


def audit_program(program: Program, timeout_ms: int = 5000) -> AuditReport:
    return ContractAuditor(program, timeout_ms=timeout_ms).audit()
