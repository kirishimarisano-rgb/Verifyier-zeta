"""Contract Auditor for Zeta v0.1 specs.

Checks:
1. Precondition satisfiability (detects contradictory/vacuous requires clauses).
2. Postcondition feasibility (detects impossible ensures clauses).
3. Concrete sample generation: 2 valid (requires-satisfying) and 2 invalid (requires-violating) inputs.
4. Lazy/trivial implementation smuggling tests (e.g., return 0 / 1 / -1 / false / true / [] / zero-struct / identity).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Optional

import z3

from zeta.anticheat import check_forbidden
from zeta.ast_nodes import (
    SIGNED_FIXED_INT_TYPES,
    ArrayType,
    FnDecl,
    PrimitiveType,
    Program,
    StructDecl,
    StructType,
    TypeNode,
    types_equal,
)
from zeta.typecheck import TypeCheckError, typecheck_program
from zeta.verifier import Z3TypeRegistry, eval_spec_expr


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

        reg = Z3TypeRegistry(checker.structs)
        results: list[FunctionAuditResult] = []
        all_passed = True

        for fn in checker.fns.values():
            res = self._audit_function(fn, reg, checker.structs, checker.spec_fns)
            results.append(res)
            if not res.passed:
                all_passed = False

        return AuditReport(passed=all_passed, functions=results)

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

        req_exprs = []
        domains = []
        for req in fn.requires:
            checks = []
            value = eval_spec_expr(req, env, env, types, reg, spec_fns, checks)
            if checks:
                domains.append(z3.Implies(z3.And(*req_exprs), z3.And(*checks)))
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
            s = z3.Solver()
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
            if not invalid_samples:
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
        feas_solver = z3.Solver()
        feas_solver.set("timeout", self.timeout_ms)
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
        checks = []
        feas_ens = [eval_spec_expr(e, feas_post_env, env, feas_types, reg, spec_fns, checks) for e in fn.ensures]
        if checks:
            domains.append(z3.Implies(req_conj, z3.And(*checks)))
        if domains:
            domain_solver = z3.Solver()
            domain_solver.set(timeout=self.timeout_ms)
            domain_solver.add(*param_bounds, z3.Not(z3.And(*domains)))
            if domain_solver.check() != z3.unsat:
                findings.append(AuditFinding(severity="ERROR", rule="SPEC_DOMAIN",
                                             message="Cannot prove contract is defined", function=fn.name))
        feas_solver.add(z3.And(*feas_ens))
        feasibility = feas_solver.check()
        if feasibility == z3.unknown:
            # Search for a concrete witness under *stronger* constraints.
            # Only SAT transfers to the original feasibility query.
            hints = []
            for name, t in feas_types.items():
                hints.extend(self._singleton_arrays(feas_post_env[name], t, reg))
                if name in env:
                    hints.extend(self._singleton_arrays(env[name], t, reg))
            if hints:
                witness = z3.Solver()
                witness.set("timeout", self.timeout_ms)
                witness.add(*feas_solver.assertions(), *hints)
                if witness.check() == z3.sat:
                    feasibility = z3.sat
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
            s = z3.Solver()
            s.set("timeout", self.timeout_ms)
            for c in param_bounds:
                s.add(c)
            s.add(req_conj)
            s.add(z3.Not(ens_conj))
            res = s.check()
            if res == z3.unknown:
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
        elif isinstance(ret, StructType):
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

    def _singleton_arrays(self, val: z3.ExprRef, t: TypeNode, reg: Z3TypeRegistry) -> list[z3.BoolRef]:
        if isinstance(t, ArrayType):
            info = reg.array_sort_info(t)
            return [info.len_acc(val) == 1, info.data_acc(val) == z3.K(z3.IntSort(), reg.default_value(t.elem))]
        hints = []
        if isinstance(t, StructType):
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
        if isinstance(t, StructType):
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
            s = z3.Solver()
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
            elif isinstance(t, StructType):
                sinfo = reg.struct_sort_info(t.name)
                for f in sinfo.decl.fields:
                    collect_array_hints(sinfo.accessors[f.name](val), f.type_ann)

        for p in fn.params:
            collect_array_hints(env[p.name], p.type_ann)

        for _ in range(count):
            model: Optional[z3.ModelRef] = None
            for use_hints in ([True, False] if small_array_hints else [False]):
                s = z3.Solver()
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
                break
            sample = {p.name: reg.extract_model_value(model, env[p.name], p.type_ann) for p in fn.params}
            samples.append(sample)
            blocking.append(self._blocking_clause(model, fn, env, reg))

        return samples


def audit_program(program: Program, timeout_ms: int = 5000) -> AuditReport:
    return ContractAuditor(program, timeout_ms=timeout_ms).audit()
