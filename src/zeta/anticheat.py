"""AST-level anticheat guard, contract AST canonicalization, and lockfile verification."""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import TYPE_CHECKING, Any, Callable, Optional

from zeta.ast_nodes import (
    FORBIDDEN_KEYWORDS,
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
    ForbiddenExpr,
    ForbiddenItem,
    ForbiddenStmt,
    IfExpr,
    IfStmt,
    IndexExpr,
    IntLit,
    Item,
    LetStmt,
    MapLit,
    MapType,
    MatchExpr,
    OldExpr,
    Param,
    PrimitiveType,
    Program,
    QuantifierExpr,
    ReturnStmt,
    SpecFnDecl,
    Stmt,
    StructDecl,
    StructField,
    StructLit,
    StructType,
    TypeNode,
    UnaryOp,
    VarExpr,
    WhileStmt,
)
from zeta.lexer import LexError
from zeta.parser import ParseError, parse_source, read_source
from zeta.typecheck import TypeCheckError, typecheck_program

if TYPE_CHECKING:
    from zeta.cases import GoldenCases

LOCK_SCHEMA_VERSION = "zeta-lock-v0.1"


@dataclass
class AnticheatViolation:
    rule: str
    message: str
    line: Optional[int] = None
    col: Optional[int] = None
    item: Optional[str] = None
    expected_sha256: Optional[str] = None
    actual_sha256: Optional[str] = None

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {
            "rule": self.rule,
            "message": self.message,
        }
        if self.line is not None:
            d["line"] = self.line
        if self.col is not None:
            d["col"] = self.col
        if self.item is not None:
            d["item"] = self.item
        if self.expected_sha256 is not None:
            d["expected_sha256"] = self.expected_sha256
        if self.actual_sha256 is not None:
            d["actual_sha256"] = self.actual_sha256
        return d


@dataclass
class MonitorReport:
    passed: bool
    spec_sha256: Optional[str] = None
    lock_sha256: Optional[str] = None
    impl_contract_sha256: Optional[str] = None
    violations: list[AnticheatViolation] = field(default_factory=list)
    checked_items: list[str] = field(default_factory=list)
    implementation: Optional[Program] = field(default=None, repr=False)
    specification: Optional[Program] = field(default=None, repr=False)
    # The exact text this verdict is about, by role: "spec", "lock", "impl".
    sources: dict[str, str] = field(default_factory=dict, repr=False)
    # The lock's golden case entry, plus whether a case file was compared with it. None for a plain lock.
    golden_cases: Optional[dict[str, Any]] = None
    # The same for the lock's review entry.
    review: Optional[dict[str, Any]] = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": "PASS" if self.passed else "FAIL",
            "spec_sha256": self.spec_sha256,
            "lock_sha256": self.lock_sha256,
            "impl_contract_sha256": self.impl_contract_sha256,
            "checked_items": self.checked_items,
            "violations": [v.to_dict() for v in self.violations],
            **({"golden_cases": self.golden_cases} if self.golden_cases is not None else {}),
            **({"review": self.review} if self.review is not None else {}),
        }


# ---------------------------------------------------------------------------
# 1. AST-level Forbidden Keyword / Construct Scanner
# ---------------------------------------------------------------------------


def check_forbidden(program: Program) -> list[AnticheatViolation]:
    """Walk the entire AST and report any forbidden keyword or construct."""
    violations: list[AnticheatViolation] = []

    def check_name(name: str, line: int, col: int, context: str) -> None:
        if name in FORBIDDEN_KEYWORDS:
            violations.append(
                AnticheatViolation(
                    rule="FORBIDDEN_CONSTRUCT",
                    message=f"Forbidden keyword '{name}' used in {context}",
                    line=line,
                    col=col,
                )
            )

    def walk_type(t: TypeNode) -> None:
        if isinstance(t, StructType):
            check_name(t.name, t.span.line, t.span.col, "type reference")
        elif isinstance(t, ArrayType):
            walk_type(t.elem)
        elif isinstance(t, MapType):
            walk_type(t.key)
            walk_type(t.val)

    def walk_expr(e: Expr) -> None:
        if isinstance(e, ForbiddenExpr):
            violations.append(
                AnticheatViolation(
                    rule="FORBIDDEN_CONSTRUCT",
                    message=f"Forbidden construct '{e.keyword}' in expression",
                    line=e.span.line,
                    col=e.span.col,
                )
            )
            return
        if isinstance(e, VarExpr):
            check_name(e.name, e.span.line, e.span.col, "variable reference")
        elif isinstance(e, UnaryOp):
            walk_expr(e.operand)
        elif isinstance(e, BinOp):
            walk_expr(e.left)
            walk_expr(e.right)
        elif isinstance(e, CallExpr):
            check_name(e.callee, e.span.line, e.span.col, "function call")
            for a in e.args:
                walk_expr(a)
        elif isinstance(e, IndexExpr):
            walk_expr(e.target)
            walk_expr(e.index)
        elif isinstance(e, FieldExpr):
            walk_expr(e.target)
            check_name(e.field, e.span.line, e.span.col, "field access")
        elif isinstance(e, StructLit):
            check_name(e.struct_name, e.span.line, e.span.col, "struct literal")
            for fname, fval in e.fields:
                check_name(fname, fval.span.line, fval.span.col, "struct literal field")
                walk_expr(fval)
        elif isinstance(e, ArrayLit):
            for el in e.elements:
                walk_expr(el)
        elif isinstance(e, OldExpr):
            walk_expr(e.expr)
        elif isinstance(e, CastExpr):
            walk_expr(e.expr)
            walk_type(e.target_type)
        elif isinstance(e, QuantifierExpr):
            for bname, btype in e.binders:
                check_name(bname, e.span.line, e.span.col, "quantifier binder")
                walk_type(btype)
            walk_expr(e.body)
        elif isinstance(e, IfExpr):
            walk_expr(e.cond)
            walk_expr(e.then_expr)
            walk_expr(e.else_expr)
        elif isinstance(e, EnumLit):
            check_name(e.enum_name, e.span.line, e.span.col, "enum literal")
            check_name(e.variant, e.span.line, e.span.col, "enum variant")
        elif isinstance(e, MatchExpr):
            walk_expr(e.scrutinee)
            for arm in e.arms:
                if arm.pattern is not None:
                    check_name(arm.pattern[0], arm.span.line, arm.span.col, "match pattern enum")
                    check_name(arm.pattern[1], arm.span.line, arm.span.col, "match pattern variant")
                walk_expr(arm.body)
        elif isinstance(e, MapLit):
            for k, v in e.entries:
                walk_expr(k)
                walk_expr(v)

    def walk_stmt(s: Stmt) -> None:
        if isinstance(s, ForbiddenStmt):
            violations.append(
                AnticheatViolation(
                    rule="FORBIDDEN_CONSTRUCT",
                    message=f"Forbidden construct '{s.keyword}' in statement",
                    line=s.span.line,
                    col=s.span.col,
                )
            )
            return
        if isinstance(s, LetStmt):
            check_name(s.name, s.span.line, s.span.col, "let binding")
            if s.type_ann is not None:
                walk_type(s.type_ann)
            walk_expr(s.value)
        elif isinstance(s, AssignStmt):
            walk_expr(s.target)
            walk_expr(s.value)
        elif isinstance(s, IfStmt):
            walk_expr(s.cond)
            for st in s.then_block:
                walk_stmt(st)
            if s.else_block is not None:
                for st in s.else_block:
                    walk_stmt(st)
        elif isinstance(s, WhileStmt):
            walk_expr(s.cond)
            for inv in s.invariants:
                walk_expr(inv)
            if s.decreases is not None:
                walk_expr(s.decreases)
            for st in s.body:
                walk_stmt(st)
        elif isinstance(s, AssertStmt):
            walk_expr(s.expr)
        elif isinstance(s, ReturnStmt):
            if s.value is not None:
                walk_expr(s.value)
        elif isinstance(s, ExprStmt):
            walk_expr(s.expr)

    for item in program.items:
        if isinstance(item, ForbiddenItem):
            violations.append(
                AnticheatViolation(
                    rule="FORBIDDEN_CONSTRUCT",
                    message=f"Forbidden top-level construct '{item.keyword}'",
                    line=item.span.line,
                    col=item.span.col,
                )
            )
        elif isinstance(item, StructDecl):
            check_name(item.name, item.span.line, item.span.col, "struct declaration")
            for f in item.fields:
                check_name(f.name, f.span.line, f.span.col, "struct field")
                walk_type(f.type_ann)
        elif isinstance(item, EnumDecl):
            check_name(item.name, item.span.line, item.span.col, "enum declaration")
            for v in item.variants:
                check_name(v, item.span.line, item.span.col, "enum variant")
        elif isinstance(item, SpecFnDecl):
            check_name(item.name, item.span.line, item.span.col, "spec fn declaration")
            for p in item.params:
                check_name(p.name, p.span.line, p.span.col, "spec fn parameter")
                walk_type(p.type_ann)
            walk_type(item.return_type)
            for r in item.requires:
                walk_expr(r)
            for e in item.ensures:
                walk_expr(e)
            if item.decreases is not None:
                walk_expr(item.decreases)
            walk_expr(item.body)
        elif isinstance(item, FnDecl):
            check_name(item.name, item.span.line, item.span.col, "fn declaration")
            for p in item.params:
                check_name(p.name, p.span.line, p.span.col, "fn parameter")
                walk_type(p.type_ann)
            walk_type(item.return_type)
            for r in item.requires:
                walk_expr(r)
            for e in item.ensures:
                walk_expr(e)
            if item.decreases is not None:
                walk_expr(item.decreases)
            if item.body is not None:
                for st in item.body:
                    walk_stmt(st)

    return violations


# ---------------------------------------------------------------------------
# 2. Canonical Contract AST Serialization & SHA-256 Hashing
# ---------------------------------------------------------------------------


def _canon_type(t: TypeNode) -> dict[str, Any]:
    if isinstance(t, PrimitiveType):
        return {"node": "PrimitiveType", "name": t.name}
    if isinstance(t, ArrayType):
        return {"node": "ArrayType", "elem": _canon_type(t.elem)}
    if isinstance(t, MapType):
        return {"node": "MapType", "key": _canon_type(t.key), "val": _canon_type(t.val)}
    if isinstance(t, StructType):
        return {"node": "StructType", "name": t.name}
    raise TypeError(f"Unsupported type node: {t!r}")


def _canon_expr(e: Expr) -> dict[str, Any]:
    if isinstance(e, IntLit):
        return {"node": "IntLit", "value": e.value}
    if isinstance(e, BoolLit):
        return {"node": "BoolLit", "value": e.value}
    if isinstance(e, VarExpr):
        return {"node": "VarExpr", "name": e.name}
    if isinstance(e, UnaryOp):
        return {"node": "UnaryOp", "op": e.op, "operand": _canon_expr(e.operand)}
    if isinstance(e, BinOp):
        return {
            "node": "BinOp",
            "op": e.op,
            "left": _canon_expr(e.left),
            "right": _canon_expr(e.right),
        }
    if isinstance(e, CallExpr):
        return {"node": "CallExpr", "callee": e.callee, "args": [_canon_expr(a) for a in e.args]}
    if isinstance(e, IndexExpr):
        return {"node": "IndexExpr", "target": _canon_expr(e.target), "index": _canon_expr(e.index)}
    if isinstance(e, FieldExpr):
        return {"node": "FieldExpr", "target": _canon_expr(e.target), "field": e.field}
    if isinstance(e, StructLit):
        return {
            "node": "StructLit",
            "struct_name": e.struct_name,
            "fields": [[fname, _canon_expr(fval)] for fname, fval in e.fields],
        }
    if isinstance(e, ArrayLit):
        return {"node": "ArrayLit", "elements": [_canon_expr(el) for el in e.elements]}
    if isinstance(e, OldExpr):
        return {"node": "OldExpr", "expr": _canon_expr(e.expr)}
    if isinstance(e, CastExpr):
        return {"node": "CastExpr", "expr": _canon_expr(e.expr), "target_type": _canon_type(e.target_type)}
    if isinstance(e, QuantifierExpr):
        return {
            "node": "QuantifierExpr",
            "kind": e.kind,
            "binders": [[bname, _canon_type(btype)] for bname, btype in e.binders],
            "body": _canon_expr(e.body),
        }
    if isinstance(e, IfExpr):
        return {
            "node": "IfExpr",
            "cond": _canon_expr(e.cond),
            "then_expr": _canon_expr(e.then_expr),
            "else_expr": _canon_expr(e.else_expr),
        }
    if isinstance(e, EnumLit):
        return {"node": "EnumLit", "enum_name": e.enum_name, "variant": e.variant}
    if isinstance(e, MatchExpr):
        return {
            "node": "MatchExpr",
            "scrutinee": _canon_expr(e.scrutinee),
            "arms": [
                {"pattern": list(arm.pattern) if arm.pattern is not None else None, "body": _canon_expr(arm.body)}
                for arm in e.arms
            ],
        }
    if isinstance(e, MapLit):
        return {"node": "MapLit", "entries": [[_canon_expr(k), _canon_expr(v)] for k, v in e.entries]}
    if isinstance(e, ForbiddenExpr):
        return {"node": "ForbiddenExpr", "keyword": e.keyword}
    raise TypeError(f"Unsupported expr node: {e!r}")


def _canon_param(p: Param) -> dict[str, Any]:
    return {"name": p.name, "mutable": p.mutable, "type": _canon_type(p.type_ann)}


def _canon_struct(s: StructDecl) -> dict[str, Any]:
    return {
        "node": "StructDecl",
        "name": s.name,
        "fields": [{"name": f.name, "type": _canon_type(f.type_ann)} for f in s.fields],
    }


def _canon_spec_fn(sfn: SpecFnDecl) -> dict[str, Any]:
    out: dict[str, Any] = {
        "node": "SpecFnDecl",
        "name": sfn.name,
        "params": [_canon_param(p) for p in sfn.params],
        "return_type": _canon_type(sfn.return_type),
        "requires": [_canon_expr(r) for r in sfn.requires],
        "ensures": [_canon_expr(e) for e in sfn.ensures],
        "body": _canon_expr(sfn.body),
    }
    if sfn.decreases is not None:
        out["decreases"] = _canon_expr(sfn.decreases)
    return out


def _canon_enum(e: EnumDecl) -> dict[str, Any]:
    return {
        "node": "EnumDecl",
        "name": e.name,
        "variants": list(e.variants),
    }


def _canon_fn_contract(fn: FnDecl) -> dict[str, Any]:
    out: dict[str, Any] = {
        "node": "FnContract",
        "name": fn.name,
        "params": [_canon_param(p) for p in fn.params],
        "return_type": _canon_type(fn.return_type),
        "requires": [_canon_expr(r) for r in fn.requires],
        "ensures": [_canon_expr(e) for e in fn.ensures],
    }
    if fn.decreases is not None:
        out["decreases"] = _canon_expr(fn.decreases)
    return out


def canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def sha256_canonical(obj: Any) -> str:
    return hashlib.sha256(canonical_json(obj).encode("utf-8")).hexdigest()


def extract_contract_surface(program: Program) -> tuple[dict[str, Any], list[AnticheatViolation]]:
    """Extract canonical structs, enums (if any), spec_fns, and fn contracts, detecting duplicates."""
    structs: dict[str, dict[str, Any]] = {}
    enums: dict[str, dict[str, Any]] = {}
    spec_fns: dict[str, dict[str, Any]] = {}
    fns: dict[str, dict[str, Any]] = {}
    violations: list[AnticheatViolation] = []

    for item in program.items:
        if isinstance(item, StructDecl):
            if item.name in structs or item.name in enums:
                violations.append(
                    AnticheatViolation(
                        rule="DUPLICATE_DECLARATION",
                        message=f"Duplicate type '{item.name}'",
                        line=item.span.line,
                        col=item.span.col,
                        item=f"struct {item.name}",
                    )
                )
            else:
                structs[item.name] = _canon_struct(item)
        elif isinstance(item, EnumDecl):
            if item.name in enums or item.name in structs:
                violations.append(
                    AnticheatViolation(
                        rule="DUPLICATE_DECLARATION",
                        message=f"Duplicate type '{item.name}'",
                        line=item.span.line,
                        col=item.span.col,
                        item=f"enum {item.name}",
                    )
                )
            else:
                enums[item.name] = _canon_enum(item)
        elif isinstance(item, SpecFnDecl):
            if item.name in spec_fns or item.name in fns:
                violations.append(
                    AnticheatViolation(
                        rule="DUPLICATE_DECLARATION",
                        message=f"Duplicate function '{item.name}'",
                        line=item.span.line,
                        col=item.span.col,
                        item=f"spec fn {item.name}",
                    )
                )
            else:
                spec_fns[item.name] = _canon_spec_fn(item)
        elif isinstance(item, FnDecl):
            if item.name in fns or item.name in spec_fns:
                violations.append(
                    AnticheatViolation(
                        rule="DUPLICATE_DECLARATION",
                        message=f"Duplicate function '{item.name}'",
                        line=item.span.line,
                        col=item.span.col,
                        item=f"fn {item.name}",
                    )
                )
            else:
                fns[item.name] = _canon_fn_contract(item)

    surface: dict[str, Any] = {
        "structs": {k: structs[k] for k in sorted(structs)},
        "spec_fns": {k: spec_fns[k] for k in sorted(spec_fns)},
        "fns": {k: fns[k] for k in sorted(fns)},
    }
    if enums:
        surface["enums"] = {k: enums[k] for k in sorted(enums)}
    return surface, violations


def build_lock_data(program: Program, spec_file_name: str) -> dict[str, Any]:
    surface, dup_violations = extract_contract_surface(program)
    if dup_violations:
        raise ValueError("; ".join(v.message for v in dup_violations))

    items_block: dict[str, dict[str, Any]] = {
        "structs": {
            name: {"sha256": sha256_canonical(canon), "canonical": canon}
            for name, canon in surface["structs"].items()
        },
        "spec_fns": {
            name: {"sha256": sha256_canonical(canon), "canonical": canon}
            for name, canon in surface["spec_fns"].items()
        },
        "fns": {
            name: {"sha256": sha256_canonical(canon), "canonical": canon}
            for name, canon in surface["fns"].items()
        },
    }
    if "enums" in surface:
        items_block["enums"] = {
            name: {"sha256": sha256_canonical(canon), "canonical": canon}
            for name, canon in surface["enums"].items()
        }
    return {
        "schema_version": LOCK_SCHEMA_VERSION,
        "spec_file": spec_file_name,
        "contract_sha256": sha256_canonical(surface),
        "items": items_block,
    }


def default_lock_path(spec_path: Path) -> Path:
    name = spec_path.name
    if name.endswith(".zeta.spec"):
        stem = name[: -len(".zeta.spec")]
    elif name.endswith(".zeta"):
        stem = name[: -len(".zeta")]
    else:
        stem = spec_path.stem
    return spec_path.with_name(f"{stem}.zeta.lock.json")


def lock_spec_file(
    spec_path: Path,
    out_path: Optional[Path] = None,
    *,
    before_write: Optional[Callable[[Program, str], dict[str, Any]]] = None,
) -> tuple[Path, dict[str, Any]]:
    """Write the lockfile. `before_write(program, text)` may veto it by raising ValueError, or add top-level entries."""
    text = read_source(spec_path)
    program = parse_source(text, source_path=str(spec_path))
    forbidden = check_forbidden(program)
    if forbidden:
        msgs = "; ".join(f"{v.line}:{v.col}: {v.message}" for v in forbidden)
        raise ValueError(f"Spec contains forbidden construct(s): {msgs}")
    typecheck_program(program)
    if not any(isinstance(item, FnDecl) for item in program.items):
        raise ValueError("Spec declares no fn, so there is no contract to lock")
    lock_data = build_lock_data(program, spec_path.name)
    target = out_path if out_path is not None else default_lock_path(spec_path)
    if target.exists() and target.resolve() == spec_path.resolve():
        raise ValueError("Refusing to overwrite the spec with its own lockfile")
    if before_write is not None:
        lock_data = {**before_write(program, text), **lock_data}
        if error := _validate_lock_structure(lock_data):
            raise ValueError(error)
    target.write_text(json.dumps(lock_data, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    return target, lock_data


# ---------------------------------------------------------------------------
# 3. Monitor: Verify spec <-> lock <-> impl Contract Integrity & Anticheat
# ---------------------------------------------------------------------------


def _validate_lock_structure(lock_data: Any) -> Optional[str]:
    if not isinstance(lock_data, dict):
        return "Lockfile root must be a JSON object"
    if lock_data.get("schema_version") != LOCK_SCHEMA_VERSION:
        return f"Unsupported lockfile schema_version: {lock_data.get('schema_version')!r}"
    if not isinstance(lock_data.get("contract_sha256"), str):
        return "Lockfile missing string 'contract_sha256'"
    items = lock_data.get("items")
    if not isinstance(items, dict):
        return "Lockfile missing 'items' object"
    sections = ("structs", "spec_fns", "fns") + (("enums",) if "enums" in items else ())
    for section in sections:
        sec = items.get(section)
        if not isinstance(sec, dict):
            return f"Lockfile missing 'items.{section}'"
        for name, entry in sec.items():
            if not isinstance(entry, dict) or not isinstance(entry.get("sha256"), str) or "canonical" not in entry:
                return f"Malformed lockfile entry in {section}.{name}"
            if sha256_canonical(entry["canonical"]) != entry["sha256"]:
                return f"Lockfile tampered: item hash mismatch for {section}.{name}"
    reconstructed_surface = {
        section: {name: entry["canonical"] for name, entry in sorted(items[section].items())}
        for section in sections
    }
    if sha256_canonical(reconstructed_surface) != lock_data["contract_sha256"]:
        return "Lockfile tampered: top-level contract_sha256 does not match items"
    if "golden_cases" in lock_data:  # written by `zeta lock --cases`
        entry = lock_data["golden_cases"]
        if (not isinstance(entry, dict) or entry.keys() != {"count", "sha256"} or type(entry["count"]) is not int
                or entry["count"] < 1 or not isinstance(entry["sha256"], str) or not re.fullmatch("[0-9a-f]{64}", entry["sha256"])):
            return "Malformed lockfile entry 'golden_cases'"
    if "review" in lock_data:  # written by `zeta lock --review`
        from zeta.review import valid_lock_entry

        if not valid_lock_entry(lock_data["review"]):
            return "Malformed lockfile entry 'review'"
    return None


def _unique_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate lockfile key {key!r}")
        result[key] = value
    return result


def monitor_files(
    spec_path: Path, lock_path: Path, impl_path: Path, cases: Optional[GoldenCases] = None, review: Optional[ReviewRequest] = None
) -> MonitorReport:
    violations: list[AnticheatViolation] = []
    checked_items: list[str] = []
    sources: dict[str, str] = {}

    # 1. Read and validate lockfile
    if not lock_path.exists():
        violations.append(AnticheatViolation(rule="LOCK_MISSING", message=f"Lockfile not found: {lock_path}"))
        return MonitorReport(passed=False, violations=violations)
    try:
        sources["lock"] = lock_path.read_text(encoding="utf-8")
        lock_data = json.loads(sources["lock"], object_pairs_hook=_unique_keys)
    except Exception as exc:
        violations.append(AnticheatViolation(rule="LOCK_INVALID", message=f"Failed to parse lockfile JSON: {exc}"))
        return MonitorReport(passed=False, violations=violations)

    lock_err = _validate_lock_structure(lock_data)
    if lock_err is not None:
        violations.append(AnticheatViolation(rule="LOCK_TAMPERED", message=lock_err))
        return MonitorReport(passed=False, lock_sha256=lock_data.get("contract_sha256") if isinstance(lock_data, dict) else None, violations=violations)

    lock_sha: str = lock_data["contract_sha256"]
    golden = lock_data.get("golden_cases")
    if cases is not None and golden is None:
        violations.append(AnticheatViolation(rule="CASES_NOT_LOCKED", message="The lockfile records no golden cases; run zeta lock --cases first"))
    elif cases is not None and cases.lock_entry() != golden:
        difference = (f"expected {golden['count']} case(s), got {len(cases.cases)}" if len(cases.cases) != golden["count"]
                      else "same number of cases, different content")
        violations.append(AnticheatViolation(
            rule="CASES_LOCK_MISMATCH", message=f"Golden cases do not match the lockfile: {difference} (case file or lockfile was modified)",
            expected_sha256=golden["sha256"], actual_sha256=cases.sha256))
    reviewed = lock_data.get("review")
    if review is not None:
        from zeta.review import compare_with_lock

        violations += [AnticheatViolation(rule=rule, message=message) for rule, message in compare_with_lock(review, reviewed)]

    # 2. Parse spec
    if not spec_path.exists():
        violations.append(AnticheatViolation(rule="SPEC_MISSING", message=f"Spec file not found: {spec_path}"))
        return MonitorReport(passed=False, lock_sha256=lock_sha, violations=violations)
    try:
        sources["spec"] = read_source(spec_path)
        spec_prog = parse_source(sources["spec"], source_path=str(spec_path))
    except (LexError, ParseError) as exc:
        violations.append(AnticheatViolation(rule="SPEC_PARSE_ERROR", message=str(exc), line=exc.line, col=exc.col))
        return MonitorReport(passed=False, lock_sha256=lock_sha, violations=violations)

    spec_forbidden = check_forbidden(spec_prog)
    violations.extend(spec_forbidden)
    spec_surface, spec_dups = extract_contract_surface(spec_prog)
    violations.extend(spec_dups)
    spec_sha = sha256_canonical(spec_surface)

    if not spec_surface["fns"]:
        # An empty contract matches every implementation.
        violations.append(AnticheatViolation(rule="EMPTY_CONTRACT", message="Spec declares no fn, so it constrains nothing"))

    if spec_sha != lock_sha:
        violations.append(
            AnticheatViolation(
                rule="SPEC_LOCK_MISMATCH",
                message="Spec contract AST SHA-256 does not match lockfile (spec or lockfile was modified)",
                expected_sha256=lock_sha,
                actual_sha256=spec_sha,
            )
        )

    # 3. Parse impl
    if not impl_path.exists():
        violations.append(AnticheatViolation(rule="IMPL_MISSING", message=f"Implementation file not found: {impl_path}"))
        return MonitorReport(passed=False, spec_sha256=spec_sha, lock_sha256=lock_sha, violations=violations)
    try:
        sources["impl"] = read_source(impl_path)
        impl_prog = parse_source(sources["impl"], source_path=str(impl_path))
    except (LexError, ParseError) as exc:
        violations.append(AnticheatViolation(rule="IMPL_PARSE_ERROR", message=str(exc), line=exc.line, col=exc.col))
        return MonitorReport(passed=False, spec_sha256=spec_sha, lock_sha256=lock_sha, violations=violations)

    impl_forbidden = check_forbidden(impl_prog)
    violations.extend(impl_forbidden)

    impl_surface, impl_dups = extract_contract_surface(impl_prog)
    violations.extend(impl_dups)

    # 4. Compare every spec item against impl (restricted to spec's declared contract items)
    impl_fn_map: dict[str, FnDecl] = {item.name: item for item in impl_prog.items if isinstance(item, FnDecl)}

    projected_impl_surface: dict[str, dict[str, Any]] = {"structs": {}, "spec_fns": {}, "fns": {}}
    section_pairs: list[tuple[str, str]] = [("structs", "struct"), ("spec_fns", "spec fn"), ("fns", "fn")]
    if "enums" in spec_surface:
        projected_impl_surface["enums"] = {}
        section_pairs.insert(1, ("enums", "enum"))

    for section, label in section_pairs:
        impl_sec = impl_surface.get(section, {})
        for name, expected_canon in spec_surface[section].items():
            item_label = f"{label} {name}"
            checked_items.append(item_label)
            expected_hash = sha256_canonical(expected_canon)
            if name not in impl_sec:
                violations.append(
                    AnticheatViolation(
                        rule="MISSING_CONTRACT_ITEM",
                        message=f"Implementation is missing required {item_label} declared in spec",
                        item=item_label,
                        expected_sha256=expected_hash,
                    )
                )
                continue
            actual_canon = impl_sec[name]
            projected_impl_surface[section][name] = actual_canon
            actual_hash = sha256_canonical(actual_canon)
            if actual_hash != expected_hash:
                violations.append(
                    AnticheatViolation(
                        rule="CONTRACT_MISMATCH",
                        message=f"Contract AST mismatch in {item_label}: implementation contract differs from locked spec",
                        item=item_label,
                        expected_sha256=expected_hash,
                        actual_sha256=actual_hash,
                    )
                )
            if section == "fns":
                fn_node = impl_fn_map.get(name)
                if fn_node is not None and fn_node.body is None:
                    violations.append(
                        AnticheatViolation(
                            rule="MISSING_IMPLEMENTATION",
                            message=f"Function '{name}' has no implementation body (only spec declaration ';')",
                            line=fn_node.span.line,
                            col=fn_node.span.col,
                            item=item_label,
                        )
                    )

    # 4b. Reject any body-less helper fn in impl (prevents axiom injection via unimplemented helper fn)
    for fn_name, fn_node in impl_fn_map.items():
        if fn_node.body is None and fn_name not in spec_surface["fns"]:
            violations.append(
                AnticheatViolation(
                    rule="UNIMPLEMENTED_HELPER_FN",
                    message=f"Helper function '{fn_name}' in implementation has no body (axiom injection forbidden)",
                    line=fn_node.span.line,
                    col=fn_node.span.col,
                    item=f"fn {fn_name}",
                )
            )

    impl_contract_sha = sha256_canonical(projected_impl_surface)
    if impl_contract_sha != lock_sha and not any(v.rule in ("CONTRACT_MISMATCH", "MISSING_CONTRACT_ITEM", "SPEC_LOCK_MISMATCH") for v in violations):
        violations.append(
            AnticheatViolation(
                rule="CONTRACT_HASH_MISMATCH",
                message="Overall projected implementation contract SHA-256 does not match lockfile",
                expected_sha256=lock_sha,
                actual_sha256=impl_contract_sha,
            )
        )

    # 5. Static typecheck on spec and impl (if no forbidden constructs already broke typing)
    if not spec_forbidden:
        try:
            typecheck_program(spec_prog)
        except TypeCheckError as exc:
            for err in exc.errors:
                violations.append(
                    AnticheatViolation(
                        rule="SPEC_TYPE_ERROR",
                        message=err.message,
                        line=err.line,
                        col=err.col,
                    )
                )

    if not impl_forbidden:
        try:
            typecheck_program(impl_prog)
        except TypeCheckError as exc:
            for err in exc.errors:
                violations.append(
                    AnticheatViolation(
                        rule="IMPL_TYPE_ERROR",
                        message=err.message,
                        line=err.line,
                        col=err.col,
                    )
                )

    return MonitorReport(
        passed=len(violations) == 0,
        spec_sha256=spec_sha,
        lock_sha256=lock_sha,
        impl_contract_sha256=impl_contract_sha,
        violations=violations,
        checked_items=checked_items,
        implementation=impl_prog,
        specification=spec_prog,
        sources=sources,
        golden_cases=None if golden is None else {**golden, "compared_with_file": cases is not None},
        review=None if reviewed is None else {**reviewed, "compared_with_file": review is not None},
    )
