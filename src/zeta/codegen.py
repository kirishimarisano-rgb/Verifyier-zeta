"""Verified-only target code generator for Python 3.12 and Rust.

SECURITY INVARIANT:
Code emission is strictly gated behind BOTH `monitor_files` (AST anticheat + lock
integrity + exact contract match + typecheck) AND `verify_program` (Z3 formal proof).
There is intentionally NO flag or backdoor to bypass verification.
"""

from __future__ import annotations

import hashlib
import keyword
import os
import shutil
import subprocess
import tempfile
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from typing import TYPE_CHECKING, Any, Iterator, Optional

from zeta import artifacts
from zeta.anticheat import MonitorReport, monitor_files
from zeta.ast_nodes import (
    BUILTIN_CALLS,
    INT_BOUNDS,
    UNSIGNED_FIXED_INT_TYPES,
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
    PrimitiveType,
    Program,
    ReturnStmt,
    Stmt,
    StructDecl,
    StructLit,
    StructType,
    TypeNode,
    UnaryOp,
    VarExpr,
    WhileStmt,
    expressions_in,
    types_equal,
)
from zeta.typecheck import typecheck_program
from zeta.verifier import VerificationReport, verify_program

if TYPE_CHECKING:
    from zeta.plugins import PluginConfig, PluginSession


@dataclass
class BuildReport:
    passed: bool
    target: str
    out_file: Optional[str] = None
    contract_sha256: Optional[str] = None
    monitor_report: Optional[MonitorReport] = None
    verify_report: Optional[VerificationReport] = None
    compile_checked: bool = False
    compile_check_passed: Optional[bool] = None
    compile_check_stderr: Optional[str] = None
    errors: list[dict[str, Any]] = field(default_factory=list)
    # Only set when plugins were requested, so a plain build reports exactly what it always did.
    plugins: Optional[list[dict[str, Any]]] = None
    receipt_files: list[str] = field(default_factory=list)
    extra_files: list[str] = field(default_factory=list)
    wasm32_compiled: Optional[bool] = None
    wasm_exports: Optional[dict[str, str]] = None  # entry points by function

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": "PASS" if self.passed else "FAIL",
            "target": self.target,
            "out_file": self.out_file,
            "contract_sha256": self.contract_sha256,
            "compile_checked": self.compile_checked,
            "compile_check_passed": self.compile_check_passed,
            "compile_check_stderr": self.compile_check_stderr,
            "monitor": self.monitor_report.to_dict() if self.monitor_report else None,
            "verify": self.verify_report.to_dict() if self.verify_report else None,
            "errors": self.errors,
            **({"plugins": self.plugins, "receipt_files": self.receipt_files} if self.plugins is not None else {}),
            **({"extra_files": self.extra_files} if self.extra_files else {}),
            **({"wasm32_compiled": self.wasm32_compiled} if self.wasm32_compiled is not None else {}),
            **({"wasm_exports": self.wasm_exports} if self.wasm_exports is not None else {}),
        }


def _is_void(t: TypeNode) -> bool:
    return isinstance(t, PrimitiveType) and t.name == "void"


def takes_no_memory(t: TypeNode, structs: dict[str, StructDecl]) -> bool:
    """Rust lets a Vec of such values be longer than 2^63, because it needs no memory. No other Vec can be."""
    return isinstance(t, StructType) and t.name in structs and all(takes_no_memory(f.type_ann, structs) for f in structs[t.name].fields)


def _is_non_copy_rust(t: TypeNode, enums: Optional[dict[str, EnumDecl]] = None) -> bool:
    if isinstance(t, (ArrayType, MapType)):
        return True
    if isinstance(t, StructType):
        return enums is None or t.name not in enums
    return False


# ---------------------------------------------------------------------------
# Python 3.12 Code Generator
# ---------------------------------------------------------------------------


# Module-level names the generated Python relies on; user declarations must never rebind them.
_PY_RUNTIME_NAMES: frozenset[str] = frozenset(
    {
        "copy", "dataclass", "Enum", "abs", "list", "dict", "isinstance", "vars", "TypeError", "property",
        "int", "len", "bool", "object", "annotations",
    }
)


def _is_fresh_value(expr: Expr) -> bool:
    """True when the emitted expression builds a new object nobody else can reference."""
    return isinstance(expr, (StructLit, ArrayLit, MapLit, EnumLit)) or (
        isinstance(expr, CallExpr) and expr.callee not in BUILTIN_CALLS
    )


def _taken_out(stmt: AssignStmt) -> Optional[Expr]:
    """The key, if the statement is `m = remove(m, key)`: then the entry can leave the map and nothing has to be copied.

    The type checker allows no call that changes something inside another expression, so the key cannot change `m`."""
    value, target = stmt.value, stmt.target
    if isinstance(value, CallExpr) and value.callee == "remove" and isinstance(target, VarExpr):
        whole, key = value.args
        if isinstance(whole, VarExpr) and whole.name == target.name:
            return key
    return None


def _executed(stmt: Stmt) -> list[Any]:
    """The expressions and blocks of a statement that are there at run time. Proofs are not."""
    if isinstance(stmt, AssertStmt):
        return []
    if isinstance(stmt, WhileStmt):
        return [stmt.cond, *stmt.body]
    return [v for v in vars(stmt).values() if isinstance(v, (Expr, list))]


def _mentions(parts: list[Any]) -> Counter[str]:
    """How often the code names each variable."""
    found: Counter[str] = Counter()
    for part in parts:
        if isinstance(part, list):
            found += _mentions(part)
        elif isinstance(part, Stmt):
            found += _mentions(_executed(part))
        else:
            found.update(e.name for e in expressions_in([part]) if isinstance(e, VarExpr))
    return found


def _declared(stmts: list[Stmt]) -> Iterator[LetStmt]:
    for s in stmts:
        if isinstance(s, LetStmt):
            yield s
        elif isinstance(s, WhileStmt):
            yield from _declared(s.body)
        elif isinstance(s, IfStmt):
            yield from _declared([*s.then_block, *(s.else_block or [])])


def last_uses(stmts: list[Stmt], owned: set[str], later: frozenset[str] = frozenset()) -> set[int]:
    """ids of the variables, and of fields of them, that nothing names afterwards. Rust can move these instead of copying them.

    `owned` are the variables that belong to the function and whose names mean one thing in all of it, `later` is named after `stmts`.
    Whatever this gets wrong, rustc refuses; it cannot change what the code does."""
    found: set[int] = set()
    for s in reversed(stmts):
        if isinstance(s, IfStmt):
            found |= last_uses(s.then_block, owned, later) | last_uses(s.else_block or [], owned, later)
        elif isinstance(s, WhileStmt):  # what is declared outside is needed again in the next round
            found |= last_uses(s.body, owned, later | (_mentions([s]).keys() - {d.name for d in _declared(s.body)}))
        else:
            replaced = {s.target.name} if isinstance(s, AssignStmt) and isinstance(s.target, VarExpr) else set()  # it gets a new value
            parts = [s.value] if isinstance(s, AssignStmt) and replaced else _executed(s)
            later = frozenset() if isinstance(s, ReturnStmt) else later - replaced
            times = _mentions(parts)
            free = {n for n in owned if times[n] == 1 and n not in later}
            for e in expressions_in(parts):
                root = e
                while isinstance(root, FieldExpr):
                    root = root.target
                if isinstance(root, VarExpr) and root.name in free:
                    found.add(id(e))
            later |= times.keys()
            continue
        later |= _mentions([s]).keys()
    return found


def _accept_owned_argument(fn: FnDecl, t: TypeNode, enums: Optional[dict[str, EnumDecl]] = None) -> bool:
    # Preserve the external aggregate-in/aggregate-out convenience API.
    # Zeta callers always supply references, independently of the return type.
    return _is_non_copy_rust(t, enums) and types_equal(t, fn.return_type)


class PythonCodegen:
    def __init__(self, program: Program, contract_sha256: str, source_name: str) -> None:
        self.program = program
        self.contract_sha256 = contract_sha256
        self.source_name = source_name
        self.structs: dict[str, StructDecl] = {
            it.name: it for it in program.items if isinstance(it, StructDecl)
        }
        self.enums: dict[str, EnumDecl] = {
            it.name: it for it in program.items if isinstance(it, EnumDecl)
        }
        self.fns: dict[str, FnDecl] = {
            it.name: it for it in program.items if isinstance(it, FnDecl) and it.body is not None
        }
        self.lines: list[str] = []

    def _is_scalar(self, t: Optional[TypeNode]) -> bool:
        return isinstance(t, PrimitiveType) or (isinstance(t, StructType) and t.name in self.enums)

    @staticmethod
    def _py_ident(name: str) -> str:
        if keyword.iskeyword(name):
            return name + "_"
        if (name.endswith("_") and keyword.iskeyword(name[:-1])) or name.startswith(("_zeta_", "__")) or name in _PY_RUNTIME_NAMES:
            return "_zeta_user_" + name
        return name

    # Zeta keeps functions, structs and variables in separate namespaces; Python has only one.
    # The public function name wins, then the struct/enum, and variables yield to both.

    def _py_struct(self, name: str) -> str:
        return f"_zeta_struct_{name}" if name in self.fns else self._py_ident(name)

    def _py_variant(self, enum: str, variant: str) -> str:
        return f"{self._py_struct(enum)}.{self._py_member(variant)}"

    def _py_member(self, variant: str) -> str:
        """The name of an enum member. Python's Enum keeps `mro` and everything between single underscores for itself."""
        name = self._py_ident(variant)
        return f"_zeta_user_{variant}_zeta" if name == "mro" or (name[0] == name[-1] == "_") else name

    def _py_param(self, name: str) -> str:
        return f"_zeta_var_{name}" if name in self.fns or name in self.structs or name in self.enums else self._py_ident(name)

    def _emit_owned(self, expr: Expr, t: Optional[TypeNode]) -> str:
        """Emit a value the receiver may keep and mutate. Scalars and fresh objects need no copy."""
        code = self._emit_expr(expr)
        if self._is_scalar(t) or _is_fresh_value(expr):
            return code
        return f"copy.deepcopy({code})"

    def generate(self) -> str:
        imports = [
            "from __future__ import annotations",
            "import copy",
            "from dataclasses import dataclass",
        ]
        if self.enums:
            imports.append("from enum import Enum")
        self.lines = [
            f'"""Generated by Verifyier-zeta v0.4 (VERIFIED).',
            f"Source (UTF-8 hex): {self.source_name.encode().hex()}",
            f"Contract SHA-256: {self.contract_sha256}",
            '"""',
            *imports,
            "",
            "",
            "class _zeta_ref:",
            "    def __init__(self, value, borrowed=False):",
            "        self._value = value",
            "        self._borrowed = borrowed",
            "",
            "    @property",
            "    def value(self):",
            "        return self._value",
            "",
            "    @value.setter",
            "    def value(self, new):",
            "        if not self._borrowed:",
            "            self._value = new",
            "        elif isinstance(self._value, list):",
            "            self._value[:] = new",
            "        elif isinstance(self._value, dict):",
            "            self._value.clear()",
            "            self._value.update(new)",
            "        else:",
            "            self._value.__dict__.update(vars(new))",
            "",
            "",
            "def _zeta_tdiv(a: int, b: int) -> int:",
            "    q = abs(a) // abs(b)",
            "    return -q if (a < 0) ^ (b < 0) else q",
            "",
            "",
            "def _zeta_trem(a: int, b: int) -> int:",
            "    return a - b * _zeta_tdiv(a, b)",
            "",
        ]

        for item in self.program.items:
            if isinstance(item, EnumDecl):
                self._emit_enum(item)
            elif isinstance(item, StructDecl):
                self._emit_struct(item)
            elif isinstance(item, FnDecl) and item.body is not None:
                self._emit_fn(item)

        return "\n".join(self.lines).rstrip() + "\n"

    def _py_type(self, t: TypeNode) -> str:
        if isinstance(t, PrimitiveType):
            if t.name == "bool":
                return "bool"
            if t.name == "void":
                return "None"
            return "int"
        if isinstance(t, ArrayType):
            return f"list[{self._py_type(t.elem)}]"
        if isinstance(t, MapType):
            return f"dict[{self._py_type(t.key)}, {self._py_type(t.val)}]"
        if isinstance(t, StructType):
            return self._py_struct(t.name)
        return "object"

    def _emit_enum(self, e: EnumDecl) -> None:
        self.lines.append(f"class {self._py_struct(e.name)}(Enum):")
        for idx, v in enumerate(e.variants):
            self.lines.append(f"    {self._py_member(v)} = {idx}")
        self.lines.append("")

    def _emit_struct(self, s: StructDecl) -> None:
        self.lines.append("@dataclass")
        self.lines.append(f"class {self._py_struct(s.name)}:")
        if not s.fields:
            self.lines.append("    pass")
        else:
            for f in s.fields:
                self.lines.append(f"    {self._py_ident(f.name)}: {self._py_type(f.type_ann)}")
        self.lines.append("")

    def _emit_fn(self, fn: FnDecl) -> None:
        assert fn.body is not None
        params_str = ", ".join(f"{self._py_param(p.name)}: {self._py_type(p.type_ann)}" for p in fn.params)
        ret_str = self._py_type(fn.return_type)
        self.lines.append(f"def {self._py_ident(fn.name)}({params_str}) -> {ret_str}:")
        self._bindings = {}
        self._serial = 0
        self._return_type = fn.return_type
        if any(p.mutable for p in fn.params):
            # Snapshot by-value aggregates first: a caller may pass the same object as a mut argument.
            for p in fn.params:
                if not p.mutable and not self._is_scalar(p.type_ann):
                    name = self._py_param(p.name)
                    self.lines.append(f"    {name} = copy.deepcopy({name})")
        for p in fn.params:
            name = self._py_param(p.name)
            if p.mutable:
                self.lines.append(f"    if not isinstance({name}, _zeta_ref):")
                if self._is_scalar(p.type_ann):
                    self.lines.append("        raise TypeError('mutable scalar requires _zeta_ref')")
                elif _accept_owned_argument(fn, p.type_ann, self.enums):
                    self.lines.append(f"        {name} = _zeta_ref(copy.deepcopy({name}))")
                else:
                    self.lines.append(f"        {name} = _zeta_ref({name}, borrowed=True)")
                self._bindings[p.name] = name
        if not fn.body:
            self.lines.append("    pass")
        else:
            emitted_any = False
            for st in fn.body:
                if self._emit_stmt(st, indent=1):
                    emitted_any = True
            if not emitted_any:
                self.lines.append("    pass")
        self.lines.append("")

    def _emit_stmt(self, stmt: Stmt, indent: int) -> bool:
        pad = "    " * indent
        if isinstance(stmt, AssertStmt):
            # Ghost assertion proved statically by Z3; erased at runtime
            return False
        if isinstance(stmt, LetStmt):
            value = self._emit_owned(stmt.value, stmt.inferred_type)
            self._serial += 1
            name = f"_zeta_local_{self._serial}"
            self._bindings[stmt.name] = name
            self.lines.append(f"{pad}{name} = _zeta_ref({value})")
            return True
        if isinstance(stmt, AssignStmt):
            key = _taken_out(stmt)
            if key is not None:
                self.lines.append(f"{pad}{self._emit_expr(stmt.target)}.pop({self._emit_expr(key)}, None)")
                return True
            target_type = getattr(stmt.target, "inferred_type", None)
            self.lines.append(f"{pad}{self._emit_expr(stmt.target)} = {self._emit_owned(stmt.value, target_type)}")
            return True
        if isinstance(stmt, IfStmt):
            keyword_ = "if"
            while True:
                self.lines.append(f"{pad}{keyword_} {self._emit_expr(stmt.cond)}:")
                self._emit_suite(stmt.then_block, indent + 1)
                rest = stmt.else_block
                if rest is None or len(rest) != 1 or not isinstance(rest[0], IfStmt):
                    break
                stmt, keyword_ = rest[0], "elif"
            if rest is not None:
                self.lines.append(f"{pad}else:")
                self._emit_suite(rest, indent + 1)
            return True
        if isinstance(stmt, WhileStmt):
            self.lines.append(f"{pad}while {self._emit_expr(stmt.cond)}:")
            self._emit_suite(stmt.body, indent + 1)
            return True
        if isinstance(stmt, ReturnStmt):
            if stmt.value is None:
                self.lines.append(f"{pad}return None")
            else:
                self.lines.append(f"{pad}return {self._emit_owned(stmt.value, self._return_type)}")
            return True
        if isinstance(stmt, ExprStmt):
            self.lines.append(f"{pad}{self._emit_expr(stmt.expr)}")
            return True
        return False

    def _emit_suite(self, stmts: list[Stmt], indent: int) -> None:
        outer = self._bindings.copy()
        emitted = [self._emit_stmt(s, indent) for s in stmts]
        self._bindings = outer
        if not any(emitted):
            self.lines.append("    " * indent + "pass")

    def _emit_expr(self, expr: Expr) -> str:
        if isinstance(expr, IntLit):
            return str(expr.value)
        if isinstance(expr, BoolLit):
            return "True" if expr.value else "False"
        if isinstance(expr, VarExpr):
            if expr.name in self._bindings:
                return self._bindings[expr.name] + ".value"
            return self._py_param(expr.name)
        if isinstance(expr, CastExpr):
            return f"int({self._emit_expr(expr.expr)})"
        if isinstance(expr, UnaryOp):
            if expr.op == "!":
                return f"(not {self._emit_expr(expr.operand)})"
            return f"(-{self._emit_expr(expr.operand)})"
        if isinstance(expr, BinOp):
            l = self._emit_expr(expr.left)
            r = self._emit_expr(expr.right)
            op = expr.op
            if op == "&&":
                return f"({l} and {r})"
            if op == "||":
                return f"({l} or {r})"
            if op == "/":
                return f"_zeta_tdiv({l}, {r})"
            if op == "%":
                return f"_zeta_trem({l}, {r})"
            return f"({l} {op} {r})"
        if isinstance(expr, IndexExpr):
            return f"{self._emit_expr(expr.target)}[{self._emit_expr(expr.index)}]"
        if isinstance(expr, FieldExpr):
            return f"{self._emit_expr(expr.target)}.{self._py_ident(expr.field)}"
        if isinstance(expr, StructLit):
            field_types = {f.name: f.type_ann for f in self.structs[expr.struct_name].fields}
            fields_str = ", ".join(
                f"{self._py_ident(fname)}={self._emit_owned(fval, field_types[fname])}" for fname, fval in expr.fields
            )
            return f"{self._py_struct(expr.struct_name)}({fields_str})"
        if isinstance(expr, ArrayLit):
            elem = expr.inferred_type.elem if isinstance(expr.inferred_type, ArrayType) else None
            return f"[{', '.join(self._emit_owned(el, elem) for el in expr.elements)}]"
        if isinstance(expr, EnumLit):
            return self._py_variant(expr.enum_name, expr.variant)
        if isinstance(expr, MapLit):
            kt = expr.inferred_type.key if isinstance(expr.inferred_type, MapType) else None
            vt = expr.inferred_type.val if isinstance(expr.inferred_type, MapType) else None
            entries = ", ".join(f"{self._emit_owned(k, kt)}: {self._emit_owned(v, vt)}" for k, v in expr.entries)
            return f"{{{entries}}}"
        if isinstance(expr, MatchExpr):
            self._serial += 1
            mvar = f"_zeta_m_{self._serial}"
            body_str = self._emit_expr(expr.arms[-1].body)
            for arm in reversed(expr.arms[:-1]):
                assert arm.pattern is not None
                body_str = f"({self._emit_expr(arm.body)} if ({mvar} == {self._py_variant(*arm.pattern)}) else {body_str})"
            return f"(lambda {mvar}: {body_str})({self._emit_expr(expr.scrutinee)})"
        if isinstance(expr, IfExpr):
            return f"({self._emit_expr(expr.then_expr)} if {self._emit_expr(expr.cond)} else {self._emit_expr(expr.else_expr)})"
        if isinstance(expr, CallExpr):
            if expr.callee == "len":
                return f"len({self._emit_expr(expr.args[0])})"
            if expr.callee == "has_key":
                return f"({self._emit_expr(expr.args[1])} in {self._emit_expr(expr.args[0])})"
            if expr.callee == "get_or":
                return f"({self._emit_expr(expr.args[0])}.get({self._emit_expr(expr.args[1])}, {self._emit_expr(expr.args[2])}))"
            if expr.callee == "remove":
                return ("(lambda _zeta_mm, _zeta_mk: {_zeta_k: _zeta_v for _zeta_k, _zeta_v in _zeta_mm.items() if _zeta_k != _zeta_mk})"
                        f"({self._emit_expr(expr.args[0])}, {self._emit_expr(expr.args[1])})")
            # By-value arguments need no copy here: callees never write to them, and callees that
            # also take a mut parameter snapshot their by-value aggregates on entry.
            args = ", ".join(
                self._bindings[a.name] if p.mutable else self._emit_expr(a)
                for a, p in zip(expr.args, self.fns[expr.callee].params)
            )
            return f"{self._py_ident(expr.callee)}({args})"
        raise TypeError(f"Unsupported expression in Python codegen: {expr!r}")


# ---------------------------------------------------------------------------
# Rust Code Generator
# ---------------------------------------------------------------------------


_RUST_STRICT_KEYWORDS: frozenset[str] = frozenset(
    {
        "as", "async", "await", "break", "const", "continue", "crate", "dyn",
        "else", "enum", "extern", "false", "fn", "for", "if", "impl", "in",
        "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return",
        "self", "Self", "static", "struct", "super", "trait", "true", "type",
        "unsafe", "use", "where", "while", "abstract", "become", "box", "do",
        "final", "macro", "override", "priv", "try", "typeof", "unsized",
        "virtual", "yield", "gen",
    }
)

# Prelude enum variants: a `let` or parameter with one of these names is a pattern, not a binding.
_RUST_PRELUDE_VARIANTS: frozenset[str] = frozenset({"None", "Some", "Ok", "Err"})

# User declarations live in the generated module, so anything resolved through the Rust prelude can be
# shadowed (`struct Vec`, `struct usize`, ...). Every std item is therefore named from the crate root.
_RS_PRIM = "::std::primitive::"
_RS_VEC = "::std::vec::Vec"
_RS_BTREEMAP = "::std::collections::BTreeMap"
_RS_USIZE = _RS_PRIM + "usize"
_RS_BORROW_MUT = "::std::borrow::BorrowMut"
_RS_CLONE = "::std::clone::Clone::clone"
_RS_DERIVES = "::std::fmt::Debug, ::std::clone::Clone, ::std::cmp::PartialEq, ::std::cmp::Eq"
_RS_ENUM_DERIVES = (
    "::std::fmt::Debug, ::std::clone::Clone, ::std::marker::Copy, "
    "::std::cmp::PartialEq, ::std::cmp::Eq, ::std::cmp::PartialOrd, ::std::cmp::Ord, ::std::hash::Hash"
)


class RustCodegen:
    def __init__(self, program: Program, contract_sha256: str, source_name: str, *, no_std: bool = False) -> None:
        self.program = program
        self.contract_sha256 = contract_sha256
        self.source_name = source_name
        self.no_std = no_std
        self.structs: dict[str, StructDecl] = {
            it.name: it for it in program.items if isinstance(it, StructDecl)
        }
        self.enums: dict[str, EnumDecl] = {
            it.name: it for it in program.items if isinstance(it, EnumDecl)
        }
        self.fns: dict[str, FnDecl] = {
            it.name: it for it in program.items if isinstance(it, FnDecl) and it.body is not None
        }
        self.lines: list[str] = []
        self._current_ref_params: set[str] = set()
        self._moved: set[int] = set()  # see last_uses()

    @staticmethod
    def _rs_ident(name: str) -> str:
        if name in {"self", "Self", "crate", "super", "_"} or name.startswith("_zeta_"):
            return "_zeta_user_" + name
        return f"r#{name}" if name in _RUST_STRICT_KEYWORDS else name

    def _rs_var(self, name: str) -> str:
        return "_zeta_user_" + name if name in _RUST_PRELUDE_VARIANTS else self._rs_ident(name)

    def generate(self) -> str:
        header = [
            f"// Generated by Verifyier-zeta v0.4 (VERIFIED).",
            f"// Source (UTF-8 hex): {self.source_name.encode().hex()}",
            f"// Contract SHA-256: {self.contract_sha256}",
            "// Mathematical int uses checked i64 operations and traps outside its range.",
        ]
        if self.no_std:
            header.append("#![no_std]")
        header += [
            "#![allow(unused, non_snake_case, non_camel_case_types, clippy::all)]",
            # Statically unreachable branches may still contain constant expressions that would trap.
            "#![allow(arithmetic_overflow, unconditional_panic)]",
            "",
        ]
        self.lines = header
        for item in self.program.items:
            if isinstance(item, EnumDecl):
                self._emit_enum(item)
            elif isinstance(item, StructDecl):
                self._emit_struct(item)
            elif isinstance(item, FnDecl) and item.body is not None:
                self._emit_fn(item)
        code = "\n".join(self.lines).rstrip() + "\n"
        return artifacts.no_std(code) if self.no_std else code

    def _rs_type(self, t: TypeNode) -> str:
        if isinstance(t, PrimitiveType):
            if t.name == "void":
                return "()"
            return _RS_PRIM + ("i64" if t.name == "int" else t.name)
        if isinstance(t, ArrayType):
            return f"{_RS_VEC}<{self._rs_type(t.elem)}>"
        if isinstance(t, MapType):
            return f"{_RS_BTREEMAP}<{self._rs_type(t.key)}, {self._rs_type(t.val)}>"
        if isinstance(t, StructType):
            return self._rs_ident(t.name)
        raise TypeError(f"Unsupported type in Rust codegen: {t!r}")

    def _emit_enum(self, e: EnumDecl) -> None:
        self.lines.append(f"#[derive({_RS_ENUM_DERIVES})]")
        self.lines.append(f"pub enum {self._rs_ident(e.name)} {{")
        for v in e.variants:
            self.lines.append(f"    {self._rs_ident(v)},")
        self.lines.append("}")
        self.lines.append("")

    def _emit_struct(self, s: StructDecl) -> None:
        self.lines.append(f"#[derive({_RS_DERIVES})]")
        self.lines.append(f"pub struct {self._rs_ident(s.name)} {{")
        for f in s.fields:
            self.lines.append(f"    pub {self._rs_ident(f.name)}: {self._rs_type(f.type_ann)},")
        self.lines.append("}")
        self.lines.append("")

    def _emit_fn(self, fn: FnDecl) -> None:
        assert fn.body is not None
        self._current_ref_params = set()
        self._moved = last_uses(fn.body, self._clear_names(fn) - {p.name for p in fn.params if p.mutable})
        param_parts: list[str] = []
        for p in fn.params:
            rt = self._rs_type(p.type_ann)
            pname = self._rs_var(p.name)
            if p.mutable:
                self._current_ref_params.add(p.name)
                if _accept_owned_argument(fn, p.type_ann, self.enums):
                    param_parts.append(f"mut {pname}: impl {_RS_BORROW_MUT}<{rt}>")
                else:
                    param_parts.append(f"{pname}: &mut {rt}")
            else:
                param_parts.append(f"{pname}: {rt}")

        ret_sig = "" if _is_void(fn.return_type) else f" -> {self._rs_type(fn.return_type)}"
        self.lines.append(f"pub fn {self._rs_ident(fn.name)}({', '.join(param_parts)}){ret_sig} {{")
        for p in fn.params:
            if p.mutable and _accept_owned_argument(fn, p.type_ann, self.enums):
                name = self._rs_var(p.name)
                rt = self._rs_type(p.type_ann)
                self.lines.append(f"    let {name}: &mut {rt} = {_RS_BORROW_MUT}::<{rt}>::borrow_mut(&mut {name});")
        for st in fn.body:
            self._emit_stmt(st, indent=1)
        self.lines.append("}")
        self.lines.append("")

    @staticmethod
    def _clear_names(fn: FnDecl) -> set[str]:
        """The names that mean the same variable everywhere in the function."""
        names = Counter([*(p.name for p in fn.params), *(s.name for s in _declared(fn.body or []))])
        return {name for name, times in names.items() if times == 1}

    def _emit_stmt(self, stmt: Stmt, indent: int) -> None:
        pad = "    " * indent
        if isinstance(stmt, AssertStmt):
            return
        if isinstance(stmt, LetStmt):
            mut_kw = "mut " if stmt.mutable else ""
            t_node = stmt.type_ann or stmt.inferred_type
            t_ann = f": {self._rs_type(t_node)}" if t_node is not None else ""
            self.lines.append(f"{pad}let {mut_kw}{self._rs_var(stmt.name)}{t_ann} = {self._emit_expr(stmt.value)};")
            return
        if isinstance(stmt, AssignStmt):
            out = _taken_out(stmt)
            if out is not None:
                self.lines.append(f"{pad}let _zeta_key = {self._emit_expr(out)};")
                self.lines.append(f"{pad}({self._emit_lvalue(stmt.target)}).remove(&_zeta_key);")
                return
            rhs = self._emit_expr(stmt.value)
            self.lines.append(f"{pad}let _zeta_rhs = {rhs};")
            if isinstance(stmt.target, IndexExpr) and isinstance(getattr(stmt.target.target, "inferred_type", None), MapType):
                self.lines.append(f"{pad}let _zeta_key = {self._emit_expr(stmt.target.index)};")
                indices: list[str] = []
                base = self._emit_lvalue(stmt.target.target, indices)
                for i, index in enumerate(indices):
                    self.lines.append(f"{pad}let _zeta_idx_{i} = {index};")
                self.lines.append(f"{pad}({base}).insert(_zeta_key, _zeta_rhs);")
                return
            indices = []
            lhs = self._emit_lvalue(stmt.target, indices)
            for i, index in enumerate(indices):
                self.lines.append(f"{pad}let _zeta_idx_{i} = {index};")
            self.lines.append(f"{pad}{lhs} = _zeta_rhs;")
            return
        if isinstance(stmt, IfStmt):
            head = "if"
            while True:
                self.lines.append(f"{pad}{head} {self._emit_expr(stmt.cond)} {{")
                for s in stmt.then_block:
                    self._emit_stmt(s, indent + 1)
                rest = stmt.else_block
                if rest is None or len(rest) != 1 or not isinstance(rest[0], IfStmt):
                    break
                stmt, head = rest[0], "} else if"
            if rest is not None:
                self.lines.append(f"{pad}}} else {{")
                for s in rest:
                    self._emit_stmt(s, indent + 1)
            self.lines.append(f"{pad}}}")
            return
        if isinstance(stmt, WhileStmt):
            self.lines.append(f"{pad}while {self._emit_expr(stmt.cond)} {{")
            for s in stmt.body:
                self._emit_stmt(s, indent + 1)
            self.lines.append(f"{pad}}}")
            return
        if isinstance(stmt, ReturnStmt):
            if stmt.value is None:
                self.lines.append(f"{pad}return;")
            else:
                self.lines.append(f"{pad}return {self._emit_expr(stmt.value)};")
            return
        if isinstance(stmt, ExprStmt):
            self.lines.append(f"{pad}{self._emit_expr(stmt.expr)};")
            return

    def _emit_lvalue(self, target: Expr, indices: list[str] | None = None) -> str:
        if isinstance(target, VarExpr):
            vname = self._rs_var(target.name)
            if target.name in self._current_ref_params:
                return f"(*{vname})"
            return vname
        if isinstance(target, IndexExpr):
            assert indices is not None
            base = self._emit_lvalue(target.target, indices)
            if isinstance(getattr(target.target, "inferred_type", None), MapType):
                indices.append(self._emit_expr(target.index))
                return f"(*({base}).get_mut(&_zeta_idx_{len(indices) - 1}).unwrap())"
            indices.append(f"({self._emit_expr(target.index)}) as {_RS_USIZE}")
            return f"{base}[_zeta_idx_{len(indices) - 1}]"
        if isinstance(target, FieldExpr):
            return f"{self._emit_lvalue(target.target, indices)}.{self._rs_ident(target.field)}"
        return self._emit_expr(target)

    def _emit_place(self, expr: Expr) -> str:
        """Emit a path that can be read or borrowed in place, without cloning its container."""
        if isinstance(expr, VarExpr):
            return self._emit_lvalue(expr)
        if isinstance(expr, FieldExpr):
            return f"{self._emit_place(expr.target)}.{self._rs_ident(expr.field)}"
        if isinstance(expr, IndexExpr):
            if isinstance(getattr(expr.target, "inferred_type", None), MapType):
                return f"{self._emit_place(expr.target)}[&({self._emit_expr(expr.index)})]"
            return f"{self._emit_place(expr.target)}[({self._emit_expr(expr.index)}) as {_RS_USIZE}]"
        return f"({self._emit_expr(expr)})"

    @staticmethod
    def _literal_value(expr: Expr) -> Optional[int]:
        if isinstance(expr, IntLit):
            return expr.value
        if isinstance(expr, UnaryOp) and expr.op == "-" and isinstance(expr.operand, IntLit):
            return -expr.operand.value
        return None

    @staticmethod
    def _rs_int(value: int, type_name: str) -> str:
        suffix = "i64" if type_name == "int" else type_name
        if value < 0 and value == INT_BOUNDS[suffix][0]:
            # rustc's literal lint miscounts the signs in `-(-9223372036854775808)`.
            return f"{_RS_PRIM}{suffix}::MIN"
        return f"(-{-value}{suffix})" if value < 0 else f"{value}{suffix}"

    def _emit_expr(self, expr: Expr) -> str:
        t = getattr(expr, "inferred_type", None)
        type_name = t.name if isinstance(t, PrimitiveType) else "int"
        literal = self._literal_value(expr)
        if literal is not None:
            return self._rs_int(literal, type_name)
        if isinstance(expr, BoolLit):
            return "true" if expr.value else "false"
        if isinstance(expr, (VarExpr, FieldExpr, IndexExpr)):
            place = self._emit_place(expr)
            if id(expr) in self._moved:
                return place
            return f"{_RS_CLONE}(&{place})" if t is None or _is_non_copy_rust(t, self.enums) else place
        if isinstance(expr, CastExpr):
            assert isinstance(expr.target_type, PrimitiveType)
            target = expr.target_type.name
            literal = self._literal_value(expr.expr)
            if literal is not None and target != "int" and INT_BOUNDS[target][0] <= literal <= INT_BOUNDS[target][1]:
                return self._rs_int(literal, target)
            value = self._emit_expr(expr.expr)
            if target == "int":
                return f'<{_RS_PRIM}i64 as ::std::convert::TryFrom<_>>::try_from({value}).expect("Zeta int cast overflow")'
            return f"(({value}) as {self._rs_type(expr.target_type)})"
        if isinstance(expr, UnaryOp):
            operand = self._emit_expr(expr.operand)
            if expr.op == "-" and type_name == "int":
                return f'({operand}).checked_neg().expect("Zeta int overflow")'
            if expr.op == "-" and type_name in UNSIGNED_FIXED_INT_TYPES:
                # Rust has no unsigned negation. The verifier proved the operand is zero.
                return f"(0{type_name} - ({operand}))"
            return f"({expr.op}({operand}))"
        if isinstance(expr, BinOp):
            op = expr.op
            if op in ("==", "!=") and _is_non_copy_rust(expr.left.inferred_type, self.enums):
                return f"({self._emit_place(expr.left)} {op} {self._emit_place(expr.right)})"  # nothing has to be copied to be looked at
            l = self._emit_expr(expr.left)
            r = self._emit_expr(expr.right)
            method = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "rem"}.get(op)
            if method is not None and type_name == "int":
                return f'({l}).checked_{method}({r}).expect("Zeta int overflow")'
            return f"({l} {op} {r})"
        if isinstance(expr, StructLit):
            fields_str = ", ".join(f"{self._rs_ident(fname)}: {self._emit_expr(fval)}" for fname, fval in expr.fields)
            # Parentheses keep the literal legal in `if` and `while` conditions.
            return f"({self._rs_ident(expr.struct_name)} {{ {fields_str} }})"
        if isinstance(expr, ArrayLit):
            return f"::std::vec![{', '.join(self._emit_expr(el) for el in expr.elements)}]"
        if isinstance(expr, EnumLit):
            return f"{self._rs_ident(expr.enum_name)}::{self._rs_ident(expr.variant)}"
        if isinstance(expr, MapLit):
            mt = expr.inferred_type
            t_ann = f": {self._rs_type(mt)}" if isinstance(mt, MapType) else ""
            inserts = " ".join(f"_zeta_map.insert({self._emit_expr(k)}, {self._emit_expr(v)});" for k, v in expr.entries)
            return f"({{ let mut _zeta_map{t_ann} = {_RS_BTREEMAP}::new(); {inserts} _zeta_map }})"
        if isinstance(expr, MatchExpr):
            arms_str = ", ".join(
                f"{'_' if a.pattern is None else f'{self._rs_ident(a.pattern[0])}::{self._rs_ident(a.pattern[1])}'} => {{ {self._emit_expr(a.body)} }}"
                for a in expr.arms
            )
            return f"(match ({self._emit_expr(expr.scrutinee)}) {{ {arms_str} }})"
        if isinstance(expr, IfExpr):
            return f"(if {self._emit_expr(expr.cond)} {{ {self._emit_expr(expr.then_expr)} }} else {{ {self._emit_expr(expr.else_expr)} }})"
        if isinstance(expr, CallExpr):
            if expr.callee == "len":
                size = f"{self._emit_place(expr.args[0])}.len()"
                array = getattr(expr.args[0], "inferred_type", None)
                if isinstance(array, ArrayType) and takes_no_memory(array.elem, self.structs):
                    return f'<{_RS_PRIM}i64 as ::std::convert::TryFrom<_>>::try_from({size}).expect("Zeta int overflow")'
                return f"({size} as {_RS_PRIM}i64)"
            if expr.callee == "has_key":
                return f"({self._emit_place(expr.args[0])}).contains_key(&({self._emit_expr(expr.args[1])}))"
            if expr.callee == "get_or":
                return (f"(match ({self._emit_place(expr.args[0])}).get(&({self._emit_expr(expr.args[1])})) "
                        f"{{ ::std::option::Option::Some(_zeta_v) => {_RS_CLONE}(_zeta_v), ::std::option::Option::None => {{ {self._emit_expr(expr.args[2])} }} }})")
            if expr.callee == "remove":
                return (f"({{ let mut _zeta_map: {self._rs_type(expr.inferred_type)} = {self._emit_expr(expr.args[0])}; "
                        f"let _zeta_key = {self._emit_expr(expr.args[1])}; _zeta_map.remove(&_zeta_key); _zeta_map }})")
            callee = self.fns[expr.callee]
            # `self::` reaches the function even when a local variable has the same name.
            name = f"self::{self._rs_ident(expr.callee)}"
            if not any(p.mutable for p in callee.params):
                return f"{name}({', '.join(self._emit_expr(a) for a in expr.args)})"
            arg_strs: list[str] = []
            # Snapshot value arguments before borrowing any mutable argument.
            setup = []
            for idx, (arg, param) in enumerate(zip(expr.args, callee.params)):
                if param.mutable:
                    arg_strs.append(f"&mut {self._emit_lvalue(arg)}")
                else:
                    setup.append(f"let _zeta_arg_{idx} = {self._emit_expr(arg)};")
                    arg_strs.append(f"_zeta_arg_{idx}")
            return "({ " + " ".join(setup + [f"{name}({', '.join(arg_strs)})"]) + " })"
        raise TypeError(f"Unsupported expression in Rust codegen: {expr!r}")


# ---------------------------------------------------------------------------
# Verified Build Orchestrator
# ---------------------------------------------------------------------------


def _same_file(a: Path, b: Path) -> bool:
    try:
        return a.resolve() == b.resolve() or (a.exists() and b.exists() and os.path.samefile(a, b))
    except OSError:
        return False


def _rustc_check(code: str) -> tuple[bool, Optional[str], Optional[str]]:
    """Return (ok, stderr, failure rule) for one library crate compiled in a private directory."""
    rustc_bin = shutil.which("rustc")
    if rustc_bin is None:
        return False, "rustc not found on PATH", "RUSTC_NOT_FOUND"
    with tempfile.TemporaryDirectory() as td:
        # Fixed names: the user's output path may not be a legal crate name.
        source = Path(td) / "zeta_check.rs"
        source.write_text(code, encoding="utf-8", newline="\n")
        try:
            proc = subprocess.run(
                [rustc_bin, "--crate-type", "lib", "--crate-name", "zeta_check", "--edition", "2021",
                 str(source), "-o", str(Path(td) / "libzeta_check.rlib")],
                capture_output=True,
                encoding="utf-8",
                errors="replace",
                timeout=60,
            )
        except subprocess.TimeoutExpired:
            return False, "rustc timed out after 60s", "RUSTC_TIMEOUT"
        except OSError as exc:
            return False, f"rustc could not be started: {exc}", "RUSTC_NOT_FOUND"
    stderr = proc.stderr.strip() or None
    return (True, stderr, None) if proc.returncode == 0 else (False, stderr, "RUSTC_COMPILE_FAILED")


def _python_check(code: str, filename: str) -> tuple[bool, Optional[str], Optional[str]]:
    try:
        compile(code, filename, "exec")
    except (SyntaxError, ValueError, RecursionError, MemoryError) as exc:
        return False, str(exc) or type(exc).__name__, "PYTHON_SYNTAX_FAILED"
    return True, None, None


def _publish(files: list[tuple[Path, str | bytes]]) -> None:
    """Write all files or none: if one write fails, every file is put back as it was and the error propagates."""
    previous = {path: path.read_bytes() if path.is_file() else None for path, _ in files}
    try:
        for path, content in files:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content.encode("utf-8") if isinstance(content, str) else content)
    except OSError:
        for path, data in previous.items():
            if data is not None:
                path.write_bytes(data)
            elif path.is_file():
                path.unlink()
        raise


def build_verified(
    spec_path: Path,
    lock_path: Path,
    impl_path: Path,
    target: str,
    out_path: Optional[Path] = None,
    *,
    timeout_ms: int = 5000,
    compile_check: bool = False,
    plugins: Optional[PluginConfig] = None,
    no_std: bool = False,
) -> BuildReport:
    if target not in ("python", "rust", "rust-crate", "wasm"):
        return BuildReport(
            passed=False,
            target=target,
            errors=[{"rule": "UNSUPPORTED_TARGET", "message": f"Unsupported target '{target}' (expected 'python', 'rust', 'rust-crate', or 'wasm')"}],
        )
    if no_std and target == "python":
        return BuildReport(
            passed=False,
            target=target,
            errors=[{"rule": "UNSUPPORTED_OPTION", "message": "--nostd is only supported for Rust targets (rust, rust-crate, wasm)"}],
        )

    is_rust_family = target in ("rust", "rust-crate", "wasm")
    stem = impl_path.name[:-5] if impl_path.name.endswith(".zeta") else impl_path.stem
    crate_dir: Optional[Path] = None
    cargo_toml_path: Optional[Path] = None
    if target == "rust-crate":
        crate_dir = out_path if out_path is not None else impl_path.with_name(f"{stem}_crate")
        out_path = crate_dir / "src" / "lib.rs"
        cargo_toml_path = crate_dir / "Cargo.toml"
    elif out_path is None:
        ext = ".py" if target == "python" else ".wasm.rs" if target == "wasm" else ".rs"
        out_path = impl_path.with_name(stem + ext)

    wasm_path: Optional[Path] = None
    if target == "wasm" and compile_check:  # m.wasm.rs belongs to m.wasm
        wasm_path = out_path.with_suffix("") if out_path.name.endswith(".wasm.rs") else out_path.with_suffix(".wasm")
    inputs = [spec_path, lock_path, impl_path]
    outputs = [out_path, *(path for path in (cargo_toml_path, wasm_path) if path is not None)]
    receipt_path: Optional[Path] = None
    receipt_signer: Any = None  # keys.Signer
    cases = review = None
    if plugins is not None:
        from zeta.cases import load_cases

        names = plugins.names("build")  # raises on a request that cannot be honoured
        if plugins.cases_path is not None:
            cases = load_cases(plugins.cases_path)
            inputs.append(plugins.cases_path)
        review = plugins.load_review()
        if review is not None:
            inputs += [path for path, _ in review.files().values()]
        if "receipt" in names:
            receipt_path = plugins.receipt_path or out_path.with_name(out_path.name + ".receipt.json")
            outputs += [receipt_path, *([plugins.receipt_md_path] if plugins.receipt_md_path is not None else [])]
        if plugins.sign_key_path is not None:
            from zeta.chain import builder_problem, signature_path
            from zeta.keys import Signer, resolve_passphrase

            assert receipt_path is not None  # guaranteed by PluginConfig.names()
            receipt_signer = Signer(plugins.sign_key_path, passphrase=resolve_passphrase(plugins.sign_key_passphrase_env))
            if problem := builder_problem(receipt_signer, review.signers if review is not None else None):
                return BuildReport(passed=False, target=target, errors=[{"rule": "SIGNING_KEY_REFUSED", "message": problem}])
            inputs.append(plugins.sign_key_path)
            outputs.append(signature_path(receipt_path))
    for i, output in enumerate(outputs):
        for source in inputs:
            if _same_file(output, source):
                return BuildReport(
                    passed=False,
                    target=target,
                    errors=[{"rule": "OUTPUT_OVERWRITES_INPUT", "message": f"Refusing to overwrite build input {source}"}],
                )
        if any(_same_file(output, other) for other in outputs[:i]):
            return BuildReport(
                passed=False,
                target=target,
                errors=[{"rule": "OUTPUT_PATHS_COLLIDE", "message": f"Two outputs of this build share the path {output}"}],
            )

    session: Optional[PluginSession] = None

    def report(errors: list[dict[str, Any]], **fields: Any) -> BuildReport:
        if session is not None:
            if errors:
                session.skip("Not run: the build had already failed")
            fields["plugins"] = session.to_list()
        return BuildReport(passed=not errors, target=target, contract_sha256=mon.lock_sha256, monitor_report=mon, errors=errors, **fields)

    # Gate 1: Anticheat + Lock + Contract AST Equivalence + Typecheck
    mon = monitor_files(spec_path=spec_path, lock_path=lock_path, impl_path=impl_path, **({"cases": cases} if cases else {}),
                        **({"review": review} if review else {}))
    if plugins is not None and plugins.active("build"):
        from zeta.plugins import PluginSession

        paths = {"spec": spec_path, "lock": lock_path, "impl": impl_path}
        session = PluginSession(plugins, "build", {label: (paths[label], text) for label, text in mon.sources.items()}, outputs, cases, review)
    if not mon.passed:
        return report([{"rule": "BUILD_BLOCKED_BY_MONITOR", "message": "Code generation refused: zeta monitor failed"}])

    # Gate 2: Z3 Formal Verification
    prog = mon.implementation
    assert prog is not None
    ver = verify_program(prog, timeout_ms=timeout_ms)
    if not ver.passed:
        return report([{"rule": "BUILD_BLOCKED_BY_VERIFY", "message": "Code generation refused: Z3 verification failed"}], verify_report=ver)

    # Re-populate inferred types cleanly on parsed AST for codegen
    typecheck_program(prog)
    contract_sha = mon.lock_sha256 or ""
    if target == "python":
        code = PythonCodegen(prog, contract_sha, impl_path.name).generate()
    else:
        rs_gen = RustCodegen(prog, contract_sha, impl_path.name, no_std=no_std)
        code = rs_gen.generate()

    # Gate 3: contract plugins and entry guards. A plugin can append code or fail the build, nothing else.
    guards: dict[str, str] = {}
    proved: dict[str, str] = {}
    locked_functions: list[str] = []
    if session is not None:
        assert mon.specification is not None
        locked_functions = [it.name for it in mon.specification.items if isinstance(it, FnDecl)]
        session.run_contract_plugins(mon.specification)
        session.run_implementation_plugins(prog)
        for name, options in (("boundary-guard", {"locked_functions": locked_functions, "proved": "proved-rust" in session.names}),
                              ("proved-rust", {"no_std": no_std})):
            if name not in session.names:
                continue
            added = session.run_builtin(name, prog, target="rust" if is_rust_family else "python", **options)
            guards = added.details.get("guards", guards)
            proved = added.details.get("functions", proved)
            code += "\n" + (artifacts.no_std(added.code, after=code) if no_std else added.code)
        if not session.passed:
            return report([_blocked_by_plugin(session)], verify_report=ver)
    exports: dict[str, str] = {}
    if target == "wasm":
        try:
            entry, exports = artifacts.wasm_exports(prog, rs_gen, guards if session is not None and "boundary-guard" in session.names else None)
        except artifacts.ExportProblem as exc:
            return report([{"rule": "WASM_EXPORT_NAME_COLLISION", "message": str(exc)}], verify_report=ver)
        code = artifacts.finish_wasm(code, entry, is_no_std=no_std)

    # Gate 4: the target compiler must accept the code before anything reaches out_path.
    # Python's check is free, so it always runs; rustc runs on request.
    check: Optional[tuple[bool, Optional[str], Optional[str]]] = None
    wasm: Optional[bytes] = None
    if target == "python":
        check = _python_check(code, str(out_path))
    elif compile_check:
        check = _rustc_check(code)
        if check[0] and wasm_path is not None:
            try:
                if artifacts.has_wasm_target():
                    wasm, stderr = artifacts.compile_wasm(code)
                    check = True, stderr, None
                elif wasm_path.exists():
                    check = False, f"{wasm_path} is from another build, and rustup target add {artifacts.WASM_TARGET} is needed to replace it", "WASM_TARGET_MISSING"
            except artifacts.WasmFailed as exc:
                check = False, str(exc), exc.rule
            except (subprocess.TimeoutExpired, OSError) as exc:
                check = False, f"rustc did not say whether {artifacts.WASM_TARGET} is installed: {exc}", "RUSTC_TIMEOUT"
    results: dict[str, Any] = {
        "verify_report": ver,
        "compile_checked": compile_check,
        "compile_check_passed": check[0] if compile_check and check is not None else None,
        "compile_check_stderr": check[1] if compile_check and check is not None else None,
        "wasm32_compiled": None if wasm_path is None else wasm is not None,
        "wasm_exports": exports if target == "wasm" else None,
    }
    if check is not None and not check[0]:
        return report([{"rule": check[2], "message": check[1] or "Generated code does not compile"}], **results)

    if session is not None and "translation-check" in session.names:
        session.run_builtin("translation-check", prog, target="rust" if is_rust_family else "python", code=code, guards=guards, proved=proved, wasm=wasm, exports=exports,
                            folder=next(folder for folder in out_path.absolute().parents if folder.is_dir()))
        if not session.passed:
            return report([_blocked_by_plugin(session)], **results)

    # Gate 5: external plugins see the final artifact; the receipt records everything before it.
    files: list[tuple[Path, str | bytes]] = [(out_path, code)]
    also: dict[str, tuple[Path, str | bytes]] = {}  # the rest of the artifact, by the label it has in the receipt
    if cargo_toml_path is not None and crate_dir is not None:
        name = artifacts.crate_name(crate_dir.resolve().name, _RUST_STRICT_KEYWORDS)
        also["manifest"] = cargo_toml_path, artifacts.cargo_toml(name, contract_sha, impl_path.name, is_no_std=no_std)
    if wasm_path is not None and wasm is not None:
        also["wasm"] = wasm_path, wasm
    files += also.values()
    also_sha = {label: hashlib.sha256(data.encode("utf-8") if isinstance(data, str) else data).hexdigest() for label, (_, data) in also.items()}
    receipt_start = len(files)
    if session is not None:
        assert mon.specification is not None
        artifact_sha = hashlib.sha256(code.encode("utf-8")).hexdigest()
        session.run_external_plugins(
            mon.specification, {"monitor": mon.to_dict(), "verify": ver.to_dict(), "plugins": session.to_list()},
            {"target": target, "sha256": artifact_sha, "text": code, **{f"{label}_sha256": digest for label, digest in also_sha.items()}})
        if receipt_path is not None and session.passed:
            from zeta.receipt import to_json, to_markdown

            result = session.run_builtin(
                "receipt", prog, target=target, locked_functions=locked_functions, guards=guards, compile_checked=compile_check,
                files={"spec": spec_path.name, "lock": lock_path.name, "impl": impl_path.name, "artifact": out_path.name,
                       **{label: path.name for label, (path, _) in also.items()}},
                sha256={**{label: session.sha256(label) for label in ("spec", "lock", "impl")}, "artifact": artifact_sha, **also_sha},
                contract_sha256=contract_sha, golden_cases=mon.golden_cases, plugins=session.to_list(),
                verify_report=ver.to_dict(), timeout_ms=timeout_ms)
            if result.passed:
                document = result.details.pop("receipt")
                receipt_json = to_json(document)
                files.append((receipt_path, receipt_json))
                if plugins is not None and plugins.receipt_md_path is not None:
                    files.append((plugins.receipt_md_path, to_markdown(document)))
                if receipt_signer is not None:
                    from zeta.chain import signature_path, signature_text

                    files.append((signature_path(receipt_path), signature_text(receipt_json, receipt_signer)))
        session.check_inputs()
        if not session.passed:
            return report([_blocked_by_plugin(session)], **results)

    _publish(files)
    return report(
        [],
        out_file=str(crate_dir if crate_dir is not None else out_path),
        receipt_files=[str(path) for path, _ in files[receipt_start:]],
        extra_files=[str(path) for path, _ in also.values()],
        **results,
    )


def _blocked_by_plugin(session: PluginSession) -> dict[str, Any]:
    return {"rule": "BUILD_BLOCKED_BY_PLUGIN", "message": f"No file was written because of: {session.failed_names()}"}
