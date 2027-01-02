"""Built-in build plugin `receipt`: what was proved about one build, and what was merely assumed.

A receipt is a record, not a signature: anyone can write a file that looks like one. To check it, hash the
four files again and, when it matters, repeat the build.
"""

from __future__ import annotations

import hashlib
import json
import re
from typing import Any

import z3

from zeta import __version__
from zeta.ast_nodes import INT_BOUNDS, ArrayType, FnDecl, MapType, PrimitiveType, StructDecl, StructType, TypeNode
from zeta.plugins import PluginContext, PluginOutput
from zeta.pretty import format_expr

RECEIPT_SCHEMA_VERSION = "zeta-receipt-v0.2"

_BACKEND_LIMITS = {
    "python": [
        "Fixed-width integers are plain Python ints: their range is proved for calls inside the module, not checked at run time",
        "Arguments must have their declared types, and nested lists or structs must not share objects",
        "Stack depth, memory and running time are not bounded by the proof",
    ],
    "rust": [
        "int is compiled to checked i64: a value outside that range stops the program with a panic",
        "Array indices are converted with `as usize`; on targets with less than 64-bit pointers they were not analysed",
        "Stack depth, memory and running time are not bounded by the proof",
    ],
}
_MORE_LIMITS = {
    "wasm": [
        "Pointers have 32 bits on this target: an array never gets long enough for an index that does not fit, because memory ends first",
        "Entry points without a guard (see caller_must_guarantee) trust the host with every requires clause",
    ],
}
_NOT_PROVED = [
    "That the contract states the right business rules: only a person can confirm that",
    "Anything done by code that calls this module, including checking requires before a direct call",
    "The effect of editing the artifact after the build; compare artifact_sha256",
    "Side channels, timing, concurrency and interaction with other systems",
]
_TRUSTED = [
    "Z3, the Zeta parser, verifier and code generator, the Python interpreter that ran them, and the target compiler",
    "The specification and lockfile as they were handed to this build",
]


def _uses_int(t: TypeNode, structs: dict[str, StructDecl]) -> bool:
    if isinstance(t, ArrayType):
        return _uses_int(t.elem, structs)
    if isinstance(t, MapType):
        return _uses_int(t.key, structs) or _uses_int(t.val, structs)
    if isinstance(t, StructType) and t.name in structs:  # an enum is not
        return any(_uses_int(f.type_ann, structs) for f in structs[t.name].fields)
    return isinstance(t, PrimitiveType) and t.name == "int"


def _plugin_entry(result: dict[str, Any]) -> dict[str, Any]:
    """Drop the run time, which would differ between identical builds, and the command line, which may hold paths or secrets."""
    details = dict(result["details"])
    command = details.pop("command", None)
    entry = {"name": result["name"], "status": result["status"], "findings": result["findings"], "details": details}
    return entry if command is None else {**entry, "command_sha256": hashlib.sha256(command.encode("utf-8", "surrogatepass")).hexdigest()}


def receipt(ctx: PluginContext) -> PluginOutput:
    """`ctx.program` is the verified implementation; `ctx.data` carries the results of this build."""
    data = ctx.data
    backend = "python" if data["target"] == "python" else "rust"  # rust, rust-crate and wasm are the same code
    structs = {it.name: it for it in ctx.program.items if isinstance(it, StructDecl)}
    proved = {fn["name"]: fn["obligations_checked"] for fn in data["verify_report"]["functions"]}
    guards: dict[str, str] = data["guards"]

    functions, caller_duties = [], []
    for fn in (it for it in ctx.program.items if isinstance(it, FnDecl)):
        requires = [format_expr(r) for r in fn.requires]
        functions.append({
            "name": fn.name,
            "in_locked_contract": fn.name in data["locked_functions"],
            "obligations_proved": proved[fn.name],
            "requires": requires,
            "ensures": [format_expr(e) for e in fn.ensures],
        })
        if fn.name not in data["locked_functions"]:
            continue
        ranges = [f"{p.name} is within {p.type_ann.name} ({INT_BOUNDS[p.type_ann.name][0]}..{INT_BOUNDS[p.type_ann.name][1]})"
                  for p in fn.params if isinstance(p.type_ann, PrimitiveType) and p.type_ann.name in INT_BOUNDS]
        caller_duties.append({
            "function": fn.name, "requires": requires, "checked_entry": guards.get(fn.name),
            "argument_ranges": ranges if backend == "python" else [],
            "int_may_exceed_i64": backend == "rust" and any(
                _uses_int(t, structs) for t in [fn.return_type, *[p.type_ann for p in fn.params]] if not (isinstance(t, PrimitiveType) and t.name == "void")),
        })

    trusted = list(_TRUSTED)
    if guards:
        trusted.append("The generated checked_* entry guards: they are tested, not proved")
    if any(plugin["name"].startswith("external[") for plugin in data["plugins"]):
        trusted.append("External plugins: their PASS means no objection and is not a proof")
    document: dict[str, Any] = {
        "schema_version": RECEIPT_SCHEMA_VERSION,
        "status": "VERIFIED",
        "target": data["target"],
        "compile_checked": data["compile_checked"],
        "files": data["files"],
        **{f"{label}_sha256": digest for label, digest in data["sha256"].items()},
        "contract_sha256": data["contract_sha256"],
        "golden_cases": data["golden_cases"],
        "obligations_proved": sum(proved.values()),
        "functions": functions,
        "plugins": [_plugin_entry(result) for result in data["plugins"]],
        "assumptions": {
            "caller_must_guarantee": caller_duties,
            "backend_limits": _BACKEND_LIMITS[backend] + _MORE_LIMITS.get(data["target"], []),
            "not_proved": _NOT_PROVED,
            "trusted": trusted,
        },
        "tools": {"zeta": __version__, "z3": z3.get_version_string(), "timeout_ms": data["timeout_ms"]},
    }
    return PluginOutput(details={"receipt": document})


def to_json(document: dict[str, Any]) -> str:
    # External findings may contain escaped lone surrogates. Keep the receipt writable as UTF-8.
    text = json.dumps(document, indent=2, ensure_ascii=False, allow_nan=False)
    return text.encode("utf-8", "backslashreplace").decode("utf-8") + "\n"


def _code(text: object) -> str:
    """Inline code that no file name or clause can break out of."""
    plain = "".join(c if c.isprintable() else repr(c)[1:-1] for c in str(text))
    fence = "`" * (max(map(len, re.findall("`+", plain)), default=0) + 1)
    pad = " " if "`" in plain else ""
    return f"{fence}{pad}{plain}{pad}{fence}"


def to_markdown(document: dict[str, Any]) -> str:
    files, assumptions = document["files"], document["assumptions"]
    lines = [
        "# Zeta verification receipt", "",
        f"- Status: **{document['status']}** (target {document['target']}, compile check {'passed' if document['compile_checked'] else 'not requested'})",
        f"- Proof obligations: {document['obligations_proved']}",
        f"- Contract SHA-256: {_code(document['contract_sha256'])}",
        *[f"- {label.capitalize()} {_code(name)}: {_code(document[label + '_sha256'])}" for label, name in files.items()],
    ]
    if document["golden_cases"]:
        golden = document["golden_cases"]
        lines.append(f"- Golden cases: {golden['count']}, {_code(golden['sha256'])}"
                     + ("" if golden["compared_with_file"] else " (recorded in the lockfile, not checked again in this build)"))
    lines += ["", "## Proved", ""]
    for fn in document["functions"]:
        lines.append(f"- {_code(fn['name'])}: {fn['obligations_proved']} obligation(s)" + ("" if fn["in_locked_contract"] else " (helper)"))
        lines += [f"  - ensures {_code(clause)}" for clause in fn["ensures"]]
    lines += ["", "## The caller must guarantee", ""]
    for duty in assumptions["caller_must_guarantee"]:
        entry = f"; {_code(duty['checked_entry'])} checks this at run time" if duty["checked_entry"] else ""
        lines.append(f"- {_code(duty['function'])}{entry}")
        lines += [f"  - {_code(clause)}" for clause in duty["requires"] + duty["argument_ranges"]] or ["  - nothing beyond the argument types"]
        if duty["int_may_exceed_i64"]:
            lines.append("  - every int stays within i64, otherwise the program stops")
    for title, key in (("Limits of the target", "backend_limits"), ("Not proved", "not_proved"), ("Trusted without proof", "trusted")):
        lines += ["", f"## {title}", "", *[f"- {item}" for item in assumptions[key]]]
    lines += ["", "## Plugins", ""]
    lines += [f"- {_code(plugin['name'])}: {plugin['status']}" for plugin in document["plugins"]] or ["- none"]
    return "\n".join(lines) + "\n"
