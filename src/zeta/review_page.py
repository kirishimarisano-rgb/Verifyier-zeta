"""The review page: one HTML file with the questions for one reviewer.

It shows no contract, asks for no confirmation and never loads anything: its content security policy forbids every
connection and every script but its own. An optional words file (`.zeta.words.json`) replaces identifiers by names
a reader outside the project understands. Wrong words could mislead a reviewer, so their fingerprint is part of the
answers.

    {
      "schema_version": "zeta-words-v0.3",
      "functions": {"refund": {"name": "Refund", "text": "A customer wants money back.",
                               "inputs": {"value": {"name": "Amount", "unit": "NTD", "scale": 100}},
                               "result": {"name": "Paid back"}}},
      "structs": {"Order": {"fields": {"state": {"name": "State", "values": {"0": "new", "1": "paid"}}}}}
    }
"""

from __future__ import annotations

import base64
import hashlib
import html
import json
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Optional

from zeta.anticheat import sha256_canonical
from zeta.ast_nodes import ArrayType, EnumDecl, FnDecl, MapType, PrimitiveType, Program, StructDecl, StructType, TypeNode, is_bool_type, is_int_type
from zeta.cases import strict_json
from zeta.mutate import _codes, answers_with_code, contract_items
from zeta.registry import ReviewError
from zeta.review import Deck, Session, question_id
from zeta.scenes import type_range, variants

WORDS_VERSION = "zeta-words-v0.3"


@dataclass(frozen=True)
class Words:
    functions: dict[str, Any]
    structs: dict[str, Any]
    sha256: Optional[str]
    path: Optional[Path] = None
    enums: dict[str, Any] = field(default_factory=dict)


NO_WORDS = Words({}, {}, None)


def _label(raw: Any, where: str) -> None:
    kinds = {"name": str, "text": str, "unit": str, "scale": int, "values": dict}
    if not isinstance(raw, dict) or not raw.keys() <= kinds.keys() or not all(
            isinstance(v, kinds[k]) and not isinstance(v, bool) for k, v in raw.items()):
        raise ReviewError(f"{where} may only have name, text, unit, scale (a number) and values (an object)")
    if raw.get("scale", 1) not in {10**i for i in range(19)}:
        raise ReviewError(f"{where}: scale must be 1, 10, 100 and so on")
    if not all(k.lstrip("-").isascii() and k.lstrip("-").isdigit() and str(int(k)) == k and isinstance(v, str) for k, v in raw.get("values", {}).items()):
        raise ReviewError(f"{where}: values must map whole numbers to names")


def load_words(path: Path, program: Program) -> Words:
    """Every name has to exist in the contract, so that a misspelled entry cannot go unnoticed."""
    try:
        document = strict_json(path.read_bytes().decode("utf-8-sig"))
    except OSError as exc:
        raise ReviewError(f"Cannot read {path}: {exc.strerror or exc}") from exc
    except ValueError as exc:
        raise ReviewError(f"{path} is not a valid words file: {exc}") from exc
    if not isinstance(document, dict) or not {"schema_version"} <= document.keys() <= {"schema_version", "functions", "structs", "enums"} \
            or document["schema_version"] != WORDS_VERSION:
        raise ReviewError(f"{path} must have schema_version {WORDS_VERSION!r} and may have functions, structs and enums")
    fns = {it.name: it for it in program.items if isinstance(it, FnDecl)}
    structs = {it.name: it for it in program.items if isinstance(it, StructDecl)}
    enums = {it.name: it for it in program.items if isinstance(it, EnumDecl)}

    def known(names: Any, allowed: Any, where: str) -> dict[str, Any]:
        if not isinstance(names, dict):
            raise ReviewError(f"{path}: {where} must be an object")
        if unknown := names.keys() - set(allowed):
            raise ReviewError(f"{path}: {where}: the contract has no {', '.join(sorted(unknown))}")
        return names

    for name, entry in known(document.get("functions", {}), fns, "functions").items():
        known(entry, ("name", "text", "inputs", "result"), f"function {name}")
        _label({k: v for k, v in entry.items() if k in ("name", "text")}, f"{path}: function {name}")
        _label(entry.get("result", {}), f"{path}: result of {name}")
        for param, label in known(entry.get("inputs", {}), [p.name for p in fns[name].params], f"inputs of {name}").items():
            _label(label, f"{path}: {name}.{param}")
    for name, entry in known(document.get("structs", {}), structs, "structs").items():
        for field, label in known(known(entry, ("fields",), f"struct {name}").get("fields", {}), [f.name for f in structs[name].fields], f"fields of {name}").items():
            _label(label, f"{path}: {name}.{field}")
    for name, entry in known(document.get("enums", {}), enums, "enums").items():
        if not all(isinstance(v, str) for v in known(known(entry, ("variants",), f"enum {name}").get("variants", {}), enums[name].variants, f"variants of {name}").values()):
            raise ReviewError(f"{path}: variants of {name} must map each variant to its name")
    return Words(document.get("functions", {}), document.get("structs", {}), sha256_canonical(document), path, document.get("enums", {}))


def blank_words(program: Program) -> dict[str, Any]:
    """A words file with every name in the contract and nothing filled in. Whatever stays empty is shown under its own name."""
    items = contract_items(program)
    codes, certain = _codes(items)

    def entry(name: str, t: TypeNode, is_code: bool) -> dict[str, Any]:
        inner = t.elem if isinstance(t, ArrayType) else t.val if isinstance(t, MapType) else t
        if is_code and is_int_type(inner):
            return {"name": "", "values": {str(v): "" for v in sorted(codes.get(name, ()))}}
        return {"name": "", **({"unit": ""} if is_int_type(inner) else {})}

    functions = {}
    for fn in (it for it in items if isinstance(it, FnDecl)):
        functions[fn.name] = {"name": "", "text": "", "inputs": {p.name: entry(p.name, p.type_ann, p.name in certain) for p in fn.params},
                              **({} if _void(fn.return_type) else {"result": entry("result", fn.return_type, answers_with_code(items, fn))})}
    structs = {it.name: {"fields": {f.name: entry(f.name, f.type_ann, f.name in certain) for f in it.fields}} for it in items if isinstance(it, StructDecl)}
    enums = {it.name: {"variants": dict.fromkeys(it.variants, "")} for it in items if isinstance(it, EnumDecl)}
    return {"schema_version": WORDS_VERSION, "functions": functions, **({"structs": structs} if structs else {}), **({"enums": enums} if enums else {})}


def unnamed(program: Program, words: Words) -> list[str]:
    """What a reader will see under the name that the programmer chose."""
    blank, found = blank_words(program), []

    def look(where: str, label: dict[str, Any], wanted: dict[str, Any]) -> None:
        if not label.get("name"):
            found.append(where)
        found.extend(f"{where} = {v}" for v in wanted.get("values", {}) if not label.get("values", {}).get(v))

    for name, wanted in blank["functions"].items():
        given = words.functions.get(name, {})
        look(name, given, {})
        for param, more in wanted["inputs"].items():
            look(f"{name}.{param}", given.get("inputs", {}).get(param, {}), more)
        if "result" in wanted:
            look(f"result of {name}", given.get("result", {}), wanted["result"])
    for name, wanted in blank.get("structs", {}).items():
        for field, more in wanted["fields"].items():
            look(f"{name}.{field}", words.structs.get(name, {}).get("fields", {}).get(field, {}), more)
    for name, wanted in blank.get("enums", {}).items():
        found.extend(f"{name}::{v}" for v in wanted["variants"] if not words.enums.get(name, {}).get("variants", {}).get(v))
    return found


def _filled(words: Any) -> Any:
    """The words without what is still empty. If one code has a name, the others stay: they exist as well."""
    if not isinstance(words, dict):
        return words
    kept = {k: v if k == "values" and any(v.values()) else _filled(v) for k, v in words.items() if v != ""}
    return {k: v for k, v in kept.items() if v != {}}


def _type(t: TypeNode, structs: dict[str, StructDecl], enums: dict[str, EnumDecl]) -> dict[str, Any]:
    if isinstance(t, ArrayType):
        return {"t": "array", "of": _type(t.elem, structs, enums)}
    if isinstance(t, MapType):
        return {"t": "map", "key": _type(t.key, structs, enums), "of": _type(t.val, structs, enums)}
    if named := variants(t, enums):
        assert isinstance(t, StructType)
        return {"t": "enum", "name": t.name, "variants": named}
    if isinstance(t, StructType):
        return {"t": "struct", "name": t.name, "fields": [[f.name, _type(f.type_ann, structs, enums)] for f in structs[t.name].fields]}
    if is_bool_type(t):
        return {"t": "bool"}
    low, high = type_range(t)
    return {"t": "int", "min": None if low is None else str(low), "max": None if high is None else str(high)}


def _exact(value: Any) -> Any:
    """Whole numbers as strings: a browser would round large ones."""
    if isinstance(value, dict):
        return {k: _exact(v) for k, v in value.items()}
    if isinstance(value, list):
        return [_exact(v) for v in value]
    return str(value) if isinstance(value, int) and not isinstance(value, bool) else value


def _void(t: TypeNode) -> bool:
    return isinstance(t, PrimitiveType) and t.name == "void"


def render(program: Program, deck: Deck, *, title: str, reviewer: str = "", words: Words = NO_WORDS, earlier: Optional[list[Session]] = None) -> str:
    structs = {it.name: it for it in program.items if isinstance(it, StructDecl)}
    enums = {it.name: it for it in program.items if isinstance(it, EnumDecl)}
    data = {
        "id": hashlib.sha256(json.dumps([deck.contract_sha256, reviewer, words.sha256, deck.follows, [question_id(q) for q in deck.questions]]).encode()).hexdigest(),
        "title": title, "file": title, "reviewer": reviewer, "contract_sha256": deck.contract_sha256, "words_sha256": words.sha256, "follows": deck.follows,
        "again": deck.again > 0,
        "sessions": [{"payload": s.payload, **({"key": s.key, "signature": s.signature} if s.signature else {})} for s in earlier or []],
        "words": {"functions": _filled(words.functions), "structs": _filled(words.structs), **({"enums": words.enums} if words.enums else {})},
        "functions": {it.name: {
            "params": [[p.name, _type(p.type_ann, structs, enums)] for p in it.params], "mutable": [p.name for p in it.params if p.mutable],
            "result": None if _void(it.return_type) else _type(it.return_type, structs, enums)} for it in program.items if isinstance(it, FnDecl)},
        "questions": [{**{k: v if k in ("kind", "function", "path", "paths") else _exact(v) for k, v in q.to_dict().items()},
                       "id": question_id(q), "raw": json.dumps(q.to_dict(), ensure_ascii=False)} for q in deck.questions],
    }
    here = Path(__file__).parent
    page, script = ((here / f"review_page.{ext}").read_text(encoding="utf-8") for ext in ("html", "js"))
    embedded = json.dumps(data, ensure_ascii=False).replace("<", "\\u003c").replace("\u2028", "\\u2028").replace("\u2029", "\\u2029")
    parts = {"@@HASH@@": base64.b64encode(hashlib.sha256(script.encode("utf-8")).digest()).decode(), "@@TITLE@@": html.escape(title),
             "@@SCRIPT@@": script, "@@DATA@@": embedded}
    return re.sub("|".join(parts), lambda match: parts[match.group()], page)
