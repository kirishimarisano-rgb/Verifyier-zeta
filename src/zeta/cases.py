"""Golden case files (`.zeta.cases.json`): strict loading and a layout-independent fingerprint.

    {
      "schema_version": "zeta-cases-v0.2",
      "cases": [
        {"name": "...", "function": "f", "inputs": {"x": 1}, "expect": "accept",
         "expected_result": true, "expected_mut": {"o": {...}}, "forbid_result": false},
        {"name": "...", "function": "f", "inputs": {"x": -1}, "expect": "reject"}
      ]
    }

Whether a case agrees with the contract is decided in contract_checks.py.
"""

from __future__ import annotations

import json
import math
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from zeta.anticheat import sha256_canonical
from zeta.registry import CasesError

CASES_SCHEMA_VERSION = "zeta-cases-v0.2"

_REQUIRED = {"name", "function", "inputs", "expect"}
_ACCEPT_KEYS = _REQUIRED | {"expected_result", "expected_mut", "forbid_result"}
_REJECT_KEYS = _REQUIRED | {"expected_result"}

# `null` is a legal thing to write in JSON, so an absent key needs a marker of its own.
MISSING: Any = type("Missing", (), {"__repr__": lambda self: "<missing>"})()


@dataclass(frozen=True)
class GoldenCase:
    name: str
    function: str
    inputs: dict[str, Any]
    expect: str  # "accept" | "reject"
    expected_result: Any = MISSING
    expected_mut: Any = MISSING
    forbid_result: Any = MISSING


@dataclass(frozen=True)
class GoldenCases:
    path: Path
    data: bytes
    cases: tuple[GoldenCase, ...]
    sha256: str

    def lock_entry(self) -> dict[str, Any]:
        """The complete metadata compared by monitor_files and persisted by lock --cases."""
        return {"count": len(self.cases), "sha256": self.sha256}


def strict_json(text: str, *, allow_floats: bool = False) -> Any:
    """json.loads without its leniency: no duplicate keys, no NaN/Infinity and, by default, no floats."""

    def unique(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        result: dict[str, Any] = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"duplicate key {key!r}")
            result[key] = value
        return result

    def refuse(kind: str):
        def reject(literal: str) -> Any:
            raise ValueError(f"{kind} {literal[:40]} is not allowed")
        return reject

    def finite_float(literal: str) -> float:
        value = float(literal)
        if not math.isfinite(value):
            raise ValueError("number outside the finite float range")
        return value
    try:
        return json.loads(text, object_pairs_hook=unique, parse_constant=refuse("constant"),
                          parse_float=finite_float if allow_floats else refuse("non-integer number"))
    except RecursionError as exc:
        raise ValueError("nested too deeply") from exc


def _load_case(index: int, raw: Any) -> GoldenCase:
    where = f"case #{index}"
    if not isinstance(raw, dict):
        raise CasesError(f"{where} must be an object")
    if isinstance(raw.get("name"), str) and raw["name"].strip():
        where = f"case {raw['name']!r}"
    elif "name" in raw:
        raise CasesError(f"{where}: 'name' must be a non-empty string")
    if missing := _REQUIRED - raw.keys():
        raise CasesError(f"{where} is missing {', '.join(sorted(missing))}")
    if raw["expect"] not in ("accept", "reject"):
        raise CasesError(f"{where}: 'expect' must be \"accept\" or \"reject\"")
    allowed = _ACCEPT_KEYS if raw["expect"] == "accept" else _REJECT_KEYS
    if unknown := raw.keys() - allowed:
        raise CasesError(f"{where}: key(s) {', '.join(sorted(unknown))} not allowed with expect={raw['expect']!r}")
    if not isinstance(raw["function"], str):
        raise CasesError(f"{where}: 'function' must be a string")
    for key in ("inputs", "expected_mut"):
        if key in raw and not isinstance(raw[key], dict):
            raise CasesError(f"{where}: '{key}' must be an object")
    if raw["expect"] == "reject" and raw.get("expected_result", False) is not False:
        raise CasesError(f"{where}: a rejected call can only have \"expected_result\": false")
    return GoldenCase(**raw)


def load_cases(path: Path) -> GoldenCases:
    try:
        data = path.read_bytes()
        document = strict_json(data.decode("utf-8-sig"))
    except OSError as exc:
        raise CasesError(f"Cannot read {path}: {exc.strerror or exc}") from exc
    except ValueError as exc:  # includes UnicodeDecodeError and JSONDecodeError
        raise CasesError(f"{path} is not a valid case file: {exc}") from exc

    if not isinstance(document, dict) or document.keys() != {"schema_version", "cases"}:
        raise CasesError(f"{path} must be an object with exactly the keys schema_version and cases")
    if document["schema_version"] != CASES_SCHEMA_VERSION:
        raise CasesError(f"Unsupported schema_version {document['schema_version']!r}; expected {CASES_SCHEMA_VERSION!r}")
    if not isinstance(document["cases"], list) or not document["cases"]:
        raise CasesError(f"{path} must list at least one case")
    cases = tuple(_load_case(i, raw) for i, raw in enumerate(document["cases"], start=1))
    names = [case.name for case in cases]
    if repeated := sorted({n for n in names if names.count(n) > 1}):
        raise CasesError(f"Case names must be unique; repeated: {', '.join(repeated)}")

    # Names are unique, so sorting by them makes the fingerprint independent of order, spacing and key order.
    normal = [{"expected_mut": {}, **raw} for raw in sorted(document["cases"], key=lambda raw: raw["name"])]
    return GoldenCases(path, data, cases, sha256_canonical({"schema_version": CASES_SCHEMA_VERSION, "cases": normal}))
