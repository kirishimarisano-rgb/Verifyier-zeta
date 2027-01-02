"""Everything in docs/zeta-lang.md that can be run is run: both proofs, a build for Python and Rust, and the names of the options.

`test_opus_audit_r2.py` checks the same blocks with the first frontend only.
"""

from __future__ import annotations

import argparse
import re
from pathlib import Path

import pytest
from test_v04_build import GUARDED, build
from test_v04_frontends import backward, forward

from zeta import cli
from zeta.ast_nodes import FnDecl
from zeta.parser import parse_source
from zeta.registry import PLUGINS

ROOT = Path(__file__).resolve().parent.parent
MANUAL = (ROOT / "docs" / "zeta-lang.md").read_text(encoding="utf-8")


def blocks(tag: str) -> list:
    found = [pytest.param(m[1], id=f"line {MANUAL[:m.start()].count(chr(10)) + 1}") for m in re.finditer(rf"^```{tag}\n(.*?)^```$", MANUAL, re.M | re.S)]
    assert found
    return found


@pytest.mark.parametrize("source", blocks("zeta"))
def test_both_frontends_prove_the_examples(source: str) -> None:
    assert forward(source) == set() and backward(source) == set()


@pytest.mark.parametrize("source", blocks("zeta-reject"))
def test_both_frontends_refuse_the_mistakes(source: str) -> None:
    try:
        rules = forward(source)
    except Exception as error:  # refused before there is anything to prove
        assert type(error).__name__ == "TypeCheckError", error
        return
    assert rules
    if not rules & {"typecheck", "TYPE_ERROR", "TYPECHECK_ERROR"}:
        assert backward(source)


@pytest.mark.parametrize("target", ["python", "rust"])
@pytest.mark.parametrize("source", blocks("zeta"))
def test_the_examples_run_and_mean_what_they_say(source: str, target: str, tmp_path: Path) -> None:
    bodies = {}
    for fn in [it for it in parse_source(source).items if isinstance(it, FnDecl)]:
        bodies[fn.name] = ""
    contract, texts = split(source)
    assert len(texts) == len(bodies)
    report = build(tmp_path, contract, target, dict(zip(bodies, texts)), plugins=GUARDED)
    assert report.passed, (report.errors, [p["findings"] for p in report.plugins])


def split(source: str) -> tuple[str, list[str]]:
    """The contract with `@` for every body of a fn, and the bodies."""
    contract, bodies, at = "", [], 0
    for found in re.finditer(r"^fn ", source, re.M):
        # The body is the last pair of braces before the next declaration.
        end = re.compile(r"^(?:spec |enum |struct |fn )|\Z", re.M).search(source, found.end()).start()
        while source[end - 1] != "}":
            end -= 1
        start, depth = end, 0
        while True:
            start -= 1
            depth += {"}": 1, "{": -1}.get(source[start], 0)
            if depth == 0:
                break
        contract += source[at:start] + "@"
        bodies.append(source[start + 1:end - 1])
        at = end
    return contract + source[at:], bodies


def options(parser: argparse.ArgumentParser) -> set[str]:
    found = set(parser._option_string_actions)
    for action in parser._actions:
        if isinstance(action, argparse._SubParsersAction):
            for sub in action.choices.values():
                found |= options(sub)
    return found


def test_options_and_plugins_exist() -> None:
    known = options(cli._build_parser())
    told = set(re.findall(r"(?<![\w-])--[a-z][a-z0-9-]+", MANUAL))
    assert {"--nostd", "--proof-checker", "--passphrase-env", "--auto-suggest"} <= told
    assert told <= known, told - known
    assert set(re.findall(r"--plugin ([a-z][a-z-]+)", MANUAL)) <= set(PLUGINS)


def test_there_is_one_version() -> None:
    import tomllib

    from zeta import __version__

    project = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))["project"]
    assert project["version"] == __version__ and __version__.startswith("0.4.")
