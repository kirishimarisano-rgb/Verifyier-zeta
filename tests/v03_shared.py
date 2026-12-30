"""What the v0.3 tests share: a small contract, a reviewer who wants exactly that contract, and keys made on the spot."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from zeta import cli, keys, review
from zeta.ast_nodes import Program
from zeta.keys import Signer, new_key
from zeta.mutate import contract_items
from zeta.parser import parse_source
from zeta.review import deck, make_session, record_text, sign
from zeta.scenes import Explorer
from zeta.typecheck import typecheck_program

ACCOUNT = """
struct Account { balance: i64, open: bool }

fn withdraw(mut a: Account, amount: i64) -> bool
    requires { a.balance >= 0; amount >= 1; amount <= 500; }
    ensures {
        result == (old(a.open) && amount <= old(a.balance));
        result ==> a.balance == old(a.balance) - amount;
        !result ==> a.balance == old(a.balance);
        a.open == old(a.open);
    }"""
BODY = """
{
    if a.open && amount <= a.balance { a.balance = a.balance - amount; return true; }
    return false;
}
"""


def load(source: str) -> Program:
    program = parse_source(source)
    typecheck_program(program)
    return program


SPEC = load(ACCOUNT + ";")


def ideal(program: Program, questions: list, name: str = "Ming", **options) -> review.Session:
    """What someone answers who wants exactly this contract."""
    explorer = Explorer(contract_items(program))
    answers = [(q, explorer.reply(q)) for q in questions]
    assert all(a is not None for _, a in answers)
    return make_session(name, review.contract_sha256(program), answers, **options)


@pytest.fixture(scope="module")
def questions() -> list:
    result = deck(SPEC)
    assert not result.undecided
    return result.questions


@pytest.fixture(scope="module")
def session(questions) -> review.Session:
    return ideal(SPEC, questions)


def rules(output) -> set[str]:
    return {f.rule for f in output.findings if f.severity == "ERROR"}


@pytest.fixture
def pems(tmp_path) -> dict[str, Signer]:
    for name in ("ming", "lan", "ci", "thief"):
        new_key(tmp_path / f"{name}.pem")
    return {name: Signer(tmp_path / f"{name}.pem") for name in ("ming", "lan", "ci", "thief")}


def write_signers(path: Path, pems, **changes) -> Path:
    document = {"schema_version": keys.SIGNERS_VERSION, "min_reviewers": 1, "auditors": {"Ming": [pems["ming"].public], "Lan": [pems["lan"].public]},
                "builders": {"ci": [pems["ci"].public]}, **changes}
    path.write_text(json.dumps(document), encoding="utf-8")
    return path


@pytest.fixture
def project(tmp_path, session, pems):
    files = {"spec": tmp_path / "account.zeta.spec", "impl": tmp_path / "account.zeta", "lock": tmp_path / "account.zeta.lock.json",
             "review": tmp_path / "account.zeta.review.json", "signers": write_signers(tmp_path / "signers.json", pems)}
    files["spec"].write_text(ACCOUNT + ";", encoding="utf-8")
    files["impl"].write_text(ACCOUNT + BODY, encoding="utf-8")
    files["review"].write_text(record_text([sign(session, pems["ming"])]), encoding="utf-8")
    return files


def run(capsys, *argv) -> tuple[int, dict]:
    code = cli.main([*map(str, argv), "--json"])
    return code, json.loads(capsys.readouterr().out)


def all_rules(document) -> set[str]:
    if isinstance(document, dict):
        return ({document["rule"]} if isinstance(document.get("rule"), str) else set()).union(*map(all_rules, document.values()))
    return set().union(*map(all_rules, document)) if isinstance(document, list) else set()
