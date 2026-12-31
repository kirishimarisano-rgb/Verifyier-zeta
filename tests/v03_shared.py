"""What the v0.3 tests share: a small contract, a reviewer who wants exactly that contract, and keys made on the spot."""

from __future__ import annotations

import json
from pathlib import Path

import pytest
import z3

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


#: A page without a browser, for Node.js: enough of a document to press buttons and read the text. Continue with "eval(...)".
def doubt_the_meaning(monkeypatch) -> None:
    """The solver cannot tell whether every clause has a meaning, but it knows everything else."""
    original = Explorer._undefined

    def undefined(self, models):
        with monkeypatch.context() as m:
            m.setattr(Explorer, "_find", lambda *a: z3.unknown)
            return original(self, models)

    monkeypatch.setattr(Explorer, "_undefined", undefined)


PAGE = """
const fs = require("fs"), page = fs.readFileSync(process.argv[2], "utf8"), pick = r => r.exec(page)[1], ids = {};
class Node { constructor(tag) { this.tag = tag; this.kids = []; this.style = {}; this.attributes = {}; this.on = {}; }
  append(...k) { this.kids.push(...k); } setAttribute(k, v) { this.attributes[k] = v; } addEventListener(k, f) { this.on[k] = f; }
  replaceChildren(...k) { this.kids = k; } focus() {} querySelector() { return null; } set textContent(v) { this.kids = [v]; }
  get textContent() { return this.kids.map(k => k instanceof Node ? k.textContent : String(k)).join(""); }
  all(tag) { return this.kids.flatMap(k => k instanceof Node ? [...(k.tag === tag ? [k] : []), ...k.all(tag)] : []); } }
globalThis.document = { getElementById: id => ids[id] || (ids[id] = new Node(id)), createElement: tag => new Node(tag), documentElement: {}, querySelector: () => new Node("x"), body: new Node("body") };
globalThis.scrollTo = () => {}; globalThis.scrollY = 0; globalThis.localStorage = { getItem: () => null, setItem() {} };
document.getElementById("data").textContent = pick(/id="data">(.*?)<\\/script>/s);
"""
