"""Milestone 3 tests: array length Spans, 2-wise code corners, non-deterministic revision confirmation,
encrypted Ed25519 keys, and key revocation lists."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from zeta.anticheat import lock_spec_file
from zeta.chain import builder_problem, signature_path, signature_text, verify_receipt
from zeta.cli import main as cli_main
from zeta.codegen import build_verified
from zeta.keys import SIGNERS_VERSION, Signer, load_signers, new_key
from zeta.mutate import contract_items
from zeta.parser import parse_source
from zeta.plugins import PluginConfig
from zeta.registry import ReviewError
from zeta.review import Record, authenticate, check, deck, make_session, record_text, sign
from zeta.scenes import Answer, Case, Choice, Explorer, Span
from zeta.typecheck import typecheck_program


def _load(src: str):
    prog = parse_source(src)
    typecheck_program(prog)
    return prog


def _rules(result) -> set[str]:
    return {f.rule for f in result.findings}


# ---------------------------------------------------------------------------
# 1. Array length len(a) Span questions
# ---------------------------------------------------------------------------

def test_array_length_span_question_and_disagreement() -> None:
    spec_ok = _load("""
    fn batch_ok(items: Array<i64>) -> bool
        requires { true; }
        ensures { result == (len(items) >= 2 && len(items) <= 5); }
    ;
    """)
    asked = deck(spec_ok)
    len_spans = [q for q in asked.questions if isinstance(q, Span) and q.path == ("items", "#")]
    assert len_spans, f"Expected a Span on ('items', '#'), got {[q.to_dict() for q in asked.questions]}"

    explorer = Explorer(contract_items(spec_ok))
    for q in len_spans:
        ans = explorer.reply(q)
        assert ans is not None and ans.allowed and ans.low == 2 and ans.high == 5

    # Answering consistently with the contract passes check()
    answers = [(q, explorer.reply(q)) for q in asked.questions]
    rec = Record((make_session("Ming", asked.contract_sha256, answers),))
    res = check(spec_ok, rec)
    assert not _rules(res), res.findings

    # Reviewer who wants len(items) >= 1 && len(items) <= 5 catches the discrepancy
    spec_person = _load("""
    fn batch_ok(items: Array<i64>) -> bool
        requires { true; }
        ensures { result == (len(items) >= 1 && len(items) <= 5); }
    ;
    """)
    person_ex = Explorer(contract_items(spec_person))
    person_rec = Record((make_session("Ming", asked.contract_sha256, [(q, person_ex.reply(q)) for q in asked.questions]),))
    assert "REVIEW_DISAGREES" in _rules(check(spec_ok, person_rec))


# ---------------------------------------------------------------------------
# 2. Pairwise (2-wise) condition pairing for code-returning functions
# ---------------------------------------------------------------------------

def test_code_returning_2wise_condition_pairing_catches_missing_interaction() -> None:
    base_src = """
    fn triage(tier: u32, vip: bool, urgent: bool, amount: i64) -> u32
        requires { tier <= 2; amount >= 0; }
        ensures {
            result <= 2;
            (result == 0) == (amount > 500 || tier == 2 EXTRA);
            (result == 2) == (!(amount > 500 || tier == 2 EXTRA) && (vip || urgent));
        }
    ;
    """
    base = _load(base_src.replace("EXTRA", ""))
    asked = deck(base)
    ex_base = Explorer(contract_items(base))

    # Sanity: self-consistent answers pass and stay compact
    rec_ok = Record((make_session("Lan", asked.contract_sha256, [(q, ex_base.reply(q)) for q in asked.questions]),))
    assert not _rules(check(base, rec_ok))
    assert len(asked.questions) <= 28

    # Missing 2-condition rule: "tier == 1 && urgent ==> reject (result == 0)"
    with_interaction = _load(base_src.replace("EXTRA", "|| (tier == 1 && urgent)"))
    ex_person = Explorer(contract_items(with_interaction))
    rec_person = Record((make_session("Lan", asked.contract_sha256, [(q, ex_person.reply(q)) for q in asked.questions]),))
    assert "REVIEW_DISAGREES" in _rules(check(base, rec_person))


# ---------------------------------------------------------------------------
# 3. Non-deterministic revision confirmation (Case -> Choice upgrade)
# ---------------------------------------------------------------------------

def test_nondeterministic_revision_upgrades_case_to_choice() -> None:
    v1 = _load("""
    fn adjust(x: i64) -> i64
        requires { 0 <= x && x <= 100; }
        ensures { result == x + 1; }
    ;
    """)
    v2 = _load("""
    fn adjust(x: i64) -> i64
        requires { 0 <= x && x <= 100; }
        ensures { result == x + 1 || result == x + 2; }
    ;
    """)
    ex1 = Explorer(contract_items(v1))
    d1 = deck(v1)
    s1 = make_session("Alice", d1.contract_sha256, [(q, ex1.reply(q)) for q in d1.questions])
    rec1 = Record((s1,))
    assert not _rules(check(v1, rec1))
    # Ensure v1 had at least one accepted Case question
    assert any(isinstance(g.question, Case) and g.answer is not None and g.answer.allowed for g in s1.given)

    # Under revised non-deterministic v2, deck() must upgrade previously deterministic Case into Choice
    d2 = deck(v2, rec1, reviewer="Alice")
    upgraded_choices = [q for q in d2.questions if isinstance(q, Choice)]
    assert upgraded_choices, f"Expected upgraded Choice questions, got {[q.to_dict() for q in d2.questions]}"
    assert d2.follows == [s1.digest]

    # Answering the upgraded Choice in Session 2 (following Session 1) with BOTH outcomes passes!
    ex2 = Explorer(contract_items(v2))
    s2 = make_session("Alice", d2.contract_sha256, [(q, ex2.reply(q)) for q in d2.questions], follows=d2.follows)
    res_v2 = check(v2, Record((s1, s2)))
    assert not _rules(res_v2), res_v2.findings

    # If Session 2 does NOT follow Session 1, the old deterministic Case is NOT superseded -> must FAIL!
    s2_unlinked = make_session("Alice", d2.contract_sha256, [(q, ex2.reply(q)) for q in d2.questions], follows=())
    assert "REVIEW_DISAGREES" in _rules(check(v2, Record((s1, s2_unlinked))))

    # If reviewer rejects the extra outcome in Session 2 (picking only 1 option on Choice), must FAIL!
    narrow_answers = []
    for q in d2.questions:
        ans = ex2.reply(q)
        if isinstance(q, Choice) and ans is not None and len(ans.right) > 1:
            ans = Answer(True, right=frozenset({min(ans.right)}))
        narrow_answers.append((q, ans))
    s2_narrow = make_session("Alice", d2.contract_sha256, narrow_answers, follows=d2.follows)
    assert "REVIEW_DISAGREES" in _rules(check(v2, Record((s1, s2_narrow))))


# ---------------------------------------------------------------------------
# 4. Passphrase-encrypted Ed25519 keys + Key Revocation List
# ---------------------------------------------------------------------------

def test_encrypted_ed25519_key_lifecycle_and_cli(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]) -> None:
    key_path = tmp_path / "builder.key"
    monkeypatch.setenv("ZETA_TEST_KEY_PW", "s3cr3t-passphrase-2027")

    rc = cli_main(["key", "new", str(key_path), "--passphrase-env", "ZETA_TEST_KEY_PW", "--json"])
    assert rc == 0
    created = json.loads(capsys.readouterr().out)
    assert created["encrypted"] is True
    assert "ENCRYPTED PRIVATE KEY" in key_path.read_text(encoding="utf-8")

    # Loading without passphrase must fail cleanly
    with pytest.raises(ReviewError, match="encrypted PEM"):
        Signer(key_path)

    # Loading with wrong passphrase must fail cleanly
    with pytest.raises(ReviewError, match="wrong passphrase"):
        Signer(key_path, passphrase="wrong-password")

    # Loading with right passphrase works and matches `zeta key show --passphrase-env`
    signer = Signer(key_path, passphrase="s3cr3t-passphrase-2027")
    assert signer.public == created["key"]
    rc_show = cli_main(["key", "show", str(key_path), "--passphrase-env", "ZETA_TEST_KEY_PW", "--json"])
    assert rc_show == 0
    shown = json.loads(capsys.readouterr().out)
    assert shown["key"] == created["key"]

    # Missing env var fails cleanly
    monkeypatch.delenv("ZETA_MISSING_PW", raising=False)
    rc_miss = cli_main(["key", "show", str(key_path), "--passphrase-env", "ZETA_MISSING_PW", "--json"])
    assert rc_miss == 1
    capsys.readouterr()


def test_key_revocation_blocks_auditor_and_builder(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    aud_key = tmp_path / "auditor.key"
    bld_key = tmp_path / "builder.key"
    aud_pub = new_key(aud_key, passphrase="aud-pw")
    bld_pub = new_key(bld_key, passphrase="bld-pw")

    spec_src = "fn inc(x: i64) -> i64 requires { 0 <= x && x <= 1000; } ensures { result == x + 1; };\n"
    impl_src = "fn inc(x: i64) -> i64 requires { 0 <= x && x <= 1000; } ensures { result == x + 1; } { return x + 1; }\n"
    spec_p = tmp_path / "inc.zeta.spec"
    impl_p = tmp_path / "inc.zeta"
    spec_p.write_text(spec_src, encoding="utf-8")
    impl_p.write_text(impl_src, encoding="utf-8")

    # Complete & sign review with encrypted auditor key
    prog = _load(spec_src)
    d = deck(prog)
    ex = Explorer(contract_items(prog))
    sess = sign(make_session("Ming", d.contract_sha256, [(q, ex.reply(q)) for q in d.questions]), Signer(aud_key, passphrase="aud-pw"))
    review_p = tmp_path / "inc.zeta.review.json"
    review_p.write_text(record_text([sess]), encoding="utf-8")

    # Active signers.json (no revoked keys) -> lock with review, then passes build and receipt verify
    signers_doc = {
        "schema_version": SIGNERS_VERSION,
        "min_reviewers": 1,
        "auditors": {"Ming": [aud_pub]},
        "builders": {"ci": [bld_pub]},
    }
    signers_p = tmp_path / "signers.json"
    signers_p.write_text(json.dumps(signers_doc, indent=2), encoding="utf-8")
    signers = load_signers(signers_p)

    rc_lock = cli_main(["lock", str(spec_p), "--review", str(review_p), "--signers", str(signers_p)])
    assert rc_lock == 0
    lock_p = tmp_path / "inc.zeta.lock.json"

    assert not authenticate(Record((sess,)), signers)
    monkeypatch.setenv("ZETA_BLD_PW", "bld-pw")
    out_py = tmp_path / "inc.py"
    receipt_p = tmp_path / "inc.py.receipt.json"
    rep = build_verified(
        spec_p, lock_p, impl_p, "python", out_py,
        plugins=PluginConfig(
            plugins=("human-review", "receipt"),
            review_paths=(review_p,),
            signers_path=signers_p,
            receipt_path=receipt_p,
            sign_key_path=bld_key,
            sign_key_passphrase_env="ZETA_BLD_PW",
        ),
    )
    assert rep.passed, rep.to_dict()
    findings, _ = verify_receipt(receipt_p, signature_path(receipt_p), signers, {"artifact": out_py})
    assert not findings, findings

    # 1. Revoke auditor key -> authenticate(), check(), and verify_receipt() ALL fail with *_KEY_REVOKED
    rev_aud_p = tmp_path / "signers_rev_aud.json"
    rev_aud_p.write_text(json.dumps({**signers_doc, "revoked": [aud_pub]}, indent=2), encoding="utf-8")
    rev_aud = load_signers(rev_aud_p)
    assert any(f.rule == "REVIEW_KEY_REVOKED" for f in authenticate(Record((sess,)), rev_aud))
    assert "REVIEW_KEY_REVOKED" in _rules(check(prog, Record((sess,)), signers=rev_aud))
    rf_aud, _ = verify_receipt(receipt_p, signature_path(receipt_p), rev_aud, {"artifact": out_py}, record=Record((sess,)))
    assert any(f.rule == "REVIEW_KEY_REVOKED" for f in rf_aud)

    # 2. Revoke builder key -> builder_problem() AND verify_receipt() fail with RECEIPT_KEY_REVOKED
    rev_bld_p = tmp_path / "signers_rev_bld.json"
    rev_bld_p.write_text(json.dumps({**signers_doc, "revoked": [bld_pub]}, indent=2), encoding="utf-8")
    rev_bld = load_signers(rev_bld_p)
    prob = builder_problem(Signer(bld_key, passphrase="bld-pw"), rev_bld)
    assert prob is not None and "revoked" in prob
    rf_bld, _ = verify_receipt(receipt_p, signature_path(receipt_p), rev_bld, {"artifact": out_py})
    assert any(f.rule == "RECEIPT_KEY_REVOKED" for f in rf_bld)
