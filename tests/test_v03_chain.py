"""v0.3: the chain from signed answers to a signed receipt. Every link that is cut or forged has to be noticed."""

from __future__ import annotations

import hashlib
import json
import shutil

import pytest

from v03_shared import ACCOUNT, BODY, SPEC, all_rules, ideal, pems, project, questions, run, session, write_signers  # noqa: F401
from zeta.chain import signature_text
from zeta.keys import load_signers
from zeta.review import record_text, sign


@pytest.fixture
def built(project, tmp_path, capsys):
    p = {**project, "artifact": tmp_path / "account.py", "receipt": tmp_path / "account.receipt.json", "sig": tmp_path / "account.receipt.json.sig.json"}
    assert run(capsys, "lock", p["spec"], "--review", p["review"], "--signers", p["signers"])[0] == 0
    code, out = run(capsys, *build(p), "--sign-key", tmp_path / "ci.pem")
    assert code == 0 and p["sig"].exists() and str(p["sig"]) in out["receipt_files"]
    return p


def build(p, *options) -> list:
    return ["build", "--spec", p["spec"], "--lock", p["lock"], "--impl", p["impl"], "--target", "python", "-o", p["artifact"],
            "--review", p["review"], "--signers", p["signers"], "--receipt", p["receipt"], *options]


def verify(capsys, p, *options) -> tuple[int, dict]:
    return run(capsys, "receipt", "verify", p["receipt"], "--signers", p["signers"], "--artifact", p["artifact"], *options)


def resign(p, pems, name: str = "ci", change=None) -> None:
    """Rewrite the receipt and sign it with some key."""
    text = p["receipt"].read_text(encoding="utf-8")
    if change is not None:
        document = json.loads(text)
        change(document)
        text = json.dumps(document)
        p["receipt"].write_text(text, encoding="utf-8", newline="\n")
    p["sig"].write_text(signature_text(text, pems[name]), encoding="utf-8")


def test_an_untouched_chain_is_accepted(built, capsys):
    p = built
    code, out = verify(capsys, p, "--spec", p["spec"], "--lock", p["lock"], "--impl", p["impl"], "--review", p["review"],
                       "--signers-sha256", load_signers(p["signers"]).sha256)
    assert code == 0 and out["builder"] == "ci" and out["reviewers"] == ["Ming"] and out["checked_files"] == ["artifact", "impl", "lock", "spec"]


def test_the_signature_file_names_the_receipt_it_belongs_to(built, capsys):
    path = built["receipt"].with_name(built["receipt"].name + ".sig.json")
    signature = json.loads(path.read_text(encoding="utf-8"))
    signature["receipt_sha256"] = "0" * 64  # the signature itself is still right
    path.write_text(json.dumps(signature), encoding="utf-8")
    code, out = verify(capsys, built)
    assert code == 1 and all_rules(out) == {"RECEIPT_SIGNATURE_INVALID"}


def test_an_edited_receipt_with_a_fresh_fingerprint_is_noticed(built, capsys):
    data = built["receipt"].read_text(encoding="utf-8").replace('"obligations_proved": ', '"obligations_proved": 1', 1).encode("utf-8")
    built["receipt"].write_bytes(data)
    path = built["receipt"].with_name(built["receipt"].name + ".sig.json")
    signature = json.loads(path.read_text(encoding="utf-8"))
    signature["receipt_sha256"] = hashlib.sha256(data).hexdigest()  # anybody can do that; signing it again needs the key
    path.write_text(json.dumps(signature), encoding="utf-8")
    code, out = verify(capsys, built)
    assert code == 1 and all_rules(out) == {"RECEIPT_SIGNATURE_INVALID"}


@pytest.mark.parametrize("label", ["artifact", "spec", "lock", "impl"])
def test_an_edited_file_is_noticed(built, capsys, label):
    built[label].write_bytes(built[label].read_bytes() + b" ")
    code, out = verify(capsys, built, *(() if label == "artifact" else (f"--{label}", built[label])))
    assert code == 1 and all_rules(out) == {"RECEIPT_FILE_MISMATCH"}


def test_an_edited_receipt_is_noticed(built, capsys):
    text = built["receipt"].read_text(encoding="utf-8")
    built["receipt"].write_text(text.replace('"obligations_proved": ', '"obligations_proved": 1', 1), encoding="utf-8")
    code, out = verify(capsys, built)
    assert code == 1 and all_rules(out) == {"RECEIPT_SIGNATURE_INVALID"} and "artifact_sha256" not in out


@pytest.mark.parametrize("name, rule", [("thief", {"RECEIPT_UNKNOWN_KEY"}), ("ming", {"RECEIPT_UNKNOWN_KEY"})])
def test_only_a_builder_can_sign_a_receipt(built, pems, capsys, name, rule):
    resign(built, pems, name)
    code, out = verify(capsys, built)
    assert code == 1 and all_rules(out) == rule


@pytest.mark.parametrize("change", [
    lambda d: d.update(plugins=[p for p in d["plugins"] if p["name"] != "human-review"]),
    lambda d: next(p for p in d["plugins"] if p["name"] == "human-review").update(status="FAIL"),
    lambda d: next(p for p in d["plugins"] if p["name"] == "human-review")["details"].update(signers_sha256=None),
    lambda d: next(p for p in d["plugins"] if p["name"] == "human-review")["details"].update(contract_sha256="0" * 64),
    lambda d: next(p for p in d["plugins"] if p["name"] == "human-review")["details"]["reviewers"][0].update(complete=False),
])
def test_a_builder_cannot_vouch_for_a_missing_review(built, pems, capsys, change):
    resign(built, pems, change=change)
    code, out = verify(capsys, built)
    assert code == 1 and all_rules(out) == {"RECEIPT_NOT_REVIEWED"}


def test_a_build_without_a_review_is_called_that(built, pems, capsys):
    """The reason has to be the real one, not a complaint about the signers file."""
    resign(built, pems, change=lambda d: d.update(plugins=[]))
    assert ["did not check a review" in e["message"] for e in verify(capsys, built)[1]["errors"]] == [True]


def test_a_receipt_must_say_verified(built, pems, capsys):
    resign(built, pems, change=lambda d: d.update(status="PASS"))
    assert all_rules(verify(capsys, built)[1]) == {"RECEIPT_NOT_VERIFIED"}
    resign(built, pems, change=lambda d: d.update(schema_version="x"))
    assert all_rules(verify(capsys, built)[1]) == {"REVIEW_INVALID"}


def test_other_answers_are_noticed_although_they_are_signed(built, tmp_path, questions, pems, capsys):
    other = tmp_path / "other.zeta.review.json"
    other.write_text(record_text([sign(ideal(SPEC, questions, "Lan"), pems["lan"])]), encoding="utf-8")
    assert all_rules(verify(capsys, built, "--review", other)[1]) == {"RECEIPT_FILE_MISMATCH"}


def test_a_review_from_elsewhere_is_noticed(built, tmp_path, session, capsys):
    other = tmp_path / "other.zeta.review.json"
    other.write_text(record_text([session]), encoding="utf-8")  # the same answers, without the signature
    assert all_rules(verify(capsys, built, "--review", other)[1]) == {"REVIEW_UNSIGNED"}


def test_missing_or_broken_parts_fail(built, tmp_path, capsys):
    assert all_rules(verify(capsys, built, "--signers-sha256", "0" * 64)[1]) == {"REVIEW_INVALID"}
    assert all_rules(verify(capsys, built, "--sig", tmp_path / "none.json")[1]) == {"REVIEW_INVALID"}
    built["sig"].write_text("{}", encoding="utf-8")
    assert all_rules(verify(capsys, built)[1]) == {"REVIEW_INVALID"}
    built["artifact"].unlink()
    assert verify(capsys, built)[0] == 1


def test_the_build_refuses_a_key_that_is_not_a_builders(project, tmp_path, capsys):
    p = {**project, "artifact": tmp_path / "a.py", "receipt": tmp_path / "a.json"}
    assert run(capsys, "lock", p["spec"], "--review", p["review"], "--signers", p["signers"])[0] == 0
    for name in ("thief", "ming"):
        code, out = run(capsys, *build(p), "--sign-key", tmp_path / f"{name}.pem")
        assert code == 1 and all_rules(out) == {"SIGNING_KEY_REFUSED"} and not p["artifact"].exists() and not p["receipt"].exists()
    for bad in (p["spec"], tmp_path / "none.pem"):
        code, out = run(capsys, *build(p), "--sign-key", bad)
        assert code == 1 and all_rules(out) == {"REVIEW_INVALID"} and not p["artifact"].exists()


def test_a_signature_needs_a_receipt_and_a_free_path(project, tmp_path, capsys):
    p = {**project, "artifact": tmp_path / "a.py", "receipt": tmp_path / "a.json"}
    assert run(capsys, "lock", p["spec"])[0] == 0
    plain = ["build", "--spec", p["spec"], "--lock", p["lock"], "--impl", p["impl"], "--target", "python", "-o"]
    assert all_rules(run(capsys, *plain, p["artifact"], "--sign-key", tmp_path / "ci.pem")[1]) == {"PLUGIN_CONFIG_INVALID"}
    key = shutil.copy(tmp_path / "ci.pem", tmp_path / "copy.pem")
    before = (tmp_path / "copy.pem").read_bytes()
    assert all_rules(run(capsys, *plain, key, "--receipt", p["receipt"], "--sign-key", key)[1]) == {"OUTPUT_OVERWRITES_INPUT"}
    assert (tmp_path / "copy.pem").read_bytes() == before
    assert all_rules(run(capsys, *plain, tmp_path / "a.json.sig.json", "--receipt", p["receipt"], "--sign-key", key)[1]) == {"OUTPUT_PATHS_COLLIDE"}


def test_a_failed_build_signs_nothing(project, tmp_path, capsys):
    p = {**project, "artifact": tmp_path / "a.py", "receipt": tmp_path / "a.json"}
    assert run(capsys, "lock", p["spec"], "--review", p["review"], "--signers", p["signers"])[0] == 0
    p["impl"].write_text(ACCOUNT + BODY.replace("return false", "return true"), encoding="utf-8")
    code, _ = run(capsys, *build(p), "--sign-key", tmp_path / "ci.pem")
    assert code == 1 and not [x for x in tmp_path.iterdir() if x.name.startswith("a.")]


def test_the_private_key_never_shows_up(built, tmp_path):
    secret = "".join((tmp_path / "ci.pem").read_text(encoding="utf-8").splitlines()[1:-1])
    for path in tmp_path.iterdir():
        if path.suffix != ".pem":
            assert secret not in path.read_text(encoding="utf-8") and "ci.pem" not in path.read_text(encoding="utf-8")


# ---------------------------------------------------------------------------
# Putting an old contract back, with its old and genuine signatures
# ---------------------------------------------------------------------------


@pytest.fixture
def releases(built, tmp_path, questions, pems, capsys):
    """Release 1 was reviewed by Ming. For release 2, Lan answered too."""
    lan = tmp_path / "lan.json"
    lan.write_text(record_text([sign(ideal(SPEC, questions, "Lan"), pems["lan"])]), encoding="utf-8")
    p = {**built, "artifact": tmp_path / "second.py", "receipt": tmp_path / "second.receipt.json", "sig": tmp_path / "second.receipt.json.sig.json"}
    assert run(capsys, "lock", p["spec"], "--review", p["review"], "--review", lan, "--signers", p["signers"])[0] == 0
    assert run(capsys, *build(p, "--review", lan), "--sign-key", tmp_path / "ci.pem")[0] == 0
    return built, p


def test_going_forward_is_fine_and_going_back_is_not(releases, capsys):
    first, second = releases
    assert verify(capsys, first)[0] == verify(capsys, second)[0] == 0  # both are genuine
    assert verify(capsys, second, "--after", first["receipt"])[0] == 0
    assert verify(capsys, second, "--after", second["receipt"])[0] == 0
    code, out = verify(capsys, first, "--after", second["receipt"])
    assert code == 1 and all_rules(out) == {"RECEIPT_ROLLBACK"} and "Lan" in out["errors"][0]["message"]


def test_the_older_receipt_has_to_be_genuine_too(releases, pems, capsys):
    first, second = releases
    resign(first, pems, change=lambda d: next(p for p in d["plugins"] if p["name"] == "human-review")["details"]["reviewers"].clear())
    assert all_rules(verify(capsys, second, "--after", first["receipt"])[1]) == {"RECEIPT_ROLLBACK"}  # nothing to compare with
    resign(first, pems, name="ming")
    assert "RECEIPT_UNKNOWN_KEY" in all_rules(verify(capsys, second, "--after", first["receipt"])[1])
    first["receipt"].write_bytes(first["receipt"].read_bytes() + b" ")
    assert "RECEIPT_SIGNATURE_INVALID" in all_rules(verify(capsys, second, "--after", first["receipt"])[1])
