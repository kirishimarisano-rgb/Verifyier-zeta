"""From the people who reviewed a contract to the file that runs: signing a receipt, and checking the whole chain.

    auditors sign answers -> the answers imply the contract -> the lockfile pins contract and answers
    -> the build proves the code and writes a receipt -> the build system signs the receipt

`zeta receipt verify` starts at the other end. It needs the artifact, the receipt, its signature and a signers file
that came from somewhere safe. Nothing in the repository can stand in for a missing link.

One attack leaves every signature intact: putting an old contract back, together with its old answers. Only somebody who
remembers something can notice that. `--after` compares with the last receipt that was accepted: answers are never deleted,
so everything that was signed then must still be there.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any, Optional

from zeta.cases import strict_json
from zeta.keys import RECEIPT_DOMAIN, Signer, Signers, valid
from zeta.plugins import Finding
from zeta.receipt import RECEIPT_SCHEMA_VERSION
from zeta.registry import ReviewError
from zeta.review import Record, authenticate

SIGNATURE_VERSION = "zeta-receipt-signature-v0.3"


def signature_path(receipt: Path) -> Path:
    return receipt.with_name(receipt.name + ".sig.json")


def signature_text(receipt: str, signer: Signer) -> str:
    data = receipt.encode("utf-8")
    return json.dumps({"schema_version": SIGNATURE_VERSION, "receipt_sha256": hashlib.sha256(data).hexdigest(), "key": signer.public,
                       "signature": signer.sign(RECEIPT_DOMAIN, data)}, indent=2) + "\n"


def builder_problem(signer: Signer, signers: Optional[Signers]) -> Optional[str]:
    """Why this key must not sign receipts here, if the signers file is known at build time."""
    if signers is None or signers.builder_of(signer.public) is not None:
        return None
    return f"The key {signer.public} is not listed as a builder in {signers.path.name}"


def _read(path: Path) -> bytes:
    try:
        return path.read_bytes()
    except OSError as exc:
        raise ReviewError(f"Cannot read {path}: {exc.strerror or exc}") from exc


def _document(data: bytes, path: Path, version: str) -> dict[str, Any]:
    try:
        document = strict_json(data.decode("utf-8"))
    except ValueError as exc:
        raise ReviewError(f"{path} is not valid JSON: {exc}") from exc
    if not isinstance(document, dict) or document.get("schema_version") != version:
        raise ReviewError(f"{path} must have schema_version {version!r}")
    return document


def _authentic(path: Path, sig_path: Path, signers: Signers) -> tuple[list[Finding], dict[str, Any], Optional[str]]:
    """What the receipt says and who signed it, or the reasons not to read it."""
    data = _read(path)
    signature = _document(_read(sig_path), sig_path, SIGNATURE_VERSION)
    findings = []
    key, value = signature.get("key"), signature.get("signature")
    builder = signers.builder_of(key) if isinstance(key, str) else None
    if builder is None:
        findings.append(Finding("ERROR", "RECEIPT_UNKNOWN_KEY", f"{path.name} is not signed with the key of a builder in the signers file"))
    if not isinstance(key, str) or not isinstance(value, str) or not valid(key, value, RECEIPT_DOMAIN, data) \
            or signature.get("receipt_sha256") != hashlib.sha256(data).hexdigest():
        findings.append(Finding("ERROR", "RECEIPT_SIGNATURE_INVALID", f"The signature does not belong to {path.name}"))
    return findings, {} if findings else _document(data, path, RECEIPT_SCHEMA_VERSION), builder


def _review_in(receipt: dict[str, Any]) -> dict[str, Any]:
    """The one successful review that the build checked, or nothing."""
    reviews = [p for p in receipt.get("plugins", []) if isinstance(p, dict) and p.get("name") == "human-review" and p.get("status") == "PASS"]
    return reviews[0].get("details", {}) if len(reviews) == 1 else {}


def _answers_in(review: dict[str, Any]) -> dict[str, str]:
    """Fingerprint of every session of answers -> who gave them."""
    return {digest: str(r.get("name")) for r in review.get("reviewers", []) for digest in r.get("sessions", [])}


def verify_receipt(receipt_path: Path, sig_path: Path, signers: Signers, files: dict[str, Path], record: Optional[Record] = None,
                   after: Optional[Path] = None) -> tuple[list[Finding], dict[str, Any]]:
    """`files` maps artifact, spec, lock and impl to the files to compare. The artifact has to be there."""
    assert "artifact" in files
    findings, receipt, builder = _authentic(receipt_path, sig_path, signers)
    if findings:
        return findings, {}  # nothing the receipt says is worth reading

    def fail(rule: str, message: str) -> None:
        findings.append(Finding("ERROR", rule, message))

    if receipt.get("status") != "VERIFIED":
        fail("RECEIPT_NOT_VERIFIED", f"The receipt says {receipt.get('status')!r}")
    for label, path in files.items():
        actual = hashlib.sha256(_read(path)).hexdigest()
        if actual != receipt.get(f"{label}_sha256"):
            fail("RECEIPT_FILE_MISMATCH", f"{label}: {path.name} is not the file the receipt is about")
    review = _review_in(receipt)
    complete = [r for r in review.get("reviewers", []) if r.get("complete") is True]
    if not review:
        fail("RECEIPT_NOT_REVIEWED", "The build did not check a review of the contract")
    elif review.get("signers_sha256") != signers.sha256:
        fail("RECEIPT_NOT_REVIEWED", "The review was checked against another signers file, or without one")
    elif review.get("contract_sha256") != receipt.get("contract_sha256"):
        fail("RECEIPT_NOT_REVIEWED", "The review is about another contract")
    elif len(complete) < signers.min_reviewers:
        fail("RECEIPT_NOT_REVIEWED", f"{len(complete)} complete review(s), {signers.min_reviewers} required")
    if record is not None:
        if record.sha256 != review.get("record_sha256"):
            fail("RECEIPT_FILE_MISMATCH", "review: these are not the answers the receipt is about")
        findings += authenticate(record, signers)
    if after is not None:
        problems, older, _ = _authentic(after, signature_path(after), signers)
        findings += problems
        remembered = _answers_in(_review_in(older))
        if not problems and not remembered:
            fail("RECEIPT_ROLLBACK", f"{after.name} names no review, so nothing can be compared with it")
        if missing := remembered.keys() - _answers_in(review).keys():
            people = ", ".join(sorted({remembered[digest] for digest in missing}))
            fail("RECEIPT_ROLLBACK", f"{len(missing)} signed session(s) of answers by {people} were there in {after.name} and are gone. This may be an older contract")
    return findings, {"builder": builder, "target": receipt.get("target"), "contract_sha256": receipt.get("contract_sha256"),
                      "artifact_sha256": receipt.get("artifact_sha256"), "reviewers": [r.get("name") for r in complete]}
