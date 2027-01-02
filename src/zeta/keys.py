"""Ed25519 signatures for reviews and receipts, and the signers file that says whose signatures count.

    {
      "schema_version": "zeta-signers-v0.3",
      "min_reviewers": 2,
      "auditors": {"Ming": ["<public key>"], "Lan": ["<public key>"]},
      "builders": {"ci": ["<public key>"]}
    }

An auditor's key approves answers, a builder's key vouches for a receipt, and no key can do both. The signers file
is as sensitive as the keys: whoever can replace it decides who is trusted. Pin its fingerprint outside the
repository (--signers-sha256).

The `cryptography` package is only needed here. Without it every signature counts as unverifiable, which fails.
"""

from __future__ import annotations

import os
import unicodedata
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from zeta.anticheat import sha256_canonical
from zeta.cases import strict_json
from zeta.registry import ReviewError

SIGNERS_VERSION = "zeta-signers-v0.3"
REVIEW_DOMAIN = b"zeta-review-v0.3\n"  # a signature for one purpose must be worthless for the other
RECEIPT_DOMAIN = b"zeta-receipt-v0.3\n"


def _ed25519() -> tuple[Any, Any]:
    try:
        from cryptography.hazmat.primitives import serialization
        from cryptography.hazmat.primitives.asymmetric import ed25519
    except ImportError as exc:
        raise ReviewError('Signatures need the package "cryptography": pip install "verifyier-zeta[sign]"') from exc
    return ed25519, serialization


def new_key(path: Path) -> str:
    """Write a new private key and return its public key. Never overwrites a file."""
    ed25519, serialization = _ed25519()
    key = ed25519.Ed25519PrivateKey.generate()
    text = key.private_bytes(serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8, serialization.NoEncryption())
    try:
        with open(path, "xb", opener=lambda name, flags: os.open(name, flags, 0o600)) as stream:
            stream.write(text)
    except FileExistsError as exc:
        raise ReviewError(f"{path} already exists; a key is never overwritten") from exc
    except OSError as exc:
        raise ReviewError(f"Cannot write {path}: {exc.strerror or exc}") from exc
    return _public_hex(key)


def _public_hex(private: Any) -> str:
    _, serialization = _ed25519()
    return private.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw).hex()


class Signer:
    def __init__(self, path: Path) -> None:
        ed25519, serialization = _ed25519()
        try:
            key = serialization.load_pem_private_key(path.read_bytes(), password=None)
        except OSError as exc:
            raise ReviewError(f"Cannot read {path}: {exc.strerror or exc}") from exc
        except (ValueError, TypeError) as exc:
            raise ReviewError(f"{path} is not an unencrypted PEM private key") from exc
        if not isinstance(key, ed25519.Ed25519PrivateKey):
            raise ReviewError(f"{path} is not an Ed25519 key")
        self._key, self.public = key, _public_hex(key)

    def sign(self, domain: bytes, data: bytes) -> str:
        return self._key.sign(domain + data).hex()


def valid(public: str, signature: str, domain: bytes, data: bytes) -> bool:
    ed25519, _ = _ed25519()
    from cryptography.exceptions import InvalidSignature

    try:
        ed25519.Ed25519PublicKey.from_public_bytes(bytes.fromhex(public)).verify(bytes.fromhex(signature), domain + data)
    except (InvalidSignature, ValueError):
        return False
    return True


def _invisible(c: str) -> bool:
    # Default-ignorable characters outside Cf, plus blank cells and controls.
    n = ord(c)
    return (unicodedata.category(c) in {"Cf", "Cc", "Cs"}
            or n in {0x034F, 0x2800, 0x3164, 0xFFA0}
            or 0x115F <= n <= 0x1160 or 0x17B4 <= n <= 0x17B5
            or 0x180B <= n <= 0x180F or 0xFE00 <= n <= 0xFE0F
            or 0x2060 <= n <= 0x206F or 0xFFF0 <= n <= 0xFFF8
            or 0xE0000 <= n <= 0xE0FFF)


def person(name: str) -> str:
    """Names that look alike to a reader are the same name: one person must not count twice because of another keyboard."""
    visible = "".join(c for c in unicodedata.normalize("NFKC", name) if not _invisible(c))
    return " ".join(unicodedata.normalize("NFKC", visible.casefold()).split())


@dataclass(frozen=True)
class Signers:
    path: Path
    data: bytes
    sha256: str
    min_reviewers: int
    auditors: dict[str, frozenset[str]]  # by person(name)
    builders: dict[str, frozenset[str]]

    def builder_of(self, key: str) -> str | None:
        return next((name for name, keys in self.builders.items() if key in keys), None)


def load_signers(path: Path, expected_sha256: str | None = None) -> Signers:
    def expect(condition: bool, message: str) -> None:
        if not condition:
            raise ReviewError(f"{path}: {message}")

    try:
        data = path.read_bytes()
        document = strict_json(data.decode("utf-8-sig"))
    except OSError as exc:
        raise ReviewError(f"Cannot read {path}: {exc.strerror or exc}") from exc
    except ValueError as exc:
        raise ReviewError(f"{path} is not a valid signers file: {exc}") from exc
    expect(isinstance(document, dict) and document.keys() == {"schema_version", "min_reviewers", "auditors", "builders"},
           "must have exactly the keys schema_version, min_reviewers, auditors and builders")
    expect(document["schema_version"] == SIGNERS_VERSION, f"unsupported schema_version {document['schema_version']!r}; expected {SIGNERS_VERSION!r}")
    sha256 = sha256_canonical(document)
    expect(expected_sha256 is None or sha256 == expected_sha256.strip().lower(), f"the fingerprint is {sha256}, not the expected {expected_sha256}")
    seen: set[str] = set()
    roles: dict[str, dict[str, frozenset[str]]] = {}
    for role in ("auditors", "builders"):
        names = document[role]
        expect(isinstance(names, dict), f"{role} must be an object")
        roles[role] = {}
        for name, keys in names.items():
            expect(bool(person(name)) and person(name) not in roles[role], f"{role}: {name!r} is empty or appears twice")
            expect(isinstance(keys, list) and bool(keys) and all(
                isinstance(k, str) and len(k) == 64 and set(k) <= set("0123456789abcdef") for k in keys),
                f"{role}: {name!r} needs a list of public keys (64 lower-case hexadecimal digits each)")
            expect(len(set(keys)) == len(keys) and not seen & set(keys), f"{role}: a key of {name!r} is used twice")
            seen |= set(keys)
            roles[role][person(name)] = frozenset(keys)
    least = document["min_reviewers"]
    expect(isinstance(least, int) and not isinstance(least, bool) and 1 <= least <= len(roles["auditors"]),
           "min_reviewers must be at least 1 and at most the number of auditors")
    return Signers(path, data, sha256, least, roles["auditors"], roles["builders"])
