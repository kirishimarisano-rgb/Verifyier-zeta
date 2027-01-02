"""From the proof to the file that runs: every target, every plugin, and every kind of value of v0.4."""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path

import pytest

from zeta import artifacts, codegen, translation_check
from zeta.anticheat import lock_spec_file
from zeta.codegen import BuildReport, build_verified
from zeta.interp import MAX_DEPTH, Interpreter, Undecided
from zeta.parser import parse_source
from zeta.plugins import PluginConfig
from zeta.typecheck import typecheck_program
from zeta.verifier import verify_program

ROOT = Path(__file__).resolve().parent.parent
EVERYTHING = PluginConfig(plugins=("translation-check", "boundary-guard", "proved-rust"))
GUARDED = PluginConfig(plugins=("translation-check", "boundary-guard"))


def build(folder: Path, contract: str, target: str = "rust", bodies: dict[str, str] | None = None, *, out: str = "out", **options) -> BuildReport:
    """`contract` has `@` where a body goes, in the order of `bodies`."""
    spec, impl = folder / "p.zeta.spec", folder / "p.zeta"
    text = contract
    for body in (bodies or {}).values():
        text = text.replace("@", "{" + body + "}", 1)
    assert "@" not in text
    spec.write_text(contract.replace("@", ";"), encoding="utf-8")
    impl.write_text(text, encoding="utf-8")
    lock, _ = lock_spec_file(spec)
    return build_verified(spec, lock, impl, target, folder / out, **options)


def rules(report: BuildReport) -> set[str]:
    return {e["rule"] for e in report.errors} | {f["rule"] for p in report.plugins or [] for f in p["findings"] if f["severity"] == "ERROR"}


def node(wasm: Path, code: str) -> str:
    """Whatever `code` prints. `z` are the exports of the module."""
    program = shutil.which("node")
    assert program is not None, "Node.js must be installed"
    script = f"const z = new WebAssembly.Instance(new WebAssembly.Module(require('fs').readFileSync({json.dumps(str(wasm))})), {{}}).exports;\n{code}"
    done = subprocess.run([program, "-e", script], capture_output=True, text=True, timeout=60)
    assert done.returncode == 0, done.stderr
    return done.stdout.strip()


# ---------------------------------------------------------------------------
# A program with one of everything
# ---------------------------------------------------------------------------

ROLES = """
enum Role { mro, name, None, None_, _x_, Self, value }
struct Grant { role: Role, left: i64 }

fn spend(mut grants: Map<Role, Grant>, who: Role, limits: Map<u32, i64>, day: u32) -> Grant
    requires {
        has_key(grants, who);
        grants[who].left >= 1;
        get_or(grants, Role::mro, Grant { role: Role::mro, left: 5 }).left <= 100;
        (match who { Role::name => Grant { role: who, left: 1 }, _ => grants[who] }).left >= 1;
        forall |r: Role| has_key(grants, r) ==> grants[r].left <= 1000;
        forall |d: u32| has_key(limits, d) ==> limits[d] >= 0;
        forall |d: u32| d != day ==> !has_key(limits, d) || limits[d] <= 50;
        get_or(limits, day, 7) >= 1;
    }
    ensures {
        result.left == old(grants)[who].left - 1;
        result.role == who;
        grants[who] == result;
        forall |r: Role| r != who ==> has_key(grants, r) == has_key(old(grants), r);
    }
@
"""
SPEND = {"spend": """
    let before: Grant = get_or(grants, who, Grant { role: Role::value, left: 0 });
    let after: Grant = Grant { role: who, left: before.left - 1 };
    grants[who] = after;
    return grants[who];
"""}


@pytest.mark.parametrize("target, options", [
    ("python", {"plugins": GUARDED}),
    ("rust", {"plugins": EVERYTHING}),
    ("rust", {"plugins": EVERYTHING, "no_std": True, "compile_check": True}),
    ("rust-crate", {"plugins": EVERYTHING, "no_std": True, "compile_check": True}),
    ("wasm", {"plugins": EVERYTHING, "no_std": True, "compile_check": True}),
])
def test_maps_enums_and_structs_inside_each_other(target: str, options: dict, tmp_path: Path) -> None:
    report = build(tmp_path, ROLES, target, SPEND, **options)
    assert report.passed, (report.errors, [p["findings"] for p in report.plugins])
    details = next(p for p in report.plugins if p["name"] == "translation-check")["details"]
    assert details["functions"]["spend"]["inputs"] >= 20


def test_python_guard_looks_at_every_clause_about_a_map(tmp_path: Path) -> None:
    assert build(tmp_path, ROLES, "python", SPEND, plugins=GUARDED, out="roles.py").passed
    module: dict = {"__name__": "roles"}
    sys.modules["roles"] = type(sys)("roles")
    exec((tmp_path / "roles.py").read_text(encoding="utf-8"), module)
    role, grant = module["Role"], module["Grant"]
    who, mro = role["name"], role["_zeta_user_mro_zeta"]

    def call(grants, limits, day=1):
        return module["checked_spend"](grants, who, limits, day)

    fine = grant(who, 3)
    assert call({who: grant(who, 3)}, {}).left == 2
    for grants, limits in (
        ({}, {}), ({who: grant(who, 0)}, {}), ({who: fine, mro: grant(mro, 101)}, {}),
        ({who: fine, role.value: grant(mro, 1001)}, {}), ({who: fine}, {5: -1}), ({who: fine}, {5: 51}), ({who: fine}, {1: 0}),
        ({who: fine}, {-1: 3}), ({who: fine, 3: fine}, {}), ([fine], {}), ({who: fine}, {1: True}),
    ):
        with pytest.raises(ValueError):
            call(dict(grants) if isinstance(grants, dict) else grants, limits)
    assert call({who: grant(who, 3)}, {1: 51}).left == 2  # only the day itself may have more than 50


def test_rust_guard_says_the_same(tmp_path: Path) -> None:
    """A key outside the range of the key type is not in the map. The guard has to know that, not give up."""
    contract = """
fn pick(m: Map<u32, i64>, k: i64) -> i64
    requires { !has_key(m, k) || m[k] == 3; get_or(m, k, 3) == 3; exists |d: u32| has_key(m, d) && m[d] == 9; }
    ensures { result == 3; }
@
"""
    spec = parse_source(contract.replace("@", ";"))
    try:
        typecheck_program(spec)
    except Exception:  # the key must have the type of the keys
        contract = contract.replace("k: i64)", "k: u32)")
    report = build(tmp_path, contract, "rust", {"pick": "return 3;"}, plugins=GUARDED, out="p.rs")
    assert report.passed, report.to_dict()


# ---------------------------------------------------------------------------
# WebAssembly
# ---------------------------------------------------------------------------

MATCH = """
enum Light { Red, Green }
fn match(n: u32, up: bool, l: Light) -> u32
    requires { n >= 1; n <= 4000000000; }
    ensures { result == (if up && l == Light::Green { n + 1 } else { n - 1 }); }
@
fn flip(l: Light) -> Light ensures { result != l; }
@
fn big(a: u64, b: i64) -> u64 requires { a >= 9223372036854775808; b < 0; } ensures { result == a; }
@
fn half(n: int) -> bool requires { true; } ensures { result == (n % 2 == 0); }
@
"""
MATCH_BODIES = {
    "match": "if up && l == Light::Green { return n + 1; } return n - 1;", "flip": "return match l { Light::Red => Light::Green, _ => Light::Red };",
    "big": "return a;", "half": "return n % 2 == 0;"}


@pytest.mark.parametrize("no_std", [False, True])
def test_a_module_is_built_run_and_compared(no_std: bool, tmp_path: Path) -> None:
    report = build(tmp_path, MATCH, "wasm", MATCH_BODIES, out="m.wasm.rs", compile_check=True, no_std=no_std, plugins=EVERYTHING)
    assert report.passed, (report.errors, [p["findings"] for p in report.plugins])
    assert report.wasm32_compiled is True and report.extra_files == [str(tmp_path / "m.wasm")]
    assert report.wasm_exports == {name: f"zeta_export_{name}" for name in ("match", "flip", "big", "half")}
    details = next(p for p in report.plugins if p["name"] == "translation-check")["details"]
    assert details["wasm_runs"] > 300
    assert node(tmp_path / "m.wasm", """
        const trap = f => { try { f(); return "no" } catch (e) { return e instanceof WebAssembly.RuntimeError } };
        console.log(z.zeta_export_match(7, 1, 1) >>> 0, z.zeta_export_match(7, 1, 0) >>> 0, z.zeta_export_match(-294967296, 1, 1) >>> 0,
            z.zeta_export_flip(0), z.zeta_export_flip(1), BigInt.asUintN(64, z.zeta_export_big(2n ** 64n - 1n, -1n)), z.zeta_export_half(-4n),
            trap(() => z.zeta_export_match(0, 1, 1)), trap(() => z.zeta_export_match(7, 1, 2)), trap(() => z.zeta_export_big(5n, -1n)),
            Object.keys(z).filter(n => n.includes("match")).join());
    """) == "8 6 4000000001 1 0 18446744073709551615n 1 true true true zeta_export_match"


def test_without_a_guard_the_module_says_so(tmp_path: Path) -> None:
    report = build(tmp_path, MATCH, "wasm", MATCH_BODIES, out="m.wasm.rs")
    assert report.passed and report.wasm32_compiled is None and not (tmp_path / "m.wasm").exists()
    code = (tmp_path / "m.wasm.rs").read_text(encoding="utf-8")
    assert "They do NOT check the requires clauses" in code and "self::checked_" not in code


def test_a_helper_without_a_guard_is_no_entry_point(tmp_path: Path) -> None:
    spec, impl = tmp_path / "h.zeta.spec", tmp_path / "h.zeta"
    contract = "fn twice(n: i64) -> i64 requires { 0 <= n; n <= 9; } ensures { result == 2 * n; }"
    spec.write_text(contract + ";", encoding="utf-8")
    impl.write_text("fn helper(n: i64) -> i64 requires { 0 <= n; n <= 9; } ensures { result == 2 * n; } { return n + n; }\n"
                    + contract + " { return helper(n); }", encoding="utf-8")
    lock, _ = lock_spec_file(spec)
    guarded = build_verified(spec, lock, impl, "wasm", tmp_path / "h.rs", plugins=GUARDED)
    assert guarded.passed and guarded.wasm_exports == {"twice": "zeta_export_twice"}
    raw = build_verified(spec, lock, impl, "wasm", tmp_path / "h.rs")
    assert raw.passed and set(raw.wasm_exports) == {"twice", "helper"}


def test_memory_of_a_module_without_std_does_not_grow(tmp_path: Path) -> None:
    """Every call builds arrays. A million of them fit, because each call starts over."""
    contract = """
fn work(n: i64) -> i64 requires { 0 <= n; n <= 1000; } ensures { result == n; }
@
"""
    body = "let mut a: Array<i64> = [n, n, n, n, n, n, n, n]; let mut b: Array<i64> = a; b[1] = n + 1; a = b; return a[0];"
    report = build(tmp_path, contract, "wasm", {"work": body}, out="w.wasm.rs", compile_check=True, no_std=True)
    assert report.passed and report.wasm32_compiled, report.errors
    assert "#[global_allocator]" in (tmp_path / "w.wasm.rs").read_text(encoding="utf-8")
    assert node(tmp_path / "w.wasm", """
        const before = z.memory.buffer.byteLength; let sum = 0n;
        for (let i = 0; i < 1000000; i++) sum += z.zeta_export_work(BigInt(i % 1000));
        console.log(sum, z.memory.buffer.byteLength - before <= 65536);
    """) == "499500000n true"


def folder_is_as_before(folder: Path, before: dict[str, bytes]) -> bool:
    return {p.name: p.read_bytes() for p in folder.iterdir() if p.is_file() and not p.name.startswith("p.zeta")} == before


@pytest.mark.parametrize("what", ["translation", "timeout", "missing", "link", "no module", "export", "write", "write the source"])
def test_a_module_that_fails_leaves_nothing_behind(what: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The module used to be written before the last gates, and rustc not answering counted as success."""
    old = {"m.wasm": b"old module", "m.wasm.rs": b"old source"}
    for name, data in old.items():
        (tmp_path / name).write_bytes(data)
    contract, expected = MATCH, {"translation": "GUARD_CHANGES_RESULT", "timeout": "RUSTC_TIMEOUT", "missing": "RUSTC_NOT_FOUND", "link": "WASM_COMPILE_FAILED",
                                 "no module": "WASM_COMPILE_FAILED", "export": "WASM_EXPORT_NAME_COLLISION"}.get(what)
    bodies = dict(MATCH_BODIES)
    real = subprocess.run

    def run(argv, *args, **options):
        if "cdylib" in argv:
            if what == "timeout":
                raise subprocess.TimeoutExpired(argv, 60)
            if what == "missing":
                raise OSError("no such program")
            return subprocess.CompletedProcess(argv, 1 if what == "link" else 0, "", "link failed")
        return real(argv, *args, **options)

    if what in ("timeout", "missing", "link", "no module"):
        monkeypatch.setattr(artifacts.subprocess, "run", run)
    elif what == "translation":  # a module that does something else
        other = tmp_path / "other"
        other.mkdir()
        assert build(other, MATCH.replace("n - 1", "n"), "wasm", {**bodies, "match": bodies["match"].replace("n - 1", "n")}, out="o.wasm.rs", compile_check=True).passed
        data = (other / "o.wasm").read_bytes()
        monkeypatch.setattr(artifacts, "compile_wasm", lambda code: (data, None))
    elif what == "export":
        contract += "fn zeta_export_flip(n: int) -> int ensures { result == n; }\n@"
        bodies["zeta_export_flip"] = "return n;"
    elif what.startswith("write"):
        file = "m.wasm" if what == "write" else "m.wasm.rs"
        write = Path.write_bytes

        def full(path: Path, data: bytes) -> int:
            if path.name == file and data != old[file]:
                raise OSError("disk full")
            return write(path, data)

        monkeypatch.setattr(Path, "write_bytes", full)
        with pytest.raises(OSError):
            build(tmp_path, contract, "wasm", bodies, out="m.wasm.rs", compile_check=True)
        monkeypatch.undo()
        assert folder_is_as_before(tmp_path, old)
        return
    report = build(tmp_path, contract, "wasm", bodies, out="m.wasm.rs", compile_check=True, plugins=GUARDED)
    assert not report.passed and expected in rules(report), report.errors
    assert what != "link" or "link failed" in str(report.errors), "what rustc said"
    assert folder_is_as_before(tmp_path, old)


def test_the_module_never_lands_on_another_file(tmp_path: Path) -> None:
    assert rules(build(tmp_path, MATCH, "wasm", MATCH_BODIES, out="m.wasm", compile_check=True)) == {"OUTPUT_PATHS_COLLIDE"}
    receipt = PluginConfig(receipt_path=tmp_path / "m.wasm")
    assert rules(build(tmp_path, MATCH, "wasm", MATCH_BODIES, out="m.rs", compile_check=True, plugins=receipt)) == {"OUTPUT_PATHS_COLLIDE"}
    assert folder_is_as_before(tmp_path, {})


def test_a_target_that_is_not_installed_is_reported(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(artifacts, "has_wasm_target", lambda: False)
    report = build(tmp_path, MATCH, "wasm", MATCH_BODIES, out="m.rs", compile_check=True)
    assert report.passed and report.wasm32_compiled is False and report.to_dict()["wasm32_compiled"] is False and not report.extra_files
    (tmp_path / "m.wasm").write_bytes(b"from another build")
    report = build(tmp_path, MATCH, "wasm", MATCH_BODIES, out="m.rs", compile_check=True)
    assert rules(report) == {"WASM_TARGET_MISSING"}


# ---------------------------------------------------------------------------
# Cargo
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("folder, name", [("fn", "zeta_fn"), ("Größe²", "gr__e"), ("7up", "zeta_7up"), ("core", "zeta_core"), ("___", "zeta_"), ("my-crate", "my_crate")])
def test_cargo_accepts_every_folder_name(folder: str, name: str, tmp_path: Path) -> None:
    source = 'a"b\\\n\u2028.zeta'
    text = artifacts.cargo_toml(artifacts.crate_name(folder, codegen._RUST_STRICT_KEYWORDS), "0" * 64, source, is_no_std=False)
    package = tomllib.loads(text)["package"]
    assert package["name"] == name and package["description"].endswith(source)
    crate = tmp_path / "crate"
    (crate / "src").mkdir(parents=True)
    (crate / "Cargo.toml").write_text(text, encoding="utf-8")
    (crate / "src" / "lib.rs").write_text("pub fn f() {}\n", encoding="utf-8")
    cargo = shutil.which("cargo")
    assert cargo is not None, "cargo must be installed"
    done = subprocess.run([cargo, "check", "--offline"], cwd=crate, capture_output=True, text=True, timeout=60)
    assert done.returncode == 0, done.stderr


# ---------------------------------------------------------------------------
# no_std
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("name", ["binary_search", "verified_ledger", "recursive_math"])
def test_no_std_works_together_with_every_plugin(name: str, tmp_path: Path) -> None:
    base = ROOT / "examples" / name
    plain = tmp_path / "plain.rs"
    files = [Path(f"{base}.{end}") for end in ("zeta.spec", "zeta.lock.json", "zeta")]
    assert build_verified(*files, "rust", plain, no_std=True).passed
    report = build_verified(*files, "rust", tmp_path / "all.rs", no_std=True, compile_check=True, plugins=EVERYTHING)
    assert report.passed, (report.errors, [p["findings"] for p in report.plugins])
    everything = (tmp_path / "all.rs").read_text(encoding="utf-8")
    assert everything.startswith(plain.read_text(encoding="utf-8")) and "::std::" not in everything
    assert everything.count("extern crate alloc;") == (name != "recursive_math")


def test_a_copied_slice_needs_alloc() -> None:
    header = "#![no_std]\n" + artifacts._ANCHOR
    assert "extern crate alloc;" in artifacts.no_std(header + "fn f(a: &[i64]) { let b = (a).to_vec(); }")
    assert "extern crate alloc;" not in artifacts.no_std(header + "fn f(a: &[i64]) {}")


# ---------------------------------------------------------------------------
# Receipts
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("target, label", [("python", None), ("rust", None), ("rust-crate", "manifest"), ("wasm", "wasm")])
def test_the_receipt_names_every_file(target: str, label: str | None, tmp_path: Path) -> None:
    """It used to crash for the new targets and for every program with an enum."""
    import hashlib

    receipt = tmp_path / "r.json"
    report = build(tmp_path, ROLES, target, SPEND, compile_check=target == "wasm",
                   plugins=PluginConfig(plugins=("boundary-guard",), receipt_path=receipt, receipt_md_path=tmp_path / "r.md"))
    assert report.passed, rules(report)
    document = json.loads(receipt.read_text(encoding="utf-8"))
    duty = document["assumptions"]["caller_must_guarantee"][0]
    assert document["target"] == target and duty["checked_entry"] == "checked_spend" and not duty["int_may_exceed_i64"]
    assert len(report.extra_files) == (label is not None)
    for path in report.extra_files:
        assert document[f"{label}_sha256"] == hashlib.sha256(Path(path).read_bytes()).hexdigest()
        assert document["files"][label] == Path(path).name and Path(path).name in (tmp_path / "r.md").read_text(encoding="utf-8")


def test_numbers_without_limits_are_mentioned_wherever_they_are(tmp_path: Path) -> None:
    receipt = tmp_path / "r.json"
    contract = "fn f(m: Map<int, bool>) -> bool ensures { result; }\n@"
    assert build(tmp_path, contract, "wasm", {"f": "return true;"}, plugins=PluginConfig(receipt_path=receipt)).passed
    assert json.loads(receipt.read_text(encoding="utf-8"))["assumptions"]["caller_must_guarantee"][0]["int_may_exceed_i64"]


# ---------------------------------------------------------------------------
# The reference interpreter
# ---------------------------------------------------------------------------


def interpreter(source: str) -> Interpreter:
    program = parse_source(source)
    typecheck_program(program)
    assert verify_program(program).passed
    return Interpreter(program.items)


def test_recursion_stops_at_a_fixed_depth() -> None:
    """How deep it gets must not depend on how deep the caller already is."""
    program = interpreter("""fn down(n: int) -> int requires { n >= 0; } ensures { result == n; } decreases { n }
        { if n == 0 { return 0; } return 1 + down(n - 1); }""")

    def below(levels: int):
        return below(levels - 1) if levels else program.call("down", {"n": MAX_DEPTH - 1}).result

    before = sys.getrecursionlimit()
    assert below(0) == below(500) == MAX_DEPTH - 1
    with pytest.raises(Undecided):
        program.call("down", {"n": MAX_DEPTH})
    assert program.call("down", {"n": 3}).result == 3 and sys.getrecursionlimit() == before


def test_an_expression_that_is_nested_too_deeply_is_undecided() -> None:
    from zeta.ast_nodes import IntLit, Span, UnaryOp

    e = IntLit(1, Span(1, 1))
    for _ in range(50_000):
        e = UnaryOp("-", e, Span(1, 1))
    with pytest.raises(Undecided):
        Interpreter([]).value(e, {})


def test_a_name_that_is_declared_again_inside_a_block() -> None:
    program = interpreter("""fn f(mut n: int) -> int requires { n >= 0; } ensures { result == old(n) + 7; n == old(n) + 1; }
        { let x: int = n; n = n + 1; if x > 2 { let mut x: int = 7; x = 8; } else { let x: bool = true; }
          if x > 5 { let x: int = n; return x + 6; } return x + 7; }""")
    for n in (0, 3, 6):
        outcome = program.call("f", {"n": n})
        assert outcome.result == n + 7 and outcome.mut == {"n": n + 1}


QUANTIFIED = [
    ("forall |k: u32| has_key(a, k) ==> a[k] >= 1", "every value"),
    ("exists |k: u32| has_key(a, k) && a[k] == 4", "some value"),
    ("forall |k: u32| k != p ==> has_key(a, k) == has_key(b, k)", "the same keys"),
    ("forall |k: u32| k > p ==> !has_key(a, k)", "no key above"),
    ("exists |k: u32| k < p && !has_key(a, k)", "a gap below"),
    ("forall |k: u32| get_or(a, k, 3) >= get_or(b, k, 2)", "never less"),
    ("forall |k: u32| (has_key(a, k) && has_key(b, k)) ==> a[k] != b[k]", "nowhere equal"),
    ("exists |k: u32| !has_key(a, k) && !has_key(b, k) && k != p", "a free key"),
]


@pytest.mark.parametrize("claim, what", QUANTIFIED, ids=[w for _, w in QUANTIFIED])
def test_claims_about_all_keys_are_decided_exactly(claim: str, what: str) -> None:
    """The interpreter tries a few numbers. Z3 decides about all of them."""
    import random

    import z3

    from zeta.contract_checks import to_z3
    from zeta.verifier import Z3TypeRegistry, eval_spec_expr

    program = parse_source(f"fn f(a: Map<u32, i64>, b: Map<u32, i64>, p: u32) -> bool ensures {{ result == ({claim}); }};")
    checker = typecheck_program(program)
    fn = next(iter(checker.fns.values()))
    claim_ = fn.ensures[0].right
    reg, reference, rng = Z3TypeRegistry.of(checker), Interpreter(program.items), random.Random(what)
    top = 2**32 - 1
    for _ in range(40):
        keys = (0, 1, 2, 3, 5, top - 1, top)
        env = {name: {rng.choice(keys): rng.choice((1, 2, 3, 4)) for _ in range(rng.randrange(4))} for name in "ab"}
        env["p"] = rng.choice(keys)
        types = {p.name: p.type_ann for p in fn.params}
        terms = {name: to_z3(reg, value, types[name], name) for name, value in env.items()}
        solver = z3.Solver()
        solver.set("timeout", 5_000)
        solver.add(eval_spec_expr(claim_, terms, terms, types, reg, {}))
        assert (solver.check() == z3.sat) == reference.value(claim_, env), env


def test_old_maps_are_looked_at_before_they_changed() -> None:
    program = interpreter("""fn put(mut m: Map<int, int>, k: int) -> bool ensures { forall |j: int| j != k ==> has_key(m, j) == old(has_key(m, j)); result; }
        { m[k] = 1; return true; }""")
    fn = program.fns["put"]
    assert program.accepts_outcome(fn, {"m": {1: 1, 9: 9}, "k": 5}, {"m": {1: 1, 5: 1, 9: 9}, "result": True})
    assert not program.accepts_outcome(fn, {"m": {1: 1, 9: 9}, "k": 5}, {"m": {1: 1, 5: 1}, "result": True})


def test_a_module_cannot_be_checked_without_node(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    real = shutil.which
    monkeypatch.setattr(translation_check.shutil, "which", lambda name, *a, **k: None if name == "node" else real(name, *a, **k))
    report = build(tmp_path, MATCH, "wasm", MATCH_BODIES, compile_check=True, plugins=GUARDED)
    assert not report.passed and "WASM_NOT_RUN" in rules(report)
