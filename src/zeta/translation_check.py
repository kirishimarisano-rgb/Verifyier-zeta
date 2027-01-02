"""Built-in build plugin `translation-check`: the generated code has to do what the verified source says.

The proofs are about Zeta source. The code generator is not proved, and neither are rustc and the Python interpreter.
So the finished artifact is run on hundreds of inputs, and every result is compared with the reference interpreter,
which shares no code with the generators, with Z3 or with the target languages.

The same runs test the verifier itself: the reference interpreter checks every requires, ensures, invariant, assertion
and overflow rule on the way. A rule that breaks here was "proved" by mistake.

This is testing, not proof. What it reports is exact for the inputs it tried.
"""

from __future__ import annotations

import base64
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any, Iterator, Optional

from zeta.ast_nodes import INT_BOUNDS, ArrayType, EnumDecl, FnDecl, MapType, PrimitiveType, Program, StructDecl, StructType, TypeNode, types_equal
from zeta.artifacts import RUN_WASM
from zeta.cases import GoldenCases
from zeta.codegen import PythonCodegen, RustCodegen, _accept_owned_argument, _is_void
from zeta.interp import Env, same
from zeta.plugins import Budget, Finding, PluginContext, PluginOutput, _execute
from zeta.sampling import Sample, Sampler, branches_of

INPUTS_PER_FUNCTION = 200
MAX_REPORTED = 3
_INT_TRAPS = ("Zeta int overflow", "Zeta int cast overflow")


class CannotRun(Exception):
    def __init__(self, rule: str, message: str) -> None:
        super().__init__(message)
        self.rule = rule


@dataclass
class Call:
    """One way to call one function, with the inputs for it. `kind` is verified | guard | refusal."""

    fn: FnDecl
    name: str  # in the generated code
    style: str
    kind: str
    cases: list[Env] = field(default_factory=list)
    samples: list[Sample] = field(default_factory=list)  # one per case, except for refusals
    handed_over: frozenset[str] = frozenset()  # parameters that come back as the result and not in the caller's own object
    by_value: frozenset[str] = frozenset()  # parameters of a "borrowed" call that are not borrowed


@dataclass
class Reply:
    result: Any = None
    after: dict[str, Any] = field(default_factory=dict)  # arguments after the call, as far as the caller can see them
    error: Optional[str] = None


# ---------------------------------------------------------------------------
# Python
# ---------------------------------------------------------------------------


def run_python(code: str, gen: PythonCodegen, structs: dict[str, StructDecl], calls: list[Call], limit_ms: int) -> list[Reply]:
    def describe(t: TypeNode) -> Any:
        if isinstance(t, ArrayType):
            return ["array", describe(t.elem)]
        if isinstance(t, MapType):
            return ["map", describe(t.key), describe(t.val)]
        if isinstance(t, StructType) and t.name in gen.enums:
            return ["enum", gen._py_struct(t.name), [gen._py_member(v) for v in gen.enums[t.name].variants]]
        if isinstance(t, StructType):
            return ["struct", gen._py_struct(t.name), [[gen._py_ident(f.name), describe(f.type_ann)] for f in structs[t.name].fields]]
        assert isinstance(t, PrimitiveType)
        return t.name if t.name in ("bool", "void") else "int"

    job = {"code": code, "calls": [
        {"name": c.name, "style": c.style, "returns": describe(c.fn.return_type),
         "params": [{"type": describe(p.type_ann), "mut": p.mutable} for p in c.fn.params],
         "cases": [[_positional(inputs[p.name], p.type_ann, gen) for p in c.fn.params] for inputs in c.cases]} for c in calls]}
    argv = [sys.executable, "-I", str(Path(__file__).with_name("generated_runner.py"))]
    status, output, stderr, problem = _execute(argv, json.dumps(job).encode("ascii"), limit_ms)
    if problem is not None or status != 0:
        raise CannotRun("TRANSLATION_NOT_RUN", f"The generated Python did not finish: {problem.message if problem else stderr}")
    replies = []
    for c, line in zip(_per_case(calls), output.decode("utf-8").splitlines()):
        document = json.loads(line)
        if "error" in document:
            replies.append(Reply(error=str(document["error"])))
            continue
        result = None if _is_void(c.fn.return_type) else _named(document["result"], c.fn.return_type, gen)
        replies.append(Reply(result, {p.name: _named(v, p.type_ann, gen) for p, v in zip(c.fn.params, document["after"])}))
    return replies


def _positional(value: Any, t: TypeNode, gen: PythonCodegen | RustCodegen) -> Any:
    """Lists of values in the order of the declaration: nothing that depends on the spelling of a name in the target language."""
    if isinstance(t, ArrayType):
        return [_positional(v, t.elem, gen) for v in value]
    if isinstance(t, MapType):
        return [[_positional(k, t.key, gen), _positional(v, t.val, gen)] for k, v in value.items()]
    if isinstance(t, StructType) and t.name in gen.enums:
        return gen.enums[t.name].variants.index(value.split("::", 1)[1])
    if isinstance(t, StructType):
        return [_positional(value[f.name], f.type_ann, gen) for f in gen.structs[t.name].fields]
    return value


def _named(value: Any, t: TypeNode, gen: PythonCodegen | RustCodegen) -> Any:
    """The way back."""
    if isinstance(t, ArrayType):
        return [_named(v, t.elem, gen) for v in value]
    if isinstance(t, MapType):
        found = {_named(k, t.key, gen): _named(v, t.val, gen) for k, v in value}
        if len(found) != len(value):
            raise CannotRun("TRANSLATION_NOT_RUN", "the generated code returned a map with the same key twice")
        return found
    if isinstance(t, StructType) and t.name in gen.enums:
        return f"{t.name}::{gen.enums[t.name].variants[value]}"
    if isinstance(t, StructType):
        return {f.name: _named(v, f.type_ann, gen) for f, v in zip(gen.structs[t.name].fields, value)}
    return value


def _per_case(calls: list[Call]) -> Iterator[Call]:
    for c in calls:
        yield from [c] * len(c.cases)


# ---------------------------------------------------------------------------
# Rust
# ---------------------------------------------------------------------------

_RUST_HARNESS = """
extern crate generated as g;
type Words<'a> = std::str::SplitAsciiWhitespace<'a>;
trait Plain: Sized { fn get(from: &mut Words) -> Self; fn put(&self, to: &mut String); }
macro_rules! numbers { ($($t:ty)*) => { $(impl Plain for $t {
    fn get(from: &mut Words) -> Self { from.next().unwrap().parse().unwrap() }
    fn put(&self, to: &mut String) { to.push_str(&self.to_string()); to.push(' '); }
})* } }
numbers! { i8 i16 i32 i64 u8 u16 u32 u64 }
impl Plain for bool {
    fn get(from: &mut Words) -> Self { from.next().unwrap() == "1" }
    fn put(&self, to: &mut String) { to.push_str(if *self { "1 " } else { "0 " }); }
}
impl Plain for () { fn get(_: &mut Words) -> Self {} fn put(&self, _: &mut String) {} }
impl<T: Plain> Plain for Vec<T> {
    fn get(from: &mut Words) -> Self { let n = usize::get_len(from); (0..n).map(|_| T::get(from)).collect() }
    fn put(&self, to: &mut String) { to.push_str(&self.len().to_string()); to.push(' '); for v in self { v.put(to); } }
}
impl<K: Plain + Ord, V: Plain> Plain for std::collections::BTreeMap<K, V> {
    fn get(from: &mut Words) -> Self { let n = usize::get_len(from); (0..n).map(|_| (K::get(from), V::get(from))).collect() }
    fn put(&self, to: &mut String) { to.push_str(&self.len().to_string()); to.push(' '); for (k, v) in self { k.put(to); v.put(to); } }
}
trait Len { fn get_len(from: &mut Words) -> usize; }
impl Len for usize { fn get_len(from: &mut Words) -> usize { from.next().unwrap().parse().unwrap() } }
fn guarded(body: impl FnOnce(&mut String)) -> String {
    let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let mut out = String::new(); body(&mut out); out }));
    match caught {
        Ok(out) => out,
        Err(e) => format!("panic {}", e.downcast_ref::<String>().cloned().or(e.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default().replace('\\n', " ")),
    }
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut input = String::new();
    std::io::Read::read_to_string(&mut std::io::stdin(), &mut input).unwrap();
    let mut out = String::new();
    for line in input.lines() {
        let mut words = line.split_ascii_whitespace();
        let from = &mut words;
        let reply = match from.next().unwrap() {
@CALLS@
            _ => unreachable!(),
        };
        out.push_str(&reply);
        out.push('\\n');
    }
    std::io::Write::write_all(&mut std::io::stdout(), out.as_bytes()).unwrap();
}
"""


def rust_program(gen: RustCodegen, structs: dict[str, StructDecl], calls: list[Call]) -> str:
    def spell(t: TypeNode) -> str:
        if isinstance(t, ArrayType):
            return f"Vec<{spell(t.elem)}>"
        if isinstance(t, MapType):
            return f"std::collections::BTreeMap<{spell(t.key)}, {spell(t.val)}>"
        if isinstance(t, StructType):
            return f"g::{gen._rs_ident(t.name)}"
        assert isinstance(t, PrimitiveType)
        return {"int": "i64", "void": "()"}.get(t.name, t.name)

    impls = []
    for e in gen.enums.values():
        ename = f"g::{gen._rs_ident(e.name)}"
        get_arms = " ".join(f'"{idx}" => {ename}::{gen._rs_ident(v)},' for idx, v in enumerate(e.variants))
        put_arms = " ".join(f'{ename}::{gen._rs_ident(v)} => {{ to.push_str("{idx} "); }}' for idx, v in enumerate(e.variants))
        impls.append(
            f'impl Plain for {ename} {{ #[allow(unused)] fn get(from: &mut Words) -> Self {{ match from.next().unwrap() {{ {get_arms} _ => panic!("bad enum") }} }} '
            f'#[allow(unused)] fn put(&self, to: &mut String) {{ match self {{ {put_arms} }} }} }}'
        )
    for s in structs.values():
        fields = [gen._rs_ident(f.name) for f in s.fields]
        get = ", ".join(f"{name}: Plain::get(from)" for name in fields)
        put = " ".join(f"self.{name}.put(to);" for name in fields)
        impls.append(f"impl Plain for g::{gen._rs_ident(s.name)} {{ #[allow(unused)] fn get(from: &mut Words) -> Self {{ Self {{ {get} }} }}"
                     f" #[allow(unused)] fn put(&self, to: &mut String) {{ {put} }} }}")
    arms = []
    for i, c in enumerate(calls):
        read = " ".join(f"let mut a{k}: {spell(p.type_ann)} = Plain::get(from);" for k, p in enumerate(c.fn.params))
        borrowed = {p.name for p in c.fn.params} - c.by_value if c.style == "borrowed" else set()
        args = ", ".join(
            f"&mut a{k}" if p.mutable and c.style != "owned"
            else f"{'' if (isinstance(p.type_ann, PrimitiveType) or (isinstance(p.type_ann, StructType) and p.type_ann.name in gen.enums)) or p.name not in borrowed else '&'}a{k}.clone()"
            for k, p in enumerate(c.fn.params)
        )
        call = f"unsafe {{ g::{c.name}({args}) }}" if c.style == "borrowed" else f"g::{c.name}({args})"
        if c.kind != "verified":
            call = f"match {call} {{ Ok(v) => v, Err(why) => {{ to.push_str(\"refused \"); to.push_str(why); return; }} }}"
        after = " ".join(f"a{k}.put(to);" for k in range(len(c.fn.params)))
        arms.append(f"            \"{i}\" => {{ {read} guarded(|to| {{ let r: {spell(c.fn.return_type)} = {call}; r.put(to); {after} }}) }}")
    head = "#![allow(unused, clippy::all, non_camel_case_types, non_snake_case, noop_method_call)]\n"
    return head + _RUST_HARNESS.replace("@CALLS@", "\n".join(arms)) + "\n".join(impls) + "\n"


def run_rust(code: str, gen: RustCodegen, structs: dict[str, StructDecl], calls: list[Call], limit_ms: int, folder: Path) -> list[Reply]:
    rustc = shutil.which("rustc")
    if rustc is None:
        raise CannotRun("RUSTC_NOT_FOUND", "rustc not found on PATH")

    def words(value: Any, t: TypeNode) -> Iterator[str]:
        if isinstance(t, ArrayType):
            yield str(len(value))
            for v in value:
                yield from words(v, t.elem)
        elif isinstance(t, MapType):
            yield str(len(value))
            for k, v in value:
                yield from words(k, t.key)
                yield from words(v, t.val)
        elif isinstance(t, StructType) and t.name not in gen.enums:
            for f, v in zip(structs[t.name].fields, value):
                yield from words(v, f.type_ann)
        else:
            yield str(int(value))

    def read(t: TypeNode, source: Iterator[str]) -> Any:
        if isinstance(t, ArrayType):
            return [read(t.elem, source) for _ in range(int(next(source)))]
        if isinstance(t, MapType):
            return [[read(t.key, source), read(t.val, source)] for _ in range(int(next(source)))]
        if isinstance(t, StructType) and t.name not in gen.enums:
            return [read(f.type_ann, source) for f in structs[t.name].fields]
        name = t.name if isinstance(t, PrimitiveType) else ""
        return None if name == "void" else {"0": False, "1": True}[next(source)] if name == "bool" else int(next(source))

    data = "".join(f"{i} {' '.join(w for p in c.fn.params for w in words(_positional(inputs[p.name], p.type_ann, gen), p.type_ann))}\n"
                   for i, c in enumerate(calls) for inputs in c.cases)
    # Next to the build output: some systems do not let programs start from the temporary directory.
    with tempfile.TemporaryDirectory(prefix=".zeta-check-", dir=folder, ignore_cleanup_errors=True) as td:
        source, program = Path(td) / "main.rs", Path(td) / ("check.exe" if sys.platform == "win32" else "check")
        source.write_text(rust_program(gen, structs, calls), encoding="utf-8", newline="\n")
        (Path(td) / "generated.rs").write_text(code, encoding="utf-8", newline="\n")
        # Optimized like a release build, but with every run-time check rustc offers. The generated code is a crate of its own,
        # as it is for whoever uses it: `#![no_std]` and `extern crate alloc` mean nothing inside another crate.
        options = ["--edition=2021", "-O", "-C", "debug-assertions=on", "-C", "overflow-checks=on"]
        library = Path(td) / "libgenerated.rlib"
        for argv in (["--crate-type=rlib", "--crate-name=generated", str(Path(td) / "generated.rs"), "-o", str(library)],
                     ["--extern", f"generated={library}", str(source), "-o", str(program)]):
            try:
                done = subprocess.run([rustc, *options, *argv], capture_output=True, encoding="utf-8", errors="replace", timeout=max(1.0, limit_ms / 1000))
            except (subprocess.TimeoutExpired, OSError) as exc:
                raise CannotRun("TRANSLATION_NOT_RUN", f"rustc did not finish: {exc}") from exc
            if done.returncode != 0:
                raise CannotRun("RUSTC_COMPILE_FAILED", done.stderr.strip()[:2000])
        status, output, stderr, problem = _execute([str(program)], data.encode("ascii"), limit_ms)
    if problem is not None or status != 0:
        raise CannotRun("TRANSLATION_NOT_RUN", f"The generated Rust did not finish: {problem.message if problem else stderr or status}")
    replies = []
    for c, line in zip(_per_case(calls), output.decode("utf-8").splitlines()):
        if line.startswith(("panic", "refused")):
            replies.append(Reply(error=line))
            continue
        source_words = iter(line.split())
        result = _named(read(c.fn.return_type, source_words), c.fn.return_type, gen)
        replies.append(Reply(result, {p.name: _named(read(p.type_ann, source_words), p.type_ann, gen) for p in c.fn.params}))
        if next(source_words, None) is not None:
            raise CannotRun("TRANSLATION_NOT_RUN", "The generated Rust printed something unexpected")
    return replies


# ---------------------------------------------------------------------------
# WebAssembly
# ---------------------------------------------------------------------------


def run_wasm(module: bytes, gen: RustCodegen, calls: list[Call], limit_ms: int) -> list[Reply]:
    """Every call goes through the entry points of the finished module, in Node.js. A trap is the only way it can refuse."""
    node = shutil.which("node")
    if node is None:
        raise CannotRun("WASM_NOT_RUN", "node not found on PATH")

    def spell(t: TypeNode) -> str:
        name = t.name if isinstance(t, PrimitiveType) else "enum"
        return "i64" if name == "int" else name if name in INT_BOUNDS or name == "void" else "i32"

    def read(text: Any, t: TypeNode) -> Any:
        if _is_void(t):
            return None
        if isinstance(t, PrimitiveType) and t.name == "bool":
            return {"0": False, "1": True}[text]
        return _named(int(text), t, gen)

    job = {"wasm": base64.b64encode(module).decode("ascii"), "calls": [
        {"name": c.name, "params": [spell(p.type_ann) for p in c.fn.params], "returns": spell(c.fn.return_type),
         "cases": [[str(int(_positional(inputs[p.name], p.type_ann, gen))) for p in c.fn.params] for inputs in c.cases]} for c in calls]}
    status, output, stderr, problem = _execute([node, "-e", RUN_WASM], json.dumps(job).encode("ascii"), limit_ms)
    if problem is not None or status != 0:
        raise CannotRun("TRANSLATION_NOT_RUN", f"The WebAssembly module did not finish: {problem.message if problem else stderr}")
    replies = []
    for (c, inputs), line in zip(((c, inputs) for c in calls for inputs in c.cases), output.decode("utf-8").splitlines()):
        document = json.loads(line)
        # Only numbers go in, so the caller's own values cannot change.
        replies.append(Reply(error=f"trap: {document['trap']}") if "trap" in document else Reply(read(document["result"], c.fn.return_type), dict(inputs)))
    return replies


# ---------------------------------------------------------------------------
# Comparison
# ---------------------------------------------------------------------------


def expected(c: Call, sample: Sample) -> Reply:
    after = dict(sample.inputs)
    for p in c.fn.params:
        # Handing over an aggregate that also comes back as the result leaves the caller's own object alone.
        if p.mutable and not (c.style in ("plain", "owned") and p.name in c.handed_over):
            after[p.name] = sample.outcome.mut[p.name]
    return Reply(sample.outcome.result, after)


def difference(c: Call, i: int, reply: Reply, target: str) -> Optional[tuple[str, str]]:
    """(rule, message) if this reply is wrong."""
    if c.kind == "refusal":
        refused = reply.error is not None and reply.error.startswith({"python": "ValueError: ", "wasm": "trap: "}.get(target, "refused "))
        return None if refused else ("GUARD_ACCEPTS_VIOLATION", f"{c.name} did not refuse an input that breaks a requires clause ({_say(reply)})")
    sample = c.samples[i]
    if target == "rust" and sample.wide and reply.error is not None and any(t in reply.error for t in _INT_TRAPS):
        return None  # documented: `int` stops outside 64 bits
    want = expected(c, sample)
    if c.style == "shared":  # through the shared object, the caller sees the new value in both places
        want.after = {p.name: want.after[p.name] for p in c.fn.params if p.mutable}
        reply = Reply(reply.result, {p.name: reply.after.get(p.name) for p in c.fn.params if p.mutable}, reply.error)
    if reply.error is None and same(reply.result, want.result) and same(reply.after, want.after):
        return None
    rule = "TRANSLATION_MISMATCH" if c.kind == "verified" else "GUARD_CHANGES_RESULT"
    return rule, f"{c.name} ({c.style}): the source gives {_say(want)}, the generated {target} gives {_say(reply)}"


def _say(reply: Reply) -> str:
    return reply.error if reply.error is not None else json.dumps({"result": reply.result, "after": reply.after})[:600]


def plan(fn: FnDecl, name: str, guard: Optional[str], proved: Optional[str], target: str, accepted: list[Sample], refused: list[Env],
         enums: dict[str, EnumDecl], by_value: frozenset[str] = frozenset()) -> Iterator[Call]:
    def scalar(t: TypeNode) -> bool:
        return isinstance(t, PrimitiveType) or (isinstance(t, StructType) and t.name in enums)

    inputs = [s.inputs for s in accepted]
    owned = frozenset(p.name for p in fn.params if p.mutable and _accept_owned_argument(fn, p.type_ann, enums))
    styles = ["ref", "plain"] if target == "python" else ["ref", "owned"] if owned and sum(p.mutable for p in fn.params) == 1 else ["ref"]
    for style in styles:
        yield Call(fn, name, style, "verified", inputs, accepted, owned)
    if target == "python" and sum(p.mutable for p in fn.params) == 1:
        # The mut argument is the same object as an equal argument that is passed by value.
        mutable = next(p for p in fn.params if p.mutable)
        others = [p.name for p in fn.params if not p.mutable and types_equal(p.type_ann, mutable.type_ann) and not scalar(p.type_ann)]
        twins = [s for s in accepted if any(same(s.inputs[name], s.inputs[mutable.name]) for name in others)]
        if twins:
            yield Call(fn, name, "shared", "verified", [s.inputs for s in twins], twins)
    if proved is not None:
        yield Call(fn, proved, "borrowed", "verified", inputs, accepted, by_value=by_value)
    if guard is not None:
        yield Call(fn, guard, styles[0], "guard", inputs, accepted, owned)
        if refused:
            yield Call(fn, guard, styles[0], "refusal", refused)


def _fits_rust(value: Any, t: TypeNode, structs: dict[str, StructDecl], enums: Optional[dict[str, EnumDecl]] = None) -> bool:
    """The sampler already checks fixed-width types. Only mathematical int narrows in Rust."""
    if isinstance(t, StructType):
        if enums and t.name in enums:
            return True
        return all(_fits_rust(value[f.name], f.type_ann, structs, enums) for f in structs[t.name].fields)
    if isinstance(t, ArrayType):
        return all(_fits_rust(v, t.elem, structs, enums) for v in value)
    if isinstance(t, MapType):
        return all(_fits_rust(k, t.key, structs, enums) and _fits_rust(v, t.val, structs, enums) for k, v in value.items())
    return not isinstance(t, PrimitiveType) or t.name != "int" or -(2**63) <= value < 2**63


@dataclass
class Trial:
    """Everything that is decided before the generated code runs."""

    target: str
    gen: Any
    structs: dict[str, StructDecl]
    calls: list[Call] = field(default_factory=list)
    findings: list[Finding] = field(default_factory=list)
    details: dict[str, Any] = field(default_factory=dict)


def prepare(program: Program, target: str, guards: dict[str, str], cases: Optional[GoldenCases], budget: Budget,
            proved: Optional[dict[str, str]] = None) -> Trial:
    """Choose the inputs and run the reference interpreter on them."""
    functions = [it for it in program.items if isinstance(it, FnDecl) and it.body is not None]
    sampler = Sampler(program)
    gen: Any = (PythonCodegen if target == "python" else RustCodegen)(program, "", "")
    trial = Trial(target, gen, sampler.structs)
    by_value: set[tuple[str, str]] = set()
    if proved:
        from zeta.proved_rust import consumed

        by_value = consumed(program)
    known: dict[str, list[Env]] = {}
    for case in cases.cases if cases is not None else ():
        known.setdefault(case.function, []).append(case.inputs)
    report: dict[str, Any] = {}
    total = hashlib.sha256()
    for i, fn in enumerate(functions):
        def representable(inputs: Env) -> bool:
            return all(_fits_rust(inputs[p.name], p.type_ann, sampler.structs, sampler.enums) for p in fn.params)

        found = sampler.samples(fn, INPUTS_PER_FUNCTION, budget.share(len(functions) - i), known.get(fn.name),
                                representable=representable if target == "rust" else None)
        for inputs, fault in found.faults[:1]:
            trial.findings.append(Finding("ERROR", "PROOF_CONTRADICTED", f"'{fn.name}' breaks a rule that was proved ({fault.rule}): {fault}",
                                          fn.name, fault.line or fn.span.line, evidence=inputs))
        accepted, refused = found.accepted, found.refused
        if not accepted:
            trial.findings.append(Finding("ERROR", "TRANSLATION_NOT_TESTED", f"No input for '{fn.name}' could be found and evaluated",
                                          fn.name, fn.span.line, fn.span.col))
            continue
        own = branches_of(fn)
        missing = sorted(own - found.branches)
        report[fn.name] = {"inputs": len(accepted), "branches": f"{len(own) - len(missing)}/{len(own)}"}
        for line, col, way in missing:
            trial.findings.append(Finding("WARNING", "BRANCH_NOT_TESTED", f"No input was found for which the condition is {str(way).lower()}", fn.name, line, col))
        total.update(json.dumps([s.inputs for s in accepted], sort_keys=True).encode())
        name = gen._py_ident(fn.name) if target == "python" else gen._rs_ident(fn.name)
        trial.calls += plan(fn, name, guards.get(fn.name), (proved or {}).get(fn.name), target, accepted, refused, sampler.enums,
                            frozenset(p for owner, p in by_value if owner == fn.name))
    trial.details = {"target": target, "functions": report, "inputs_sha256": total.hexdigest(), "runs": sum(len(c.cases) for c in trial.calls)}
    return trial


def compare(trial: Trial, code: str, limit_ms: int, folder: Path, wasm: Optional[bytes] = None) -> list[Finding]:
    """Run the generated code on the chosen inputs and report every kind of disagreement."""
    try:
        if wasm is not None:
            replies = run_wasm(wasm, trial.gen, trial.calls, limit_ms)
        elif trial.target == "python":
            replies = run_python(code, trial.gen, trial.structs, trial.calls, limit_ms)
        else:
            replies = run_rust(code, trial.gen, trial.structs, trial.calls, limit_ms, folder)
    except CannotRun as exc:
        return [Finding("ERROR", exc.rule, str(exc))]
    if len(replies) != trial.details["runs"]:
        return [Finding("ERROR", "TRANSLATION_NOT_RUN", f"{len(replies)} of {trial.details['runs']} runs gave an answer")]
    findings, pending = [], iter(replies)
    for c in trial.calls:
        wrong = [(i, d) for i, reply in zip(range(len(c.cases)), pending) if (d := difference(c, i, reply, trial.target)) is not None]
        for i, (rule, message) in wrong[:MAX_REPORTED]:
            findings.append(Finding("ERROR", rule, message, c.fn.name, c.fn.span.line, c.fn.span.col, evidence=c.cases[i]))
    return findings


def translation_check(ctx: PluginContext) -> PluginOutput:
    """`ctx.program` is the verified implementation, `ctx.data` the finished code and where it will be written.

    The Rust behind a WebAssembly module runs like any other. Then the module itself has to give the same answers."""
    trial = prepare(ctx.program, ctx.data["target"], ctx.data.get("guards", {}), ctx.cases, ctx.budget.share(2), ctx.data.get("proved"))
    if trial.calls:
        trial.findings += compare(trial, ctx.data["code"], max(1, ctx.budget.left_ms()), ctx.data["folder"])
    exports, guards, wasm = ctx.data.get("exports") or {}, ctx.data.get("guards", {}), ctx.data.get("wasm")
    if exports and wasm is not None and not any(f.severity == "ERROR" for f in trial.findings):
        kinds = ("guard", "refusal") if guards else ("verified",)
        calls = [replace(c, name=exports[c.fn.name]) for c in trial.calls
                 if c.kind in kinds and c.style == "ref" and c.fn.name in exports and c.name in (guards.get(c.fn.name), c.fn.name, trial.gen._rs_ident(c.fn.name))]
        module = replace(trial, target="wasm", calls=calls, details={"runs": sum(len(c.cases) for c in calls)})
        trial.details["wasm_runs"] = module.details["runs"]
        trial.findings += compare(module, "", max(1, ctx.budget.left_ms()), ctx.data["folder"], wasm)
    return PluginOutput(trial.findings, trial.details)
