"""`zeta review`, `zeta receipt` and `zeta key`: the commands that connect people, contracts and builds."""

from __future__ import annotations

import argparse
from pathlib import Path
from typing import Any

from zeta.anticheat import check_forbidden
from zeta.ast_nodes import FnDecl, Program
from zeta.cases import load_cases
from zeta.keys import Signer, load_signers, new_key
from zeta.parser import parse_source, read_source
from zeta.registry import PluginConfigError, ReviewError
from zeta.review import Record, deck, describe, load_record, person, record_text, says, sign
from zeta.typecheck import typecheck_program

Reply = tuple[dict[str, Any], list[str], bool]  # payload, lines, passed


def _read(path: Path) -> tuple[Program, str]:
    try:
        text = read_source(path)
    except OSError as exc:
        raise ReviewError(f"Cannot read {path}: {exc.strerror or exc}") from exc
    program = parse_source(text, source_path=str(path))
    typecheck_program(program)
    if forbidden := check_forbidden(program):
        raise ReviewError(f"{path} contains a forbidden construct: {forbidden[0].message}")
    return program, text


def _contract(path: Path) -> tuple[Program, str]:
    program, text = _read(path)
    if not any(isinstance(item, FnDecl) for item in program.items):
        raise ReviewError(f"{path} declares no fn, so there is nothing to review")
    return program, text


def _stem(path: Path) -> str:
    return next((path.name[:-len(end)] for end in (".zeta.spec", ".zeta") if path.name.endswith(end)), path.stem)


def _write(path: Path, text: str, inputs: list[Path]) -> None:
    if any(path.resolve() == other.resolve() for other in inputs):
        raise ReviewError(f"Refusing to overwrite {path}, which this command reads")
    try:
        path.write_text(text, encoding="utf-8", newline="\n")
    except OSError as exc:
        raise ReviewError(f"Cannot write {path}: {exc.strerror or exc}") from exc


def ask(args: argparse.Namespace) -> Reply:
    from zeta.review_page import NO_WORDS, load_words, render

    path = Path(args.file)
    program, _ = _contract(path)
    records = [Path(p) for p in args.review]
    record = load_record(records) if records else None
    if record is not None and not args.reviewer:
        raise PluginConfigError("--review needs --reviewer: only that person's earlier answers are used")
    words = load_words(Path(args.words), program) if args.words else NO_WORDS
    examples = {}
    if args.cases:
        examples = {c.function: c.inputs for c in reversed(load_cases(Path(args.cases)).cases) if c.expect == "accept"}
    result = deck(program, record, args.reviewer or "", examples)
    out = Path(args.out) if args.out else path.with_name(f"{_stem(path)}.review.html")
    payload = {"spec_file": str(path), "contract_sha256": result.contract_sha256, "questions": len(result.questions), "new": result.new,
               "again": result.again, "decoys": result.decoys, "kept": result.kept, "undecided": result.undecided}
    lines = [f"  questions: {len(result.questions)} ({result.new} new, {result.again} to answer again, {result.decoys} for comparison); "
             f"{result.kept} earlier answer(s) are still good"]
    lines += [f"  WARNING: no question was found for this near miss, so a review cannot be complete: {text[:200]}" for text in result.undecided[:10]]
    if not result.questions:
        return {**payload, "out_file": None}, [*lines, "  Nothing is left to ask. No page was written"], True
    earlier = record.people().get(person(args.reviewer), []) if record is not None else []
    page = render(program, result, title=_stem(path), reviewer=args.reviewer or "", words=words, earlier=earlier)
    _write(out, page, [path, *records, *([words.path] if words.path else []), *([Path(args.cases)] if args.cases else [])])
    return {**payload, "out_file": str(out)}, [*lines, f"  page: {out}", "  Open it in a browser, or send it to the reviewer"], True


def check(args: argparse.Namespace) -> Reply:
    from zeta.cli import _plugin_lines
    from zeta.plugins import PluginConfig, PluginSession

    path = Path(args.file)
    program, text = _contract(path)
    config = PluginConfig(plugins=("human-review",), review_paths=tuple(map(Path, args.review)), reviewers=args.reviewers,
                          signers_path=Path(args.signers) if args.signers else None, signers_sha256=args.signers_sha256,
                          **({"slow_timeout_ms": args.plugin_timeout_ms} if args.plugin_timeout_ms else {}))
    config.names("audit")
    session = PluginSession(config, "audit", {"spec": (path, text)})
    session.run_contract_plugins(program)
    session.check_inputs()
    results = session.to_list()
    lines = _plugin_lines(results)
    for one in results[0]["details"].get("reviewers", []):
        lines.append(f"  {one['name']}: {one['answers']} answer(s), {one['revised']} changed later; {one['ruled_out']} near misses ruled out, "
                     f"{one['same_meaning']} mean the same, {one['no_meaning']} have no meaning, {one['not_ruled_out']} left")
    return {"spec_file": str(path), "plugins": results}, lines, session.passed


def show(args: argparse.Namespace) -> Reply:
    record = load_record([Path(p) for p in args.files])
    lines, sessions = [], []
    for s in record.sessions:
        lines.append(f"  session {s.digest[:12]} by {s.reviewer} ({s.date}), {'signed with ' + s.key if s.key else 'not signed'}")
        lines += [f"    {describe(g.question)}: {says(g.question, g.answer)}" + (f" (note: {g.note})" if g.note else "") for g in s.given]
        sessions.append({"sha256": s.digest, "reviewer": s.reviewer, "date": s.date, "key": s.key, "follows": list(s.follows),
                         "answers": [{"question": g.question.to_dict(), "says": says(g.question, g.answer), "note": g.note} for g in s.given]})
    return {"sha256": record.sha256, "sessions": sessions}, lines, True


def sign_record(args: argparse.Namespace) -> Reply:
    path = Path(args.file)
    record, signer = load_record([path]), Signer(Path(args.key))
    mine = [s for s in record.sessions if s.person == person(args.reviewer)]
    if not mine:
        raise ReviewError(f"{path} has no answers by {args.reviewer!r}")
    unsigned = [s for s in mine if s.signature is None]
    out = Path(args.out) if args.out else path
    if unsigned:
        _write(out, record_text([sign(s, signer) if s in unsigned else s for s in record.sessions]), [Path(args.key), *([path] if args.out else [])])
    lines = [f"  signed {len(unsigned)} session(s) of {args.reviewer} with {signer.public}", f"  record: {out}" if unsigned else "  Nothing was left to sign"]
    return {"signed": [s.digest for s in unsigned], "key": signer.public, "out_file": str(out)}, lines, True


def receipt_verify(args: argparse.Namespace) -> Reply:
    from zeta.chain import signature_path, verify_receipt

    path = Path(args.file)
    signers = load_signers(Path(args.signers), args.signers_sha256)
    files = {label: Path(value) for label in ("artifact", "spec", "lock", "impl") if (value := getattr(args, label)) is not None}
    record = load_record([Path(p) for p in args.review]) if args.review else None
    findings, facts = verify_receipt(path, Path(args.sig) if args.sig else signature_path(path), signers, files, record)
    lines = [f"  ERROR [{f.rule}]: {f.message}" for f in findings]
    if not findings:
        lines = [f"  artifact: {files['artifact']} ({facts['target']}, sha256 {facts['artifact_sha256']})", f"  built and signed by: {facts['builder']}",
                 f"  contract reviewed by: {', '.join(facts['reviewers'])}"]
        lines += ["  WARNING: the signers file is only as good as its source; pin it with --signers-sha256"] if args.signers_sha256 is None else []
    return {"receipt_file": str(path), "signers_sha256": signers.sha256, "checked_files": sorted(files), **facts, "errors": [f.to_dict() for f in findings]}, lines, not findings


def smt2_export(args: argparse.Namespace) -> Reply:
    from zeta.smt2 import NotPrintable, digest, queries

    path, out = Path(args.file), Path(args.out)
    program, _ = _read(path)
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        raise ReviewError(f"{out} exists and is not an empty directory")
    try:
        found = [q for q in queries(program) if q.rule != "requires"]
    except NotPrintable as exc:
        raise ReviewError(f"{path}: {exc}") from exc
    files = []
    for i, q in enumerate(found, 1):
        name = f"{i:04d}_{q.fn_name}_{q.rule}_line{q.line}.smt2"
        # The last script is the complete question. The others are easier variants of it.
        text = f"; {q.fn_name}, line {q.line}: {q.rule}\n; The proof holds exactly if the answer is unsat.\n(set-info :status unsat)\n{q.scripts[-1]}"
        files.append((out / name, text))
    try:
        out.mkdir(parents=True, exist_ok=True)
        for target, text in files:
            target.write_text(text, encoding="utf-8", newline="\n")
    except OSError as exc:
        raise ReviewError(f"Cannot write {out}: {exc.strerror or exc}") from exc
    note = "Nothing is proved by writing these files: every one of them still needs the answer unsat"
    return ({"file": str(path), "directory": str(out), "obligations": len(files), "smt2_sha256": digest(found), "note": note},
            [f"  {len(files)} obligation(s) written to {out}", f"  {note}"], True)


def key_new(args: argparse.Namespace) -> Reply:
    public = new_key(Path(args.file))
    return {"key": public, "out_file": args.file}, [f"  public key: {public}", f"  private key: {args.file} (keep it secret and out of the repository)"], True


def key_show(args: argparse.Namespace) -> Reply:
    public = Signer(Path(args.file)).public
    return {"key": public}, [f"  public key: {public}"], True
