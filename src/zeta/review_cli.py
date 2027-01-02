"""`zeta review`, `zeta receipt`, `zeta smt2`, `zeta key` and `zeta suggest`: everything around the proof itself."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

from zeta.anticheat import check_forbidden
from zeta.ast_nodes import FnDecl, Program
from zeta.cases import load_cases
from zeta.influence import RESULT, named
from zeta.keys import Signer, load_signers, new_key, resolve_passphrase
from zeta.parser import parse_source, read_source
from zeta.registry import PluginConfigError, ReviewError
from zeta.review import Deck, Record, _short, contract_sha256, deck, describe, load_record, person, record_text, says, sign, standing
from zeta.scenes import Case, Matters, Question, facts_of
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


def words(args: argparse.Namespace) -> Reply:
    from zeta.review_page import blank_words

    path = Path(args.file)
    program, _ = _contract(path)
    out = Path(args.out) if args.out else path.with_name(f"{_stem(path)}.zeta.words.json")
    try:
        with out.open("x", encoding="utf-8", newline="\n") as file:  # never replaces words that somebody wrote
            file.write(json.dumps(blank_words(program), ensure_ascii=False, indent=2) + "\n")
    except FileExistsError as exc:
        raise ReviewError(f"{out} exists already") from exc
    except OSError as exc:
        raise ReviewError(f"Cannot write {out}: {exc.strerror or exc}") from exc
    return {"spec_file": str(path), "out_file": str(out)}, [
        f"  words: {out}", "  Fill in what a reader outside the project calls these things, then use it with `zeta review ask --words`"], True


def ask(args: argparse.Namespace) -> Reply:
    from zeta.review_page import NO_WORDS, load_words, render, unnamed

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
    if args.words and (open_names := unnamed(program, words)):
        payload["unnamed"] = open_names
        lines.append(f"  without readable words: {', '.join(open_names[:12])}{', ...' if len(open_names) > 12 else ''}")
    if not result.questions:
        return {**payload, "out_file": None}, [*lines, "  Nothing is left to ask. No page was written"], True
    earlier = record.people().get(person(args.reviewer), []) if record is not None else []
    page = render(program, result, title=_stem(path), reviewer=args.reviewer or "", words=words, earlier=earlier)
    _write(out, page, [path, *records, *([words.path] if words.path else []), *([Path(args.cases)] if args.cases else [])])
    return {**payload, "out_file": str(out)}, [*lines, f"  page: {out}", "  Open it in a browser, or send it to the reviewer"], True


def diff(args: argparse.Namespace) -> Reply:
    from zeta.contract_diff import compare_contracts
    from zeta.review_page import NO_WORDS, load_words, render

    paths = {"A": Path(args.file), "B": Path(args.other)}
    (a, _), (b, _) = map(_contract, paths.values())
    examples = {c.function: c.inputs for c in reversed(load_cases(Path(args.cases)).cases) if c.expect == "accept"} if args.cases else {}
    words = load_words(Path(args.words), a) if args.words else NO_WORDS
    result = compare_contracts(a, b, examples)
    payload: dict[str, Any] = {**{side: str(p) for side, p in paths.items()}, "same": result.same, "interface": result.interface, "undecided": result.undecided}
    lines = [f"  {text}" for text in result.interface] + [f"  UNDECIDED {text}" for text in result.undecided]
    payload["situations"] = [{"function": s.function, "inputs": s.inputs, "objections": [
        {"contract": side, "line": line, "clause": clause, "refuses": outcome} for side, line, clause, outcome in s.objections]} for s in result.situations]
    for s in result.situations:
        lines.append(f"  {describe(Case(s.function, s.inputs))}")
        for side, line, clause, outcome in s.objections:
            what = "the input" if outcome is None else ", ".join(f"{k} = {_short(v)}" for k, v in outcome.items())
            lines.append(f"    only {side} refuses {what[:300]}: {paths[side].name}:{line} {clause[:200]}")
    if args.review:
        payload["answers"] = result.verdicts(load_record([Path(p) for p in args.review]))
        lines += [f"  {side} ({paths[side]}): {v['agree']} answer(s) agree, {v['disagree']} disagree, {v['open']} open" for side, v in payload["answers"].items()]
    if result.same:
        lines.append("  Both contracts are proved to mean the same")
    if args.out and result.situations:
        questions = result.questions()
        out = Path(args.out)
        _write(out, render(a, Deck(questions, contract_sha256(a), [], len(questions), 0, 0, 0, []), title=f"{_stem(paths['A'])}-diff", words=words),
               [*paths.values(), *map(Path, args.review), *(Path(p) for p in (args.words, args.cases) if p)])
        payload["out_file"] = str(out)
        lines.append(f"  page: {out} ({len(questions)} question(s); it does not say which contract is which)")
    return payload, lines, result.same


def repair(args: argparse.Namespace) -> Reply:
    from zeta.repair import propose, rewrite
    from zeta.review_page import NO_WORDS, load_words, render

    path = Path(args.file)
    program, text = _contract(path)
    records = [Path(p) for p in args.review]
    record = load_record(records)
    if args.ask and person(args.reviewer or "") not in record.people():
        raise PluginConfigError("--ask needs --reviewer with the name of somebody who answered before")
    words = load_words(Path(args.words), program) if args.words else NO_WORDS
    result = propose(program, record, limit_s=(args.timeout_ms or 120_000) / 1000)
    lines = [f"  the contract does not agree with {len(result.disagreeing)} answer(s); {result.tried} changed versions were tried"]
    payload: dict[str, Any] = {"spec_file": str(path), "disagreeing": [{"question": g.question.to_dict(), "says": says(g.question, g.answer)} for g in result.disagreeing],
                               "tried": result.tried, "finished": result.finished, "settled": result.settled}
    payload["proposals"] = [[{"function": m.owner, "part": m.part, "line": m.line, "before": m.before, "after": m.after} for m in r.changes] for r in result.repairs]
    for i, proposal in enumerate(result.repairs, start=1):
        lines.append(f"  version {i} agrees with every answer:")
        lines += [f"    {m.owner}, {m.part}: " + (f"line {m.line}: {m.before}  ->  {'(remove)' if m.after == 'true' else m.after}" if m.before else f"add {m.after}")
                  for m in proposal.changes]
    if not result.disagreeing:
        return payload, [*lines, "  Nothing has to be changed"], True

    def ask(questions: list[Question]) -> None:
        earlier = record.people()[person(args.reviewer)]
        deck_ = Deck(questions, contract_sha256(program), standing(earlier).latest, len(questions), 0, 0, 0, [])
        _write(Path(args.ask), render(program, deck_, title=_stem(path), reviewer=args.reviewer, words=words, earlier=earlier),
               [path, *records, *([words.path] if words.path else [])])
        payload["ask_file"] = str(args.ask)
        lines.append(f"  page: {args.ask} ({len(questions)} question(s) for {args.reviewer})")

    if not result.repairs:
        lines.append("  No version with few changes agrees with every answer" + ("" if result.finished else " (the time ran out; raise --timeout-ms)")
                     + ". Either more is wrong, or the answers contradict each other")
        unused = sorted({f"{f.function}: {named(f.path)}" for g in result.disagreeing if isinstance(g.question, Matters) and g.answer is not None
                         for f in facts_of(g.question, g.answer) if f.says == RESULT and result.explorer.agrees(f) is False})
        if unused:
            payload["unused"] = unused
            lines.append(f"  The contract never uses what matters to the reviewer ({', '.join(unused)}). A rule is missing, and only the reviewer knows it: ask")
        if further := result.follow_ups():
            payload["follow_ups"] = len(further)
            if args.ask:
                ask(further)
            else:
                lines.append(f"  {len(further)} question(s) would show what the rule is; --ask writes a page with them")
    elif result.settled and args.out:
        _write(Path(args.out), rewrite(text, result.repairs[0]), [path, *records, *([words.path] if words.path else [])])
        payload["out_file"] = str(args.out)
        lines.append(f"  proposal: {args.out}. It is not locked and not reviewed yet: run zeta review ask --review, zeta lock and zeta verify for it")
    elif not result.settled:
        lines.append("  The answers do not settle which version is meant" + ("" if args.ask else "; --ask writes a page with the missing question(s)"))
        if args.ask:
            ask(result.questions())
    return payload, lines, result.settled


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
    pw = resolve_passphrase(getattr(args, "passphrase_env", None))
    record, signer = load_record([path]), Signer(Path(args.key), passphrase=pw)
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
    findings, facts = verify_receipt(path, Path(args.sig) if args.sig else signature_path(path), signers, files, record,
                                     Path(args.after) if args.after else None)
    lines = [f"  ERROR [{f.rule}]: {f.message}" for f in findings]
    if not findings:
        lines = [f"  artifact: {files['artifact']} ({facts['target']}, sha256 {facts['artifact_sha256']})", f"  built and signed by: {facts['builder']}",
                 f"  contract reviewed by: {', '.join(facts['reviewers'])}"]
        lines += [f"  nothing that was signed for {args.after} is missing"] if args.after else []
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
    pw = resolve_passphrase(getattr(args, "passphrase_env", None))
    public = new_key(Path(args.file), passphrase=pw)
    enc_note = " (passphrase-encrypted)" if pw is not None else ""
    return {"key": public, "out_file": args.file, "encrypted": pw is not None}, [
        f"  public key: {public}", f"  private key: {args.file}{enc_note} (keep it secret and out of the repository)"
    ], True


def key_show(args: argparse.Namespace) -> Reply:
    pw = resolve_passphrase(getattr(args, "passphrase_env", None))
    public = Signer(Path(args.file), passphrase=pw).public
    return {"key": public}, [f"  public key: {public}"], True


def suggest(args: argparse.Namespace) -> Reply:
    from zeta.suggest import SuggestionError, insert
    from zeta.suggest import suggest as search

    path = Path(args.file)
    program, text = _read(path)
    result = search(program, limit_s=args.limit_ms / 1000, timeout_ms=args.timeout_ms)
    payload: dict[str, Any] = {
        "file": str(path), "guesses": result.guesses, "verified": result.verified,
        "loops": [{"function": h.function, "line": h.line, "invariants": h.invariants, "decreases": h.decreases} for h in result.loops],
        "bugs": [{"function": name, "input": inputs, "rule": fault.rule, "message": str(fault)} for name, inputs, fault in result.bugs],
        "unproved": [f.to_dict() for f in result.failures]}
    lines = []
    for name, inputs, fault in result.bugs:
        lines.append(f"  fn {name} is wrong, no invariant can help: {fault.rule}: {fault}")
        lines.append(f"    for example with {', '.join(f'{k} = {_short(v)}' for k, v in inputs.items()) or 'no input'}")
    for h in result.loops:
        lines.append(f"  fn {h.function}, loop on line {h.line}:")
        lines += [f"    invariant {{ {text}; }}" for text in h.invariants]
        lines += [f"    decreases {{ {h.decreases} }}"] if h.decreases else []
    for f in [f for f in result.failures if f.fn_name not in {name for name, _, _ in result.bugs}][:5]:
        lines.append(f"  still not proved: fn {f.fn_name}, {f.rule}" + (f" at line {f.line}" if f.line > 0 else ""))
    if result.verified and not result.loops:
        lines.append("  Nothing is missing: the program verifies as it is")
    elif result.verified:
        lines.append("  With these lines, the program verifies")
        if args.out:
            try:
                changed = insert(text, result)
            except SuggestionError as exc:
                return payload, [*lines, f"  {exc}"], False
            _write(Path(args.out), changed, [path])
            payload["out_file"] = str(args.out)
            lines.append(f"  program: {args.out}")
    elif not result.bugs:
        lines.append("  No proof was found. The lines above hold, but more is needed, or the program is wrong in a rare case")
    return payload, lines, result.verified
