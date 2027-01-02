"""Does the test suite notice when a defence is taken away?

Every entry removes one check from a copy of the source and runs the tests that are meant to protect it. All of
them have to fail. An entry that survives is a defence that nobody would miss, so either the test or the check is wrong.
Before that, the tests run with nothing taken away. They have to pass, or a failure would mean nothing.

    python benchmarks/defences.py [--jobs 4] [--only TEXT]
"""

from __future__ import annotations

import argparse
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from queue import Queue

ROOT = Path(__file__).resolve().parent.parent



def test_file(group: str) -> str:
    """Groups of v0.3 have a short name, later ones say their version."""
    return f"tests/test_{group}.py" if group.startswith("v0") else f"tests/test_v03_{group}.py"


# group: [(what is removed, source file, before, after)]
DEFENCES: dict[str, list[tuple[str, str, str, str]]] = {
    "astra_r4": [
        ("a case for which the answer is no", "edges.py", "                           and self.claims(f.says, get(f.inputs, path), f.of) and (", "                           and ("),
        ("only what is weaker is tried first", "instances.py", "        return e if not quantified(e) else z3.BoolVal(True)", "        return e if not quantified(e) else z3.BoolVal(False)"),
        ("which result somebody confirmed", "edges.py", "    return result is True if aim is None else result == aim and not isinstance(result, bool)", "    return result is not None"),
        ("which result was asked about", "edges.py", "f.function == function and f.path == path and f.aim == aim and f.inputs and", "f.function == function and f.path == path and f.inputs and"),
        ("a doubt about borderline cases", "edges.py", "                if never is None:\n                    raise Undecided(f\"Z3 cannot tell whether {function} can only just", "                if never is None:\n                    break\n                    raise Undecided(f\"Z3 cannot tell whether {function} can only just"),
        ("Rust input widths", "translation_check.py", "or -(2**63) <= value < 2**63", "or -(2**63) <= value < 2**64"),
        ('mathematical binders', 'verifier.py', 'reg.type_bounds(qv, btype, stored=False)', 'reg.type_bounds(qv, btype, stored=True)'),
        ('void promises', 'contract_diff.py', '        known = [a.requires, b.requires, loose.ensures(post)]', '        if not a.output_types:\n            continue\n        known = [a.requires, b.requires, loose.ensures(post)]'),
        ('explicit span caps', 'scenes.py', 'return own if self._last_storable(question, up) == own else None', 'return own'),
        ('invisible reviewer characters', 'keys.py', 'if not _invisible(c)', 'if unicodedata.category(c) != "Cf"'),
        ('valid inputs for decisions', 'influence.py', 'path, i, valid_only=True', 'path, i, valid_only=False'),
        ('opposite answers', 'review.py', '                for path in q.paths:\n                    if isinstance(q, Matters)', '                for path in ():\n                    if isinstance(q, Matters)'),
        ('receipt schema', 'chain.py', 'or not isinstance(r.get("complete"), bool) or', 'or'),
        ('distinct auditors', 'chain.py', 'len(complete) < signers.min_reviewers', 'len(review["reviewers"]) < signers.min_reviewers'),
        ('listed auditors', 'chain.py', 'elif complete.keys() - signers.auditors.keys():', 'elif False:'),
        ('zero proofs', 'smt2.py', 'if not report.passed:', 'if not report.passed or not collector.queries:'),
        ('large numerals', 'smt2.py', 'except ValueError as exc:\n                raise NotPrintable("integer', 'except OverflowError as exc:\n                raise NotPrintable("integer'),
        ('condition blocks', 'suggest.py', '        parser.parse_expr(allow_struct_lit=False)', "        while tokens[parser.pos].kind != 'LBRACE':\n            parser.pos += 1"),
        ('invalid hints', 'suggest.py', 'except (LexError, ParseError, TypeCheckError)', 'except LexError'),
        ('contract keyword', 'repair.py', 'at = blocks[change.owner, "ensures"][0]', 'at = text.rindex("ensures", 0, blocks[change.owner, "ensures"][1])'),
        ('invalid repairs', 'repair.py', 'except (LexError, ParseError, TypeCheckError)', 'except LexError'),
        ('proved negation', 'proved_rust.py', 'if isinstance(expr, UnaryOp) and expr.op == "-" and id(expr) in self.fits:', 'if False:'),
        ('single pass template', 'review_page.py', '    return re.sub("|".join(parts), lambda match: parts[match.group()], page)', '    for mark, text in parts.items():\n        page = page.replace(mark, text, 1)\n    return page'),
        ('keyword timeout', 'auditor.py', 'if "timeout" in kwargs:', 'if False:'),
    ],
    "review": [
        ("a contradicting answer blocks", "review.py", "False: result.against, None: result.unclear}", "False: result.usable, None: result.unclear}"),
        ("an answer that cannot be compared blocks", "review.py", "None: result.unclear}", "None: result.usable}"),
        ("an open answer blocks", "review.py", "            result.unsure.append(given)", "            pass"),
        ("near misses nobody ruled out block", "review.py", "    if coverage.undecided:\n        by_id", "    if False:\n        by_id"),
        ("no time left is not a proof", "review.py", 'late, verdict = True, "undecided"', 'late, verdict = True, "equivalent"'),
        ("basic points have to be answered", "review.py", "        if missing:\n            findings.append(Finding(\"ERROR\", \"REVIEW_INCOMPLETE\"", "        if False:\n            findings.append(Finding(\"ERROR\", \"REVIEW_INCOMPLETE\""),
        ("everybody says what makes a difference", "review.py", "        if left := explorer.unasked(name, [g.question for g in about], Matters):", "        if left := []:"),
        ("enough reviewers", "review.py", "    if complete < reviewers:", "    if False:"),
        ("one spelling per person", "keys.py", 'return " ".join(unicodedata.normalize("NFKC", visible.casefold()).split())', "return name"),
        ("two people, two answers", "review.py", "        if len(meant) > 1:", "        if False:"),
        ("a contract without a meaning", "review.py", "    if (undefined := explorer._undefined(explorer.models)) is not False:", "    if undefined := False:"),
        ("a contract that may have no meaning", "review.py", "    if (undefined := explorer._undefined(explorer.models)) is not False:", "    if undefined := explorer._undefined(explorer.models):"),
        ("the questions about borderline cases", "review.py", " for q, _ in explorer.edges.missing(name, facts)]", " for q, _ in []]"),
        ("a case that is not borderline", "edges.py", "and f.inputs and limits[i] <= self.met(function, f.inputs, aim)\n", "and f.inputs\n"),
        ("ranges that were judged for a few codes only", "edges.py", "f.of) and (f.of is None if values is None else set(values) <= set(f.of or ()))", "f.of) and True"),
        ("rules that are too strict", "edges.py", "            if self._alone(function, path) and not any(", "            if False and not any("),
        ("one person, two answers", "review.py", "        if len(said) > 1:", "        if False:"),
        ("a missing earlier session", "review.py", "    for digest in sorted(set().union(*before.values()) - by_digest.keys()):", "    for digest in ():"),
        ("what was said about the input of an unusable answer", "review.py", "(result.against if disagrees else result.obsolete)", "result.obsolete"),
        ("unsigned answers", "review.py", "            if signers is not None:\n                problem(\"REVIEW_UNSIGNED\"", "            if False:\n                problem(\"REVIEW_UNSIGNED\""),
        ("wrong signatures", "review.py", "        if not good:", "        if False:"),
        ("one key, two names", "review.py", "elif owners.setdefault(session.key, session.person) != session.person:", "elif False:"),
        ("keys of strangers", "review.py", "elif signers is not None and session.key not in signers.auditors.get(session.person, ()):", "elif False:"),
        ("no library, no signature", "review.py", '            problem("REVIEW_SIGNATURE_INVALID", session, str(exc))\n', ""),
        ("a signature serves one purpose", "keys.py", 'RECEIPT_DOMAIN = b"zeta-receipt-v0.3\\n"', "RECEIPT_DOMAIN = REVIEW_DOMAIN"),
        ("keys are not overwritten", "keys.py", 'open(path, "xb"', 'open(path, "wb"'),
        ("nobody is auditor and builder", "keys.py", "and not seen & set(keys)", ""),
        ("the fingerprint of the signers file", "keys.py", "expect(expected_sha256 is None or sha256 == expected_sha256.strip().lower()", "expect(True"),
        ("the lockfile remembers the answers", "review.py", 'if any(mine[k] != entry[k] for k in ("sha256", "sessions", "reviewers")):', "if False:"),
        ("the lockfile remembers the signers file", "review.py", '    if mine["signers_sha256"] != entry["signers_sha256"]:', "    if False:"),
        ("the lockfile remembers how many reviewers", "review.py", '    if mine["required"] < entry["required"]:', "    if False:"),
        ("a review that was never locked", "review.py", '        return [("REVIEW_NOT_LOCKED", "The lockfile records no review; run zeta lock --review first")]', "        return []"),
        ("unknown keys in a session", "review.py", "    _expect(required <= raw.keys() <= required | optional,", "    _expect(True,"),
        ("the order of the options", "review.py", "    options = sorted(question.options,", "    options = list(question.options) or sorted(question.options,"),
    ],
    "codes": [
        ("a list of names never replaces a file", "review_cli.py", "        with out.open(\"x\", encoding=\"utf-8\", newline=\"\\n\") as file:", "        with out.open(\"w\", encoding=\"utf-8\", newline=\"\\n\") as file:"),
        ("one name does not hide the other codes", "review_page.py", "v if k == \"values\" and any(v.values()) else _filled(v)", "_filled(v)"),
        ("the page does not show the limit that it asks for", "review_page.js", "  if (open !== undefined && path === open) return moving();\n", ""),
        ("a question with a situation stands alone", "review_page.js", "const free = q => q.kind === \"span\" && !Object.keys(q.inputs).length;", "const free = q => q.kind === \"span\";"),
        ("results that are codes", "edges.py", "            self._aims[function] = [None] if answers_yes(model) else [v for v in codes if v != spare]", "            self._aims[function] = [None] if answers_yes(model) else []"),
        ("all results but one", "edges.py", "else [v for v in codes if v != spare]", "else [v for v in codes if v != spare][:1]"),
        ("which result was asked about, whatever the rest is", "edges.py", "and f.path == path and f.aim == aim and not f.inputs\n", "and f.path == path and not f.inputs\n"),
        ("a doubt about the results", "edges.py", "                    raise Undecided(f\"Z3 cannot tell which results {function} can have\")", "                    return []"),
        ("an index is no code", "mutate.py", "                    return False\n                compared = True", "                    pass\n                compared = True"),
        ("the result is part of the question", "scenes.py", "                **({} if self.aim is None else {\"result\": self.aim})}", "                }"),
        ("yes is no code", "edges.py", "    return answers_yes(model) if aim is None else model.returns_value and is_int_type(model.fn.return_type)", "    return True"),
        ("a result that the type does not have", "scenes.py", "if r != fact.aim and conforms(r, fn.return_type, self.interp.structs, self.interp.enums)]", "if r != fact.aim]"),
        ("a result that must be a number", "review.py", "    _expect(\"result\" not in raw or _is_int(aim) or _is_variant(aim), f\"{where}: result must be an integer, or a value of an enum\")\n", ""),
    ],
    "questions": [
        ("codes that are never mentioned", "mutate.py", "        codes[name] |= set(range(most[name] + 1))", "        pass"),
        ("an amount in place of a constant", "mutate.py", "                    for other in amounts:", "                    for other in ():"),
        ("an amount that was left out", "mutate.py", "                        for extra in inputs:", "                        for extra in ():"),
        ("every amount counts at the edge", "mutate.py", "                for at in (node.left, across):", "                for at in ():"),
        ("each branch has its own edge", "mutate.py", "                    for sign in (\"+\", \"-\"):\n                        new = BinOp(sign, node,", "                    for sign in ():\n                        new = BinOp(sign, node,"),
        ("the edge of a step", "mutate.py", "            for sign in (\"+\", \"-\"):  # one step", "            for sign in ():  # one step"),
        ("amounts are no codes", "mutate.py", "    for name in most.keys() - amounts:", "    for name in most:"),
        ("a changed helper changes every clause that needs it", "contract_checks.py", "for name in spec_calls([expr], self.spec_fns)))", "for name in ()))"),
        ("an input that the contract ignores", "influence.py", "        if path not in seen.ensures | seen.copied:\n            return False", "        if path not in seen.ensures | seen.copied:\n            return True"),
        ("an input that is checked and then ignored", "influence.py", "ways.append(lambda: _not(self.exists(\"both\", function, path)))\n            return", "ways.append(lambda: True)\n            return"),
        ("an input that should make no difference", "influence.py", "            return None if changes is None else False", "            return True"),
        ("an input of which all values are accepted", "influence.py", "        return True if says == NOTHING else", "        return True if says else"),
        ("a doubt about differences", "influence.py", "        found = _not(self.explorer._never(variables, *claims))", "        found = self.explorer._never(variables, *claims) is False"),
        ("a doubt about one of several reasons", "influence.py", "        result = None if answer is None else result", "        pass"),
        ("what a clause looks at after the call", "influence.py", "if self._overlaps(target, self.afterwards) or source", "if source"),
        ("kept and set at the same time", "influence.py", " or source == target and any(self._conflict((source, target), c) for c in self.copies)", ""),
        ("keeping a value is no difference", "influence.py", "        if path[0] in post:\n            other", "        if False:\n            other"),
        ("a limit of the contract is not a matter of storage", "scenes.py", "possible(last + sign, roomy=True) != z3.sat or possible(end, roomy=True) != z3.sat:", "False:"),
        ("people should know about limits within reach", "scenes.py", "        if abs(last) < _VAST or", "        if"),
        ("nothing fits beyond the last value that fits", "scenes.py", "        return last if self._never([(x, t), *terms], beyond, model.ensures(post, env)) else None", "        return last"),
        ("amounts below zero are not a matter of storage", "scenes.py", 'return [v >= 0] if t.name == "u64" else []', "return []"),
        ("a doubt about ranges", "edges.py", "        return False if True in wrong else None if None in wrong else True", "        return True not in wrong"),
        ("exceptions between the ends of a range", "edges.py", "        if not within(None):\n            return None\n", "        return None\n"),
        ("too long to judge is not wrong", "scenes.py", "                except Undecided:\n                    continue\n                found.append((values, frozenset(broken)))", "                except Undecided:\n                    broken.add(i)\n                found.append((values, frozenset(broken)))"),
        ("a doubt about exceptions, whatever the rest is", "edges.py", "                    return None if answer == z3.unknown else answer == z3.sat\n", "                    return answer == z3.sat\n"),
        ("both answers are permitted", "edges.py", "            result = None if any(sure(yes(x == g)) for g in gaps) else", "            result ="),
        ("a limit that decides nothing here", "edges.py", "left == right + step), *decides)", "left == right + step))"),
        ("each group with its own limits", "edges.py", "                left = [goal for goal in left if not met.issuperset(goal)]", "                left = []"),
        ("each kind of person at every limit", "edges.py", "left = [[k, i] for k in kinds for i in range(kinds.start)] + ", "left = "),
        ("each code at every limit", "edges.py", "(is_bool_type(t) or aim is None and path in codes)", "is_bool_type(t)"),
        ("a range that is too wide", "edges.py", "            wrong.append(no(*asked, claimed))", "            pass"),
        ("a value of which people say wrongly that it is possible", "edges.py", "            wrong += [None if (can := yes(equals(x, v))) is None else not can for v in sorted(ends)]", "            pass"),
        ("a range that is not the possible one", "edges.py", "                wrong.append(None if same is None else not same)", "                pass"),
        ("what is refused whatever the rest is", "edges.py", "                    if refused:  # otherwise", "                    if False:  # otherwise"),
        ("what is never refused", "edges.py", "                    if refused:  # otherwise", "                    if True:  # otherwise"),
        ("the borderline case itself", "edges.py", "            if not any(met <= other for other in said):", "            if False:"),
    ],
    "lists": [
        ("what is in a list, apart from its length", "influence.py", "([path, (*path, _ELEMENT)] if isinstance(t, ArrayType) else [path])", "[path]"),
        ("other items, but as many as before", "influence.py", "            apart = z3.And(apart, length(one) == length(two))\n", "            pass\n"),
        ("lists as long as the contract allows", "scenes.py", "            for name in users:  # \"at most 100 items\"", "            for name in ():  # \"at most 100 items\""),
        ("a rule about one list", "influence.py", "if len({whole(p) for p in self.into}) > 1 else", "if len(self.into) > 1 else"),
        ("equal items are shown together", "review_page.js", "    if (to - from < 3) to = from;\n", "    to = from;\n"),
    ],
    "answers": [
        ("everybody says what can change each part", "review.py", "        for general in explorer.decisions(name, [g.question for g in about]):", "        for general in []:"),
        ("what the reviewer says about a part", "scenes.py", "                return self.influence.agrees_about_answer(fact.function, fact.path, fact.says, fact.output)", "                return True"),
        ("an answer nobody can work out", "review.py", "            if explorer.reply(general) is None:", "            if False:"),
        ("a doubt whether there is one value", "influence.py", "if self.one_answer(function, path) is not False] if", "if self.one_answer(function, path) is True] if"),
        ("a doubt whether an input changes this part", "scenes.py", "self.influence.agrees_about_answer(function, path, True, output) is not True and", "self.influence.agrees_about_answer(function, path, True, output) is False and"),
        ("an input that is only copied elsewhere", "scenes.py", "self.influence.agrees(function, path, RESULT) is not False]", "self.influence.expected(function, path) == RESULT]"),
        ("an item that depends on its own old value", "scenes.py", "            hidden = [path for path in paths if", "            hidden = [path for path in paths if path != output and"),
        ("rows that are not all answered with no", "scenes.py", "if path not in known and self.influence.decides(function, path, output)][:len(left)]}", "if False]}"),
        ("every part and not the answer alone", "influence.py", "            varying = [path for path, _ in self.explorer._output_leaves(model) if", "            varying = [path for path, _ in self.explorer._output_leaves(model) if path == _ANSWER and"),
        ("an input that is said to change nothing", "influence.py", "            return _not(self.decides(function, path, output))", "            return True"),
        ("what is only counted does not decide", "influence.py", " for i, clause in enumerate(model.fn.ensures) if _only_about(clause, model.fn, output)]", " for i, clause in enumerate(model.fn.ensures)]"),
        ("an example although the solver gave up", "influence.py", "return True if found is None and isinstance(self.explorer._find(variables, *claims), list) else found", "return found"),
        ("finding nothing proves nothing", "influence.py", "return True if found is None and isinstance(self.explorer._find(variables, *claims), list) else found", "return isinstance(self.explorer._find(variables, *claims), list) if found is None else found"),
        ("an input that cannot vary alone", "influence.py", "ways.append(lambda: _not(self.exists(\"both\", function, path)))\n        return", "ways.append(lambda: True)\n        return"),
        ("a part can depend on the rest of the outcome", "influence.py", "self._exists(model, *self.answers(model, path, model.fn.ensures, output))", "self._exists(model, *self.answers(model, path, few, output))"),
        ("everybody says what can change at all", "review.py", "        if left := explorer.unasked(name, [g.question for g in about], Changes):", "        if left := []:"),
        ("what the reviewer says about change", "scenes.py", "                return None if moves is None else moves == fact.says", "                return True"),
        ("a change nobody can work out", "review.py", "            if explorer.reply(Changes(name, left)) is None:", "            if False:"),
        ("the page wants an answer for every item", "review_page.js", "  if (q.kind === \"decides\") return q.paths.every(p => a.answers && t(\"answers\")[a.answers[p.join(\".\")]]);", "  if (q.kind === \"decides\") return true;"),
        ("the page wants to know what can change", "review_page.js", "  if (q.kind === \"changes\") return q.paths.every(p => a.moves && t(\"moves\")[a.moves[p.join(\".\")]]);", "  if (q.kind === \"changes\") return true;"),
    ],
    "compared": [
        ("an exception that was forgotten", "scenes.py", "*exception_mutants(items), ", ""),
        ("an exception to one of several conditions", "mutate.py", "                        yield (*place, (side, None)), part", "                        pass"),
        ("everybody says what has to be compared", "review.py", "        if left := explorer.unasked(name, [g.question for g in about], Compared):", "        if left := []:"),
        ("what the reviewer says about comparisons", "scenes.py", "                return None if mine is None else mine == fact.says", "                return True"),
        ("a doubt about comparisons", "scenes.py", "                return None if mine is None else mine == fact.says", "                return mine is None or mine == fact.says"),
        ("a comparison nobody can work out", "review.py", "            if explorer.reply(Compared(name, left)) is None:", "            if False:"),
        ("values that are only wrong together", "influence.py", "[model.requires, fine, z3.Not(refused)]", "[model.requires, fine, refused]"),
        ("exceptions within the limits are compared", "scenes.py", "Edges.inside(x, fact.says)))", "Edges.inside(x, replace(fact.says, gaps=frozenset()))))"),
        ("exceptions have to be asked for", "review.py", '        _keys(raw, {"allowed", "low", "high", "gaps"}, set(), where)', '        _keys(raw, {"allowed", "low", "high"}, {"gaps"}, where)\n        raw.setdefault("gaps", [])'),
        ("one item alone cannot be compared", "review_page.js", "[p.join(\".\")]]) && !lonely(q, a);", "[p.join(\".\")]]);"),
        ("an instance of another formula", "instances.py", "            done[key] = e, _without(e, depth)\n", "            done[key] = None, _without(e, depth)\n"),
        ("proofs without luck", "scenes.py", "        if self._grounded(variables, claims):\n            return True\n", ""),
        ("the limit is work and not time", "instances.py", '    solver.set("rlimit", ms * _WORK_PER_MS)\n', ""),
    ],
    "tables": [
        ("a code does not hide an amount", "scales.py", "        if amounts == [(\"result\",)] and ex.edges.results(function):", "        if ex.edges.results(function):"),
        ("yes or no does not hide an amount", "scales.py", "        if amounts == [(\"result\",)] and ex.edges.results(function):", "        if ex.edges.aims(function):"),
        ("numbers of every size", "review.py", " for q, _ in explorer.scales.missing(name, facts)]", " for q, _ in []]"),
        ("a list of outcomes does not say what comes out", "scales.py", "            return asked is not None and isinstance(asked[0], Choice)", "            return True"),
        ("two inputs together", "scales.py", "        size = 2 if self.simple(function) and 2 <= len(factors) <= MAX_FACTORS else 1", "        size = 1"),
        ("really large numbers", "scales.py", "        levels.append((top - room // 2, top, top))", "        levels.append((top // 1000, top, top // 1000))"),
        ("a doubt about what is acceptable", "scales.py", "                raise Undecided(f\"Z3 cannot tell whether {function} accepts numbers of this size\")", "                return False"),
        ("what is the same in every row is shown", "review_page.js", 'fixed.length ? [h("p"', 'false ? [h("p"'),
        ("all rows have to be filled in", "review_page.js", "const done = STEPS.filter(rows => rows.every(complete)).length", "const done = STEPS.filter(rows => rows.some(complete)).length"),
    ],
    "chain": [
        ("a receipt signed by a stranger", "chain.py", "    if builder is None:\n        findings", "    if False:\n        findings"),
        ("a changed receipt", "chain.py", "or not valid(key, value, RECEIPT_DOMAIN, data) \\\n", "or False \\\n"),
        ("a signature file about another receipt", "chain.py", '            or signature.get("receipt_sha256") != hashlib.sha256(data).hexdigest():', "            or False:"),
        ("a receipt that does not say VERIFIED", "chain.py", '    if receipt.get("status") != "VERIFIED":', "    if False:"),
        ("files that are not the ones in the receipt", "chain.py", '        if actual != receipt.get(f"{label}_sha256"):', "        if False:"),
        ("a build without a review", "chain.py", "    if not review:\n", "    if False:\n"),
        ("a review checked with other signers", "chain.py", '    elif review.get("signers_sha256") != signers.sha256:', "    elif False:"),
        ("a review of another contract", "chain.py", '    elif not isinstance(review.get("contract_sha256"), str) or review["contract_sha256"] != receipt.get("contract_sha256"):', "    elif False:"),
        ("too few reviewers in the receipt", "chain.py", "    elif len(complete) < signers.min_reviewers:", "    elif False:"),
        ("answers that are not the ones in the receipt", "chain.py", '        if record.sha256 != review.get("record_sha256"):', "        if False:"),
        ("going back to an old contract", "chain.py", "        if missing := remembered.keys() - _answers_in(review).keys():", "        if missing := set():"),
        ("an older receipt without a review", "chain.py", "        if not problems and not remembered:", "        if False:"),
        ("an older receipt that is not genuine", "chain.py", "        findings += problems\n", ""),
        ("the build refuses a key that is not a builder's", "chain.py", "    if signers is None or signers.builder_of(signer.public) is not None:", "    if True:"),
    ],
    "cross_check": [
        ("a counterexample from cvc5", "cross_check.py", '    if reply["answer"] == "sat":\n        return Finding(', '    if reply["answer"] == "sat":\n        return None and Finding('),
        ("no answer from cvc5", "cross_check.py", '    return Finding("ERROR", "CROSS_CHECK_UNDECIDED", f"cvc5 could not confirm', '    return None and Finding("ERROR", "CROSS_CHECK_UNDECIDED", f"cvc5 could not confirm'),
        ("requires clauses that nothing satisfies", "cross_check.py", '        if reply["answer"] == "unsat":\n            return Finding(', '        if reply["answer"] == "unsat":\n            return None and Finding('),
        ("answers to another question", "cross_check.py", '            if reply["query"] != i or reply["sha256"] !=', '            if False and reply["sha256"] !='),
        ("missing answers", "cross_check.py", "        if code != 0 or len(replies) != len(found):", "        if False:"),
        ("only unsat, sat and unknown are answers", "cross_check.py", '            if reply["answer"] not in ("unsat", "sat", "unknown"):', "            if False:"),
        ("a missing solver", "cross_check.py", '        return PluginOutput([Finding("ERROR", "CROSS_CHECK_UNAVAILABLE", str(exc))], details)', "        return PluginOutput([], details)"),
        ("only the complete question can be refuted", "smt_worker.py", '(answer == "sat" and i == last)', 'answer == "sat"'),
        ("a program that never reached the proofs", "smt2.py", "    if not report.passed:", "    if False:"),
        ("operators outside the list", "smt2.py", '            raise NotPrintable(f"operator {e.decl().name()}")', '            name = "true"'),
    ],
    "translation": [
        ("a different result", "translation_check.py", '    rule = "TRANSLATION_MISMATCH" if c.kind == "verified" else "GUARD_CHANGES_RESULT"\n', '    return None\n    rule = ""\n'),
        ("a guard that lets something through", "translation_check.py", "        return None if refused else (", "        return None if True else ("),
        ("a proof that does not hold in a run", "translation_check.py", "        for inputs, fault in found.faults[:1]:", "        for inputs, fault in ():"),
        ("a function that never ran", "translation_check.py", "        if not accepted:\n            trial.findings.append(", "        if not accepted:\n            (lambda *_: None)("),
        ("code that stops half-way", "translation_check.py", '    except CannotRun as exc:\n        return [Finding("ERROR", exc.rule, str(exc))]', "    except CannotRun as exc:\n        return []"),
        ("runs without an answer", "translation_check.py", '    if len(replies) != trial.details["runs"]:', "    if False:"),
        ("arrays of different sizes", "sampling.py", "        for wish in wishes[:4 * MAX_WISHES]:", "        for wish in ():"),
        ("elements that differ", "sampling.py", "for array in arrays for wish in self._lists(array, numbers)]", "for array in () for wish in self._lists(array, numbers)]"),
        ("the same inputs every time", "sampling.py", "            solver = z3.SimpleSolver(ctx=fresh)\n", "            asserted = [entry[p.name] == entry[p.name] for p in fn.params] + conditions\n            solver = z3.SimpleSolver()\n"),
        ("branches without a run are named", "translation_check.py", "        for line, col, way in missing:", "        for line, col, way in ():"),
        ("a tuple is not a list", "generated_runner.py", "        if type(value) is not list:", "        if False:"),
    ],
    "proved_rust": [
        ("every path has to fit", "proved_rust.py", "for node, answers in walk.asked.items() if None not in answers}", "for node, answers in walk.asked.items()}"),
        ("both solvers have to say so", "proved_rust.py", '    lost = {node for (node, _), reply in zip(flat, replies) if reply["answer"] != "unsat"}', "    lost = set()"),
        ("int is not wider than 64 bits", "proved_rust.py", '                if name != "int" or id(expr) in self.fits:', "                if True:"),
        ("copies where the callee can write", "proved_rust.py", "elif isinstance(arg, (VarExpr, FieldExpr, IndexExpr)) and _root(arg) not in written:", "elif isinstance(arg, (VarExpr, FieldExpr, IndexExpr)):"),
        ("it brings its company", "registry.py", 'COMPANIONS = {"proved-rust": ("cross-check", "boundary-guard", "translation-check")}', "COMPANIONS = {}"),
        ("name collisions", "proved_rust.py", "    if findings:\n        return PluginOutput(findings)", "    if False:\n        return PluginOutput(findings)"),
        ("unsafe is part of the name", "proved_rust.py", 'return f"pub unsafe fn {self.prefix}', 'return f"pub fn {self.prefix}'),
        ("arrays that take no memory can be longer", "proved_rust.py", "        if isinstance(t, ArrayType) and not takes_no_memory(t.elem, self.structs):", "        if isinstance(t, ArrayType):"),
        ("their length may not fit into 64 bits", "codegen.py", "if isinstance(array, ArrayType) and takes_no_memory(array.elem, self.structs):", "if False:"),
    ],
    "diff": [
        ("not knowing is not agreement", "contract_diff.py", "return not self.situations and not self.interface and not self.undecided", "return not self.situations and not self.interface"),
        ("another interface", "contract_diff.py", "return not self.situations and not self.interface and not self.undecided", "return not self.situations and not self.undecided"),
        ("contracts without a meaning", "contract_diff.py", "        if (undefined := explorer._undefined(explorer.models)) is not False:", "        if undefined := False:"),
        ("contracts that may have no meaning", "contract_diff.py", "        if (undefined := explorer._undefined(explorer.models)) is not False:", "        if undefined := explorer._undefined(explorer.models):"),
    ],
    "repair": [
        ("a missing rule is written down", "repair.py", "    yield from _further_rules(items, wrong)", "    pass"),
        ("a cap or a minimum is written down", "repair.py", "                for value in named:\n", "                for value in ():\n"),
        ("asking what is only wrong together", "repair.py", "        return found\n\n    def said(", "        return []\n\n    def said("),
        ("writing down what is only wrong together", "repair.py", "    yield from _valid_together(items, wrong)\n", ""),
        ("asking on when nothing fits", "repair.py", "        return list({i: q for q in found if (i := question_id(q)) not in known}.values())[:most]", "        return []"),
        ("the proposal is what was tested", "repair.py", "    if contract_sha256(program) != contract_sha256(Program(repair.items)):", "    if False:"),
    ],
    "audit": [
        ("bad luck is no verdict", "auditor.py", "for seed in RETRY_SEEDS if result == z3.unknown else ():", "for seed in ():"),
        ("a retry asks the same question", "auditor.py", "            again.add(*self.assertions())\n", ""),
        ("a retry keeps the assumptions", "auditor.py", "again.check(*assumptions)", "again.check()"),
        ("no answer after every retry", "auditor.py", "                self._answered = again\n                break\n        return result", "                self._answered = again\n                break\n        return z3.sat if result == z3.unknown else result"),
    ],
    "suggest": [
        ("the verifier has the last word", "suggest.py", "result.verified = report.passed", "result.verified = True"),
        ("hints cannot change the contract", "suggest.py", "contract_sha256(program) != contract or ", ""),
        ("the finished file is verified", "suggest.py", " or not verify_program(program).passed", ""),
    ],
    "v04_frontends": [
        ('the index is worked out after the value', 'wp.py', '            value = self._whole(s.value, env)  # first: it may change what the left side means\n            self._assign(s.target, value, env)', '            before = dict(env)\n            value = self._whole(s.value, env)\n            self._assign(s.target, value, before)\n            env.update(before)'),
        ('requires that nothing satisfies', 'wp.py', '        if reply["answer"] == "unsat":\n            return Finding("ERROR", "WP_VACUOUS"', '        if False:\n            return Finding("ERROR", "WP_VACUOUS"'),
        ('the types belong to the question whether anything satisfies requires', 'verifier.py', '        solver.add(*about_types)\n', ''),
        ('the meaning of a measure in the second frontend', 'wp.py', '            self._prove("spec_domain", "decreases has a meaning", fn.decreases.span, defined)\n', ''),
        ('the meaning of a measure in the first frontend', 'verifier.py', '                    if domain:\n                        self._add_obligation(', '                    if False:\n                        self._add_obligation('),
        ('what the end of a loop says', 'wp.py', '        self.obligations = proved\n        self._assume(t.not_(condition))', '        self.obligations, self._facts = proved, start\n        self._assume(t.not_(condition))'),
        ('a loop forgets only what it changes', 'wp.py', '            if isinstance(s, LetStmt):\n                local |= {s.name}\n            elif isinstance(s, AssignStmt):\n                target = s.target', '            if isinstance(s, AssignStmt):\n                target = s.target'),
        ('equal maps in the second frontend', 'wp.py', 'terms.and_(terms.eq(there, also), terms.implies(there, same))', 'terms.and_(terms.eq(there, also), same)'),
        ('keys that are in the map, second frontend', 'wp.py', 'e.span, self.terms.apply(container[0], place))', 'e.span, self.terms.true)'),
        ('keys that are in the map, first frontend', 'verifier.py', 'present, part, held = minfo.has(whole, place), minfo.get(whole, place), of.val', 'present, part, held = z3.BoolVal(True), minfo.get(whole, place), of.val'),
        ('keys that Python, Rust and the proof compare alike', 'typecheck.py', '        self.error(f"Map key type must be', '        return\n        self.error(f"Map key type must be'),
        ('a constant array holds a value, not a name', 'smt2.py', '            outside, self.spelled_out = self.spelled_out, True\n', '            outside = self.spelled_out\n'),
    ],
    "v04_proofs": [
        ('steps without a reason', 'smt_worker.py', 'sum(r in ("hole", "trust", "undefined") for r in rules)', '0'),
        ('a proof ends in a contradiction', 'smt_worker.py', '    if not rules or not re.search(r"\\(step [^\\s()]+ \\(cl\\) ", text):', '    if not rules:'),
        ('only valid is valid', 'wp.py', 'for i, opinion in zip(complete, opinions):\n            if opinion != "valid":', 'for i, opinion in zip(complete, opinions):\n            if opinion == "invalid":'),
        ('an obligation without a proof', 'wp.py', '            report("ERROR", "PROOF_MISSING", i,', '            report("WARNING", "PROOF_MISSING", i,'),
        ('a checker that believes everything', 'proof_checker.py', 'if self.check(_QUESTION.format("q"), proof) == "valid":', 'if False:'),
        ('a checker that believes nothing', 'proof_checker.py', '(answer := self.check(_QUESTION.format("p"), proof)) != "valid"', '(answer := self.check(_QUESTION.format("p"), proof)) == ""'),
        ('another program with that name', 'proof_checker.py', '        if not re.fullmatch(r"carcara', '        if False and not re.fullmatch(r"carcara'),
        ('the exit code of the checker', 'proof_checker.py', 'return text if code == 0 else', 'return text if code is not None else'),
        ('the time limit of the checker', 'proof_checker.py', '        if problem is not None:\n            raise CheckerProblem(', '        if problem is not None:\n            return "valid"\n            raise CheckerProblem('),
        ('nobody claims a check that did not happen', 'wp.py', 'third_party: dict[str, Any] = {"status": "not requested"}', 'third_party: dict[str, Any] = {"status": "done"}'),
        ('the rules of arithmetic are true', 'alethe.rare', '  :conclusion (= (mod t1 1) 0))', '  :conclusion (= (mod t1 1) 1))'),
        ('asking for a checker runs it', 'plugins.py', ', ("wp-cross-check", self.proof_checker)):', '):'),
    ],
    "v04_build": [
        ('a module is written with everything else', 'codegen.py', '        also["wasm"] = wasm_path, wasm\n', '        wasm_path.write_bytes(wasm)\n'),
        ('a module never lands on another file', 'codegen.py', 'for path in (cargo_toml_path, wasm_path) if path', 'for path in (cargo_toml_path,) if path'),
        ('rustc did not answer', 'artifacts.py', '            raise WasmFailed("RUSTC_TIMEOUT", f"rustc timed out', '            return b"\\0asm", None\n            raise WasmFailed("RUSTC_TIMEOUT", f"rustc timed out'),
        ('rustc did not start', 'artifacts.py', '            raise WasmFailed("RUSTC_NOT_FOUND", f"rustc could', '            return b"\\0asm", None\n            raise WasmFailed("RUSTC_NOT_FOUND", f"rustc could'),
        ('rustc refused', 'artifacts.py', '        if done.returncode != 0:\n            raise WasmFailed(', '        if False:\n            raise WasmFailed('),
        ('something that is no module', 'artifacts.py', '    if not data.startswith(b"\\0asm"):', '    if False:'),
        ('a module of another build', 'codegen.py', '                elif wasm_path.exists():', '                elif False:'),
        ('the module itself is run', 'translation_check.py', '    if exports and wasm is not None and not any(', '    if False and not any('),
        ('a module that is not run is an error', 'translation_check.py', '        raise CannotRun("WASM_NOT_RUN", "node not found on PATH")', '        return []'),
        ('entry points go through the guard', 'artifacts.py', '        if guards is not None:\n            call = ', '        if False:\n            call = '),
        ('a function without a guard has no entry point', 'artifacts.py', '        elif guards is not None and fn.name not in guards:', '        elif False:'),
        ('names of entry points', 'artifacts.py', '        if export_name(fn) in declared:', '        if False:'),
        ('names of entry points are valid', 'artifacts.py', 'pub extern "C" fn {export_name(fn)}(', 'pub extern "C" fn zeta_export_{gen._rs_ident(fn.name)}('),
        ('an enum from outside is one of its variants', 'artifacts.py', '_ => {panic}("not a {p.type_ann.name}") }})\'', "_ => {gen._rs_ident(p.type_ann.name)}::{gen._rs_ident(gen.enums[p.type_ann.name].variants[0])} }})'"),
        ('the memory of a module is used again', 'artifacts.py', 'self::_zeta_arena::ARENA.reset();', ''),
        ('alloc for copied slices', 'artifacts.py', '"::alloc::" in code or ".to_vec()" in code', '"::alloc::" in code'),
        ('names that Cargo accepts', 'artifacts.py', 'in keywords | _NO_CRATE else', 'in keywords else'),
        ('text in the manifest', 'artifacts.py', 'if c.isprintable() and c not in \'"\\\\\' else', 'if True else'),
        ('names of enum variants in Python', 'codegen.py', 'if name == "mro" or (name[0] == name[-1] == "_") else name', 'if False else name'),
        ('how deep a calculation may go', 'interp.py', '        if self._depth >= MAX_DEPTH:', '        if False:'),
        ('an expression that is nested too deeply', 'interp.py', '    except RecursionError as exc:\n        raise Undecided(', '    except RecursionError as exc:\n        raise ValueError('),
        ('a name that a block hides', 'interp.py', '                    self.env[name] = value\n\n    def statement', '                    pass\n\n    def statement'),
        ('the neighbours of a key', 'interp.py', '                found |= {point - 1, point, point + 1}', '                found |= {point}'),
        ('numbers around old maps', 'boundary.py', 'found.maps.append(OldExpr(where, e.span, inferred_type=where.inferred_type) if before else where)', 'found.maps.append(where)'),
        ('keys outside their type', 'boundary.py', '            return f"<{self.gen._rs_type(mt.key)} as ::std::convert::TryFrom<{_I128}>>::try_from({key}).ok()"\n', '            return f"{_SOME}(({key}) as {self.gen._rs_type(mt.key)})"\n'),
        ('files in the receipt', 'codegen.py', ', "artifact": artifact_sha, **also_sha}', ', "artifact": artifact_sha}'),
        ('numbers without limits in the receipt', 'receipt.py', '        return _uses_int(t.key, structs) or _uses_int(t.val, structs)', '        return _uses_int(t.val, structs)'),
    ],
    "v04_review": [
        ('a case of a match that treats two variants alike', 'mutate.py', '            yield "dropped-condition", replace_at(e, (("arms", i),), e.arms[(i + 1) % len(e.arms)].body)\n', '            pass\n'),
        ('another variant', 'mutate.py', '            yield "constant", EnumLit(e.enum_name, other, span)\n', '            pass\n'),
        ('the values of an enum that occur', 'scenes.py', '            return [v for v in named if not missing[v]]\n', '            return named[:1]\n'),
        ('keys of maps mean the same when they are read from a file', 'review.py', '    now = replace(now, given=[_typed(explorer, g) for g in now.given])\n', ''),
        ('a value of an enum is one that the contract has', 'review.py', '                if values is None or not set(values) <= set(named):\n', '                if values is None:\n'),
        ('the text of a value of an enum', 'review.py', 'return isinstance(raw, str) and raw.count("::") == 1 and', 'return isinstance(raw, str) and'),
        ('the number of items stays hidden', 'review_page.js', '  if (type.t === "array" && open !== undefined && open === path + ".#") {', '  if (false) {'),
        ('items that only show where the list ends', 'review_page.js', '    while (end > 1 && alike(value[end - 1], value[0])) end--;\n', ''),
        ('an empty list is not called empty', 'review_page.js', '    if (!value.length) return h("div", { class: "nested" }, moving(), h("div", { class: "hint" }, t("free")));\n', '    if (!value.length) return h("span", {}, t("empty"));\n'),
        ('the same key twice', 'review_page.js', 'new Set(value.map(([k]) => String(k))).size < value.length ? t("twice") : null', 'null'),
        ('a map from the situation becomes a draft', 'review_page.js', '{ s.value = copy(draftOf(p.before, p.type)); redraw(); }', '{ s.value = copy(p.before); redraw(); }'),
        ('names of variants', 'review_page.py', '        found.extend(f"{name}::{v}" for v in wanted["variants"]', '        found.extend(f"{name}::{v}" for v in ()'),
        ('names of variants that do not exist', 'review_page.py', 'known(known(entry, ("variants",), f"enum {name}").get("variants", {}), enums[name].variants, f"variants of {name}").values()', 'entry.get("variants", {}).values()'),
        ('an empty array says nothing about other items', 'edges.py', '        if _is_len_path(path) and not get(inputs, path[:-1]):\n            return self._any_items', '        if False:\n            return self._any_items'),
        ('a length that only other items allow', 'edges.py', '                left.append(x != doubtful[0])\n            return None\n', '                left.append(x != doubtful[0])\n            return False\n'),
        ('made-up items prove nothing', 'scenes.py', '            if made_up and yes and v:\n                continue', '            if False:\n                continue'),
        ('more items than anybody can be shown', 'edges.py', '        for inputs, lengths, goal in self._vast.get((function, aim), ()):\n', '        for inputs, lengths, goal in ():\n'),
        ('a limit for more items than anybody can be shown', 'scenes.py', '            if isinstance(t, ArrayType):\n                yield from self._limits_of_length(', '            if False:\n                yield from self._limits_of_length('),
        ('the limit of a length is compared', 'scenes.py', 'fact.kind == "span" or fact.kind == "limit" and fact.path[-1] == "#":\n            return', 'fact.kind == "span":\n            return'),
        ('an answer that names a vast number of items', 'scenes.py', '        if n > max(len(arr), MAX_CASE_ARRAY):\n', '        if False:\n'),
        ('what the near miss says about a situation that cannot be tried', 'scenes.py', 'return any(other.agrees(f) is None and self._refuted(f, twin)', 'return any(False and self._refuted(f, twin)'),
        ('a result that takes thousands of items', 'edges.py', '                values = find_alike(ex.reg, variables, [*claims, *[x != v for v in found]], 1000)\n                if values is None:\n', '                return sorted(found)\n                if values is None:\n'),
        ('every key of a reviewer', 'review.py', '"keys": sorted({s.key for s in now.sessions if s.key is not None})', '"keys": sorted({s.key for s in now.sessions if s.key is not None})[:1]'),
        ('a revoked key of a reviewer', 'chain.py', '    if revoked:\n', '    if False:\n'),
        ('a receipt that does not name every key', 'chain.py', '    if unknown and record is None:\n', '    if False:\n'),
        ('keys in a receipt are keys', 'chain.py', '            raise ReviewError("Invalid receipt reviewer keys")\n', '            pass\n'),
    ],
    "v04_remove": [
        ('removing a key, first frontend', 'verifier.py', '        return z3.Store(m, k, self.none)', '        return m'),
        ('removing a key, second frontend', 'wp.py', '            return (t.store(args[0][0], args[1][0], t.false), *args[0][1:])\n', '            return args[0]\n'),
        ('removing a key in a guard for Rust', 'boundary.py', '{{ _zeta_items.remove(&_zeta_mk); }}', '{{ let _ = _zeta_mk; }}'),
        ('removing a key in a guard for Python', 'boundary.py', 'in _zeta_mm.items() if _zeta_k != _zeta_mk}', 'in _zeta_mm.items()}'),
        ('an entry leaves only the map it is taken from', 'codegen.py', 'whole.name == target.name:', 'True:'),
        ("what remove() gives back is the caller's own", 'codegen.py', '        isinstance(expr, CallExpr) and expr.callee not in BUILTIN_CALLS\n', '        isinstance(expr, CallExpr)\n'),
        ('a counterexample with few keys is tried', 'verifier.py', '        if few:\n', '        if False:\n'),
        ('no counterexample with few keys proves nothing', 'verifier.py', '            if example == z3.sat:\n', '            if example == z3.unsat:\n                return None\n            if example == z3.sat:\n'),
    ],
    "v04_copies": [
        ('what the next round needs stays', 'codegen.py', 'later | (_mentions([s]).keys() - {d.name for d in _declared(s.body)})', 'later'),
        ('what comes later needs it', 'codegen.py', 'times[n] == 1 and n not in later}', 'times[n] == 1}'),
        ('twice in one statement', 'codegen.py', 'times[n] == 1 and n not in later}', 'n not in later}'),
        ('a value moves at its last use', 'codegen.py', '            if id(expr) in self._moved:\n                return place\n', ''),
        ('something referred to stays where it is', 'proved_rust.py', ' - self._current_ref_params - _Ownership.lent(fn, self._only_looked_at))', ' - self._current_ref_params)'),
        ('only what nobody writes is referred to', 'proved_rust.py', '        still = {p.name for p in fn.params if not p.mutable} & clear\n', '        still = {p.name for p in fn.params} & clear\n'),
        ('an array that gets another length is no slice', 'proved_rust.py', '                        lost.add((fn.name, node.target.name))\n', '                        pass\n'),
        ('neither is one that a callee gives another length', 'proved_rust.py', '                                lost.add((fn.name, arg.name))\n', '                                pass\n'),
        ('an array is borrowed as a slice for writing', 'proved_rust.py', '            if (fn.name, p.name) in self._slices and isinstance(p.type_ann, ArrayType):\n', '            if False:\n'),
        ('a variable that is only looked at is borrowed', 'proved_rust.py', '        self._only_looked_at = self._ownership.looked_at(fn)\n', '        self._only_looked_at = {}\n'),
        ('a function that gives a value away takes it', 'proved_rust.py', '            elif (fn.name, p.name) in self._consumed:\n                parts.append(f"{self._rs_var(p.name)}: {self._rs_type(p.type_ann)}")\n', ''),
        ('what a variable keeps is no reference', 'proved_rust.py', '            for name in kept:\n                del found[name]\n', '            break\n'),
        ('who calls it knows what it takes', 'proved_rust.py', '            elif (expr.callee, param.name) in self._consumed or not _is_non_copy_rust(param.type_ann, self.enums):\n', '            elif not _is_non_copy_rust(param.type_ann, self.enums):\n'),
        ('the guard knows what it takes', 'boundary.py', ' or (fn.name, p.name) in self.consumed else', ' else'),
    ],
    "v04_recursive_spec": [
        ('no definition contradicts itself', 'verifier.py', 'value = z3.If(smaller, value, reg.inside.other(*arg_vals))', 'pass'),
        ('an inner call gets nearer to the end', 'verifier.py', '                    checks.append(smaller)\n', ''),
        ('numbers fit their types where it is called', 'verifier.py', '                checks.extend(b for p, v in zip(sfn.params, arg_vals) if isinstance(p.type_ann, PrimitiveType) for b in reg.type_bounds(v, p.type_ann))\n', '                pass\n'),
        ('nothing is taken for granted about numbers in arrays', 'verifier.py', '            ranges = recursion is None or isinstance(p.type_ann, PrimitiveType)\n', '            ranges = True\n'),
        ('no definition contradicts itself, second frontend', 'wp.py', 't.ite(smaller, value, other)', 'value'),
        ('an inner call gets nearer to the end, second frontend', 'wp.py', 't.implies(defined, t.and_(ok, smaller))', 't.implies(defined, ok)'),
        ('numbers fit their types where it is called, second frontend', 'wp.py', 'self._acceptable(fn, scope, t.and_(*numbers))', 'self._acceptable(fn, scope, t.true)'),
        ('nothing is taken for granted about numbers in arrays, second frontend', 'wp.py', 'self.loose if recursive and not isinstance(p.type_ann, PrimitiveType) else self.layout', 'self.layout'),
        ('equal arrays have equal sums, second frontend', 'logic.py', '                yield self.terms.implies(reason, self.terms.eq(t, self._values[number]))\n', '                pass\n'),
        ("cvc5 is told what the definitions say", "smt2.py", "        return facts, [z3.ForAll(", "        return [], [] and [z3.ForAll("),
        ('recursion has a measure', 'typecheck.py', '        if sfn.decreases is None:\n            self.error(', '        if sfn.decreases is None:\n            (lambda *_: None)('),
        ('no ensures that nobody proves', 'typecheck.py', '        if sfn.ensures:\n', '        if False:\n'),
        ('only the body calls it again', 'typecheck.py', '        for e in expressions_in([sfn.requires, sfn.ensures, sfn.decreases]):\n', '        for e in ():\n'),
        ('recursion returns something plain', 'typecheck.py', '        if not (is_int_type(sfn.return_type) or is_bool_type(sfn.return_type)', '        if False and not (is_int_type(sfn.return_type) or is_bool_type(sfn.return_type)'),
        ('arrays are handed on as they are', 'typecheck.py', 'if self._holds_many(p.type_ann) and not (isinstance(arg, VarExpr) and arg.name == p.name):', 'if False:'),
        ('the measure is part of the lock', 'anticheat.py', '    if sfn.decreases is not None:\n        out[', '    if False:\n        out['),
        ('forbidden words in the measure', 'anticheat.py', '            if item.decreases is not None:\n                walk_expr(item.decreases)\n            walk_expr(item.body)\n', '            walk_expr(item.body)\n'),
        ('the interpreter checks the measure', 'interp.py', '        if measures and not 0 <= measure < measures[-1]:\n', '        if False:\n'),
        ('the interpreter stops somewhere', 'interp.py', '        if len(measures) >= MAX_SPEC_DEPTH:\n', '        if False:\n'),
        ('a call that failed is not open any more', 'interp.py', '        try:\n            return self._spec(fn.body, scope, scope)\n        finally:\n            measures.pop()\n', '        found = self._spec(fn.body, scope, scope)\n        measures.pop()\n        return found\n'),
        ('the Python guard is not too deep', 'boundary.py', ' or depth > @DEPTH@:', ':'),
        ('the Rust guard is not too deep', 'boundary.py', 'if _zeta_depth > {MAX_GUARD_DEPTH}i128', 'if _zeta_depth < 0i128'),
        ('induction compares the bodies', 'verifier.py', '    solver.add(reg.read_body(one, beside_one, shared) != reg.read_body(other, beside_other, shared))\n    return solver.check() == z3.unsat\n', '    return True\n'),
    ],
}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--only", default="", help="only entries whose text or test file contains this")
    parser.add_argument("--folder", type=Path, default=None, help="work in this folder, for systems that do not start programs in the temporary one")
    args = parser.parse_args()
    if args.folder:
        args.folder = args.folder.resolve()
        args.folder.mkdir(parents=True, exist_ok=True)
    work = [(test, *entry) for test, entries in DEFENCES.items() for entry in entries
            if args.only in f"{test} {entry[0]}" or args.only == Path(test_file(test)).name]
    controls = [(test, "", "__init__.py", "", "") for test in dict.fromkeys(w[0] for w in work)]
    for _, what, file, before, _ in work:
        if (count := (ROOT / "src/zeta" / file).read_text(encoding="utf-8").count(before)) != 1:
            sys.exit(f"'{what}': the text to remove occurs {count} times in {file}")
    with tempfile.TemporaryDirectory(prefix="defences-", dir=args.folder, ignore_cleanup_errors=True) as td:
        copies: Queue[Path] = Queue()
        for i in range(args.jobs):
            copy = Path(td).resolve() / str(i)
            for name in ("src", "tests", "examples", "prompts", "docs", "benchmarks"):
                shutil.copytree(ROOT / name, copy / name, ignore=shutil.ignore_patterns("__pycache__"))
            for name in ("pyproject.toml", "README.md", "AGENTS.md", "HANDOFF.md"):
                shutil.copy(ROOT / name, copy / name)
            copies.put(copy)

        def attempt(entry: tuple[str, str, str, str, str]) -> tuple[str, str, str]:
            test, what, file, before, after = entry
            copy = copies.get()
            path = copy / "src/zeta" / file
            original = path.read_bytes()
            try:
                path.write_text(original.decode("utf-8").replace("\r\n", "\n").replace(before, after), encoding="utf-8", newline="\n")
                done = subprocess.run([sys.executable, "-m", "pytest", "-x", "-q", "-p", "no:cacheprovider", "--basetemp", str(copy / "temp"),
                                       test_file(test)], cwd=copy, capture_output=True, encoding="utf-8", errors="replace")
                failed = [line for line in done.stdout.splitlines() if line.startswith(("FAILED", "ERROR"))]
                if done.returncode == 0:
                    return "SURVIVED", what, ""
                return ("noticed" if done.returncode == 1 and failed else "BROKEN"), what, failed[0].split("::")[-1].split(" - ")[0] if failed else done.stdout[-300:]
            finally:
                path.write_bytes(original)
                copies.put(copy)

        results = []
        with ThreadPoolExecutor(args.jobs) as pool:
            for (test, *_), (verdict, _, by) in zip(controls, pool.map(attempt, controls)):
                if verdict != "SURVIVED":
                    sys.exit(f"{test}: the tests fail although nothing was taken away: {by}")
            print(f"{len(controls)} test files pass with nothing taken away", flush=True)
            for (test, *_), (verdict, what, by) in zip(work, pool.map(attempt, work)):
                results.append(verdict)
                print(f"{verdict:8}  {test}: {what}  <- {by}", flush=True)
    print(f"\n{results.count('noticed')} of {len(results)} noticed")
    return 0 if set(results) <= {"noticed"} else 1


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
