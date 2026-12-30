"""Runs a generated Python module on given inputs. Started as `python -I`, without access to the rest of zeta.

stdin:  {"code": source, "calls": [{"name", "params": [{"type", "mut"}], "returns", "cases": [[value, ...], ...]}]}
stdout: one JSON line per call and case: {"result": value, "after": [value, ...]} or {"error": text}

Types are "int", "bool", "void", ["array", type] or ["struct", class name, [[attribute, type], ...]]. `style` is
"ref" (every mut argument goes in as the module's own reference object), "plain" (lists and objects go in as they
are) or "shared" (like "ref", and equal arguments of one type are the same object, as careless callers do).
"""

import contextlib
import json
import sys


class Wrong(Exception):
    pass


def build(module, t, value):
    if t in ("int", "bool"):
        return value
    if t[0] == "array":
        return [build(module, t[1], v) for v in value]
    return module[t[1]](**{name: build(module, ft, v) for (name, ft), v in zip(t[2], value)})


def plain(module, t, value):
    if t == "void":
        if value is not None:
            raise Wrong(f"expected None, got {type(value).__name__}")
        return None
    if t in ("int", "bool"):
        if type(value) is not {"int": int, "bool": bool}[t]:
            raise Wrong(f"expected {t}, got {type(value).__name__}")
        return value
    if t[0] == "array":
        if type(value) is not list:
            raise Wrong(f"expected list, got {type(value).__name__}")
        return [plain(module, t[1], v) for v in value]
    if type(value) is not module[t[1]] or set(vars(value)) != {name for name, _ in t[2]}:
        raise Wrong(f"expected {t[1]}, got {type(value).__name__}")
    return [plain(module, ft, getattr(value, name)) for name, ft in t[2]]


def run(module, call, style, values):
    params, args, boxes, shared = call["params"], [], [], {}
    for p, value in zip(params, values):
        built = build(module, p["type"], value)
        if style == "shared" and not isinstance(built, (int, bool)):
            built = shared.setdefault(json.dumps([p["type"], value]), built)
        box = module["_zeta_ref"](built) if p["mut"] and (style != "plain" or p["type"] in ("int", "bool")) else None
        boxes.append((box, built))
        args.append(built if box is None else box)
    result = module[call["name"]](*args)
    return {"result": plain(module, call["returns"], result),
            "after": [plain(module, p["type"], built if box is None else box.value) for p, (box, built) in zip(params, boxes)]}


def main():
    sys.setrecursionlimit(10_000)
    job = json.loads(sys.stdin.buffer.read())
    module, out = {"__name__": "generated"}, sys.stdout
    # Whatever the generated code prints must not be mistaken for an answer.
    with contextlib.redirect_stdout(sys.stderr):
        module["__builtins__"] = __builtins__
        sys.modules["generated"] = type(sys)("generated")
        exec(compile(job["code"], "<generated>", "exec"), module)
        for call in job["calls"]:
            for values in call["cases"]:
                try:
                    reply = run(module, call, call["style"], values)
                except Exception as exc:
                    reply = {"error": f"{type(exc).__name__}: {exc}"[:300]}
                print(json.dumps(reply), file=out)


if __name__ == "__main__":
    main()
