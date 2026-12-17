#!/usr/bin/env python3
"""Check this one Rocq consolidation against the seven reviewed, pinned originals.

Run as check_rule_histories.py ORIGINAL_DIRECTORY CANDIDATE to generate a
receipt, or check_rule_histories.py --reconstruct ORIGINALS_JSON CANDIDATE to
replay it using just those files. Both modes only read files and emit the same
canonical JSON. The receipt contains the original prologues and query commands.
The command grammar is intentionally restricted to the reviewed headers. This
source check cannot certify successful compilation, name binding, or proof
terms. Verify the new file independently with Rocq.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

UNIT = "AguaLPendingRuleHistories"
PREFIX = "AguaLPendingRuleHistory"
PINS = {
    PREFIX + "Window": "5af0244ad8ee304ea0aba6794970aa372b3b4b1d0398566bf8396191652ba60a",
    PREFIX + "Allocation": "5a8b2d5c4ce6ab4edc03c04fdc6213a79182cd110d27b3451c25b1689a13543a",
    PREFIX + "Writers": "57482752bfdef5c795f052cb131d6b69041b241319be633cab1161920f7dc9c7",
    PREFIX + "Fire": "2bd6b481a3800461048c93e55d0acde7117ec5c651c52576e0e9e6ee96ec94e2",
    PREFIX + "Single": "3308aae2afebdd89a03844bad08c42f1204d1d748a129f03dae7805c4605685a",
    PREFIX + "Tables": "1f0ff632dd3008d8cc95180fc377db7ed6d29b9821e3bf80a8bdd74931e9b896",
    PREFIX + "Batch": "e7308338bfe788e59686f32e3f77b368ea74cff9973d604dc34675cf391fafd5",
}
MANIFEST = "fcec9b77ee18fc99455f15f69c5e11f733d04ed75dcf3ce0eb3476b389901018"
ROOT = "ConLeche." + UNIT + "."
IDENT = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*")
DECL = re.compile(rb"(?m)^(?:Lemma|Theorem) ([A-Za-z_][A-Za-z_0-9]*)\b")
HEADS = ("From Stdlib Require Import", "From ConLeche Require Import",
         "Import", "Open Scope", "Open Scope", "Unset Implicit Arguments")


def digest(b):
    return hashlib.sha256(b).hexdigest()


def ensure(condition, reason):
    if not condition:
        raise ValueError(reason)


def tokens(data, where):
    """Accept only plain words/qualified names, terminators, comments and ASCII whitespace."""
    text = data.decode("utf-8")
    i = 0
    while i < len(text):
        if text[i] in " \t\r\n":
            i += 1
        elif text.startswith("(*", i):
            depth, i = 1, i + 2
            while depth:
                ensure(i < len(text), f"{where}: open comment across a module boundary")
                if text.startswith("(*", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("*)", i):
                    depth, i = depth - 1, i + 2
                else:
                    # Rocq strings inside comments affect comment nesting.
                    ensure(text[i] != '"', f"{where}: review quoted comment manually")
                    i += 1
        elif text[i] == ".":
            yield "."
            i += 1
            ensure(i == len(text) or text[i] in " \t\r\n" or text.startswith("(*", i),
                   f"{where}: unexpected terminator")
        else:
            found = IDENT.match(text, i)
            ensure(found, f"{where}: unexpected syntax at {text[i:i+48]!r}")
            yield found.group()
            i = found.end()


def commands(blob, where):
    result, current = [], []
    for tok in tokens(blob, where):
        if tok == ".":
            ensure(current, f"{where}: empty command")
            result.append(current)
            current = []
        else:
            current.append(tok)
    ensure(not current, f"{where}: missing terminator")
    return result


def header(raw, name):
    cmds = commands(raw, name)
    ensure(len(cmds) == len(HEADS), f"{name}: wrong header command count")
    for line, prefix in zip(cmds, HEADS):
        lhs = prefix.split()
        ensure(line[:len(lhs)] == lhs, f"{name}: unexpected header {line!r}")
    return cmds


def query(raw, name):
    cmds = commands(raw, name)
    ensure(len(cmds) == 1 and cmds[0][:2] == ["Print", "Assumptions"],
           f"{name}: expected one Print Assumptions and nothing else")
    result = cmds[0][2:]
    ensure(result and len(result) == len(set(result)), f"{name}: duplicate or missing query")
    return result


def split_original(name, raw):
    ensure(digest(raw) == PINS[name], f"{name}: original SHA-256 mismatch")
    start, end = f"Module {name}.\n".encode(), f"End {name}.\n".encode()
    pre, a, rest = raw.partition(start)
    middle, b, tail = rest.partition(end)
    ensure(a and b, f"{name}: expected exact module delimiters")
    body = a + middle + b
    lemmas = [name + "." + x.decode() for x in DECL.findall(body)]
    ensure(len(lemmas) == body.count(b"Proof.") == body.count(b"Qed."),
           f"{name}: expected one terminated proof for each lemma or theorem")
    asked = query(tail, name)
    ensure(set(asked) <= set(lemmas), f"{name}: unknown original query")
    return pre, body, tail, lemmas, asked


def review(originals, merged):
    ensure(set(originals) == set(PINS), "wrong input manifest")
    manifest = "".join(f"{digest(originals[n])}  {n}.v\n" for n in sorted(PINS))
    ensure(digest(manifest.encode()) == MANIFEST, "original manifest mismatch")
    records, imports, asked, proven, seen = {}, {}, [], [], set()
    offset = 0
    for name, raw in originals.items():
        pre, body, tail, declared, queries = split_original(name, raw)
        start = merged.find(body, offset)
        ensure(start >= 0, f"{name}: module bytes changed or out of order")
        ensure(start == 0 or merged[start-1] in b"\n\r \t",
               f"{name}: invalid module boundary")
        before = header(pre, name)
        after = header(merged[offset:start], name)
        deps = before[1][4:]
        internal = [x for x in deps if x in PINS]
        ensure(set(internal) <= seen, f"{name}: missing earlier module")
        imports[name] = [x for x in before[2][1:] if x in PINS]
        ensure(set(imports[name]) <= set(internal), f"{name}: unknown internal import")
        external = [x for x in deps if x not in PINS]
        expected = [before[0], before[1][:4] + external, *before[2:]]
        ensure(after == expected, f"{name}: changed external dependency, import order, scope or option")
        offset = start + len(body)
        restored = pre + merged[start:offset] + tail
        ensure(restored == raw, f"{name}: failed exact reconstruction")
        records[name] = dict(
            sha256=digest(restored), byte_range=[start, offset], module_sha256=digest(body),
            require_conleche=external, require_stdlib=before[0][4:],
            internal_requires=internal, internal_imports=imports[name],
            original_header=pre.decode(), original_queries=tail.decode(),
            declarations=declared, queries=queries)
        asked += queries
        proven += declared
        seen.add(name)
    ensure(len(asked) == len(set(asked)) == 27, "wrong original query count")
    ensure(len(proven) == len(set(proven)) == 44, "wrong declaration count")
    group = query(merged[offset:], UNIT)
    ensure(set(group) == {ROOT + x for x in proven},
           "group must cover all 44 fully qualified names exactly once")
    ensure({ROOT + x for x in asked} <= set(group), "original queries missing")
    return dict(
        result="SOURCE_EQUIVALENCE_ONLY", input_manifest_sha256=MANIFEST,
        candidate_sha256=digest(merged), file=UNIT + ".v", modules=records,
        require_conleche=sorted({v for rec in records.values() for v in rec["require_conleche"]}),
        require_stdlib=sorted({v for rec in records.values() for v in rec["require_stdlib"]}),
        original_queries=len(asked), grouped_queries=group,
        warnings=[
            "The logical library path changed. Recompile downstream imports and recheck the actual candidate.",
            "Consecutive headers accumulate imports, hints and scopes. Byte identity does not establish name resolution or proof-term identity.",
            "A grouped query lists all constants. This checker cannot tell whether it ran or reported a closed context.",
        ])


def encode(report):
    return (json.dumps(report, sort_keys=True, indent=2) + "\n").encode("ascii")


def unique_object(items):
    obj = {}
    for key, value in items:
        ensure(key not in obj, "duplicate JSON field")
        obj[key] = value
    return obj


def reconstruct(receipt, merged):
    """Authenticate rebuilt originals via PINS and rerun the complete source audit."""
    records = json.loads(receipt.decode("utf-8"), object_pairs_hook=unique_object)
    ensure(type(records) is dict and records.get("candidate_sha256") == digest(merged),
           "candidate digest mismatch")
    modules = records.get("modules")
    ensure(type(modules) is dict and set(modules) == set(PINS), "unexpected module inventory")
    originals = {}
    offset = 0
    for name, pin in PINS.items():
        record = modules[name]
        ensure(type(record) is dict, f"{name}: missing module record")
        bounds = record.get("byte_range")
        ensure(type(bounds) is list and len(bounds) == 2 and
               all(type(x) is int for x in bounds), f"{name}: expected two integer offsets")
        start, end = bounds
        ensure(offset <= start < end <= len(merged), f"{name}: invalid byte range")
        offset = end
        pre, tail = record.get("original_header"), record.get("original_queries")
        ensure(type(pre) is str and type(tail) is str, f"{name}: missing original text")
        raw = pre.encode() + merged[start:end] + tail.encode()
        ensure(digest(raw) == pin, f"{name}: reconstructed original SHA-256 mismatch")
        originals[name] = raw
    report = review(originals, merged)
    # Canonical byte comparison covers every field and type, including the digest
    # inventory, all original texts, grouped names and ordered dependency lists.
    ensure(encode(report) == receipt, "regenerated canonical receipt differs from supplied bytes")
    return report


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--reconstruct", action="store_true",
                      help="replay the canonical receipt without the original source directory")
    args.add_argument("originals", type=Path, metavar="ORIGINAL_DIRECTORY_OR_JSON")
    args.add_argument("candidate", type=Path)
    ns = args.parse_args()
    ensure(ns.candidate.name == UNIT + ".v", "unexpected candidate filename")
    merged = ns.candidate.read_bytes()
    if ns.reconstruct:
        out = reconstruct(ns.originals.read_bytes(), merged)
    else:
        original = {n: (ns.originals / (n + ".v")).read_bytes() for n in PINS}
        out = review(original, merged)
    sys.stdout.buffer.write(encode(out))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RecursionError) as exc:
        print(f"source review failed: {exc}", file=sys.stderr)
        sys.exit(1)
