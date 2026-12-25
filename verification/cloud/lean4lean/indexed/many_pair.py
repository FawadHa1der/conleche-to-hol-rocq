"""Review the exact round spectrum and neutral forwarding proofs."""
import argparse
from copy import deepcopy
import gzip
import io
import json
import lzma
from pathlib import Path
from unittest.mock import patch
import zipfile

import phase_pair
from head import audit as head_audit
import layers
import policy_pair
import seed_pair
from convert_pair import common
from pair import EVIDENCE, compare, require


EXTRA = {
    "many": """
        ManyWorld ManyTags ManyClass ManySpecial ManyAllowed ManyCost
        ManyRaw ManyTail ManySep ManyLoss ManySpectrum
    """.split(),
    "neutralbatch": """
        NeutralRead NeutralCost NeutralRun NeutralTyped NeutralAdmit NeutralBatch
        NeutralEnd NeutralRaw NeutralBridge NeutralCases
    """.split(),
    "neutralplus": """
        NeutralImage NeutralScott NeutralProbe NeutralBound NeutralBoundPeak
        NeutralBoundSharp NeutralBoundExact
    """.split(),
    "neutralcurve": "NeutralLength NeutralLengthExact NeutralFrontier".split(),
    "namedmixed": """
        MixedOld MixedNew MixedPrune MixedHint MixedShape MixedFast MixedPath MixedProbe MixedCases
    """.split(),
}
PARENT = {"many": "signal", "neutralbatch": "linked", "neutralplus": "linked",
          "neutralcurve": "linked", "namedmixed": "linked"}
PRIOR = {"many": "sides", "neutralbatch": "priorfast", "neutralplus": "neutralbatch",
         "neutralcurve": "neutralplus", "namedmixed": "neutralplus"}
# Both sides and phasecut were built over phaseedge. Use their union
# and independently check every shared object and compiler transcript.
REPEAT = {key: phase_pair.EXTRA["phasecut"] if key == "many" else [] for key in EXTRA}
MODULES = {}
for key, more in EXTRA.items():
    prev = PRIOR[key]
    prefix = MODULES[prev] if prev in MODULES else phase_pair.MODULES[prev]
    MODULES[key] = prefix + REPEAT[key] + more
PINS = {
    "namedmixed": (
        "f280cf1775d791bffc6d1971055c726ec4fadc5ee11009e93b4d62dab7946dd3",
        "be1fc24b348af48ef497c6c0ef7becc9afdbd07865537dbe24191a86eb7b93cd",
        "12905573b69569d6e580470e39f83d45a8933b6f79ba77e7d26d8d6f8da246d7",
    ),
    "neutralcurve": (
        "f202ae7a0232a9569ec4ca6d14c617c7b6c6931d72bf79b78f46b8e882b43dc8",
        "4317305dd9ef3362e0e3d857a9a83e4b077875e1641a71ea28e54e7438d818cf",
        "7c7f6dce53cf5ab52fa19a704f1101010e7977719703f17f4414eba1ffbb1ef0",
    ),
    "neutralplus": (
        "941c111cfeafe6c29902690ade0d69ae35317e57c23cfb1725b730fc26131c89",
        "042288577ba8963938ce385946edf775a1b6f3c31a6e26ec78d7988ad2922ab0",
        "3859c47ca0e91c6c28cd64c27f732ce3338456112acf325fb7f08638fede88fe",
    ),
    "many": (
        "da98ecbbb94cb5a6a68cc201673b9bdce0847970bff377e19a2e9c9fb7ef72f3",
        "d291e99fdc5b7c75f13e089ecfb0f7067e28d1b2c4a07fba417f5e709353349f",
        "c07ae1e560658dd3b559c25eb80045405ca9fc0b8b6dea918e34e68d998241f4",
    ),
    "neutralbatch": (
        "3aed3fb8670166302bc49577991c92ebb66491b8827196f28ad544bc86007710",
        "0982bada19980eda75f2b6d969e458fe90f084d52a874655e19a8db6a87754e0",
        "d9655111ae49c20aa2993c0cd28826f36bf0f90c4716a565f341fc736f04b269",
    ),
}


def review(key, texts, base, i):
    with zipfile.ZipFile(io.BytesIO(), "w") as z:
        for name, text in texts.items():
            raw = text.encode("utf-8")
            z.writestr(name, gzip.compress(raw, mtime=0) if name.endswith(".gz") else raw)
        pin = policy_pair.PINS[PARENT[key]][i]
        return layers.verify(zipfile.Path(z), base, pin, MODULES[key], PINS[key][i+1])


def reject_changes(key, texts, base, original):
    for field in ("full_port_complete", "proof_acceptance", "recursive_kernel_checked",
                  "closed", "driver", "base_record"):
        altered = deepcopy(original)
        if field == "closed":
            altered[field].pop()
        elif field in ("driver", "base_record"):
            altered[field] = "0" * 64
        else:
            altered[field] = not altered[field]
        with patch.object(layers.check, "load", return_value=altered):
            try:
                review(key, texts, base, 0)
            except ValueError as exc:
                require(str(exc) == "extension inventory", f"unexpected rejection for {field}")
            else:
                raise RuntimeError(f"undetected edit of {field}")
    for name in ("kernel", "compile-" + EXTRA[key][-1]):
        damaged = dict(texts)
        damaged[name + ".log.gz"] += "changed"
        try:
            review(key, damaged, base, 0)
        except ValueError as exc:
            require(str(exc) == name, "unexpected transcript rejection")
        else:
            raise RuntimeError(f"undetected transcript edit in {name}")


def direct_head(records, controls):
    # Kept outside the indexed union. Check the exact LeanPort dependencies
    # against the two already authenticated linked parent inventories.
    digest = "fc1a2318f59396696d252e6331dd375126134168563f5ca4ed273ae03a6408b4"
    require(layers.check.sha(head_audit.ARCHIVE) == digest, "head archive")
    pair = head_audit.review()
    for run, base in zip(pair, records["linked"], strict=True):
        require(run["evidence"]["version"].strip() == base["version"], "head version")
        for name, sha in run["ports"].items():
            require(base["objects"][name] == sha, "head dependency " + name)
    if controls:
        for tag, before, after, expected in (
            ("HeadDecision", "Closed under the global context", "Axioms", "HeadDecision"),
            ("kernel", "checking cst:Front.HeadDecision.exact\n",
             "checking cst:Front.HeadDecision.damaged\n", "Front.HeadDecision.exact"),
            ("kernel", "* Axioms: <none>", "* Axioms: omitted", "Axioms"),
        ):
            logs = dict(pair[0]["logs"])
            require(before in logs[tag], "missing control target")
            logs[tag] = logs[tag].replace(before, after, 1)
            try:
                head_audit.validate(logs)
            except ValueError as exc:
                require(str(exc) == expected, "unexpected rejection " + repr(exc))
            else:
                raise RuntimeError("undetected direct transcript change")
        print("Rejected 3 further edits in the separate head transcripts.")


def extend(records, direct, controls=False):
    require(not records.keys() & EXTRA.keys(), "duplicate series")
    direct_head(records, controls)
    for key in EXTRA:
        path = EVIDENCE / f"lean4lean-{key}-pair-v1.json.xz"
        require(layers.check.sha(path) == PINS[key][0], f"{key} archive")
        first, second = json.loads(lzma.decompress(path.read_bytes()))
        extra = seed_pair.inventory(EXTRA[key])
        sides = []
        for i, texts in enumerate((first, second)):
            old = records[PRIOR[key]][i]
            data = review(key, texts, records[PARENT[key]][i], i)
            common(old, data)
            if key == "many":
                common(records["phasecut"][i], data)
            expected = old["closed"] + seed_pair.inventory(REPEAT[key]) + extra
            require(data["closed"] == expected, f"{key} queries")
            require(data["summary"] == old["summary"], f"{key} kernel assumptions")
            sides.append(data)
        a, b = sides
        compare(a, b)
        for field in ("base_record", "kernel"):
            require(a[field] != b[field], f"identical {field}")
        records[key] = a, b
        print(f"{key} and reproduction each have {len(a['objects'])} project objects, "
              f"{len(a['libraries'])} libraries and {len(a['closed'])} named queries, "
              f"including {len(extra)} new ones")
        if controls:
            reject_changes(key, first, records[PARENT[key]][0], a)

    additions = (["Joint.Doubling"], ["Doubling"], direct[0]["closed"])
    counts = tuple(len(set(new).union(*(left[k] for left, _ in records.values())))
                   for k, new in zip(("objects", "modules", "closed"), additions, strict=True))
    require(counts == (1320, 1128, 8982), "union count")
    archives = 2 * (len(records) + 6 + 1)
    require(archives == 210, "archive count")
    print(f"{archives} archives verified, {counts[0]} distinct project objects, "
          f"{counts[1]} indexed modules, {counts[2]} named queries. "
          "Review alone does not execute Rocq.")
    if controls:
        print("Rejected 30 additional in-memory manifest edits and 10 transcript edits.")
    return records, direct


def verify(lean_root, controls=False):
    records, direct = phase_pair.verify(lean_root, controls)
    return extend(records, direct, controls)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--series", choices=EXTRA, default="many")
    parser.add_argument("--build", nargs=2, type=Path, metavar=("PARENT_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    records, direct = verify(args.lean_root, args.controls)
    if args.build:
        tree, out = (p.resolve() for p in args.build)
        parent = PARENT[args.series]
        base, pin = layers.pinned(tree, parent)
        compare(records[parent][0], base)
        modules = MODULES[args.series]
        layers.build(tree, out, base, pin, modules)
        compare(records[args.series][0], layers.verify(out, base, pin, modules))
        print("Recompiled objects and compiler logs match the reference.")
