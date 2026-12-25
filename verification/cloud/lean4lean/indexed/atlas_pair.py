"""Verify the indexed archive including the complete marker spectrum and mixed-prefix admission."""
import argparse
from copy import deepcopy
import gzip
import io
import json
import lzma
from pathlib import Path
from unittest.mock import patch
import zipfile

import stream_pair
import pick_pair
import layers
import policy_pair
import seed_pair
from convert_pair import common
from pair import EVIDENCE, compare, require


# Reuse the checked source order for the one-outside boundary and
# the shift lemma. They are recompiled and checked against their original
# pairs, but do not contribute new modules or queries to the union.
REPEAT = {"atlas": ["TwinProbe"] + stream_pair.EXTRA["one"], "appendpick": [], "atlassummit": []}
EXTRA = {
    "atlas": """
        MenuMasks MenuCount CensusEscape FaceMarkerBox FaceMarkerTests FaceMarker
        MenuLive MenuLower AtlasRead AtlasRows AtlasPay AtlasUpper MenuGap
        AtlasBounds AtlasExact AtlasRatio
    """.split(),
    "appendpick": """
        AppendPickCore AppendPickInfer AppendPickAdmit AppendPickCert
        AppendPickBatch AppendPickEnd
    """.split(),
    "atlassummit": "MenuEnds MenuSlope MenuSummit MenuTies AtlasSummit".split(),
}
PARENT = {"atlas": "signal", "appendpick": "linked", "atlassummit": "signal"}
PRIOR = {"atlas": "outerpack", "appendpick": "pick", "atlassummit": "atlas"}
MODULES = {}
for key, more in EXTRA.items():
    prior = PRIOR[key]
    prefix = MODULES[prior] if prior in MODULES else pick_pair.MODULES[prior]
    MODULES[key] = prefix + REPEAT[key] + more

PINS = {
    "atlassummit": (
        "7bbd45363e6b790fcf0e7f1d0396dd75353b36d889fc9a8d5a5af793092700c4",
        "d9f1bdd9b22d70781709c02ca3c9afe4a8288a8dd0be7cec28d3f5edff4b8f6e",
        "8113f075672ff23ad0ae8027a944004e9fbcb9d60bec05d557b180f3a3860eca",
    ),
    "atlas": (
        "d094330faa221c25486e6a7b22620aef7953c6cf0a49109d49d948e9d1f13c16",
        "4eb1966f1728c152f3fc62b0609944fc2934297821bb1716b4520398cb6290f2",
        "19251b2ba70acdc0eda3d742ccd00fae4a22b035c43a973bc8df771ad4a4fe31",
    ),
    "appendpick": (
        "6e01ccf149c5c1450d5aac54d8db17499f912809ba3718d7fad1509a07f05398",
        "523e93c13dd67b52e15eba08b6f86233dfd685176113a51c6f28915009c356f5",
        "dbd44aa26cf5ed2e05a35766cd7fdc417e3333859c9a152722e48a8125979829",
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


def extend(records, direct, controls=False):
    require(not records.keys() & EXTRA.keys(), "duplicate series")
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
            if key == "atlas":
                common(records["one"][i], data)
                common(records["two"][i], data)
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
    require(counts == (1223, 1031, 8414), "union count")
    archives = 2 * (len(records) + 6 + 1)
    require(archives == 188, "archive count")
    print(f"{archives} archives verified, {counts[0]} distinct project objects, "
          f"{counts[1]} indexed modules, {counts[2]} named queries. "
          "Review alone does not execute Rocq.")
    if controls:
        print("Rejected 18 additional in-memory manifest edits and 6 transcript edits.")
    return records, direct


def verify(lean_root, controls=False):
    records, direct = pick_pair.verify(lean_root, controls)
    return extend(records, direct, controls)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--series", choices=EXTRA, default="atlas")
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
