"""Review the bounded-round selector proofs and automatic prior inference."""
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
import atlas_pair
import layers
import policy_pair
import seed_pair
from convert_pair import common
from pair import EVIDENCE, compare, require


EXTRA = {
    "phases": """
        Phases PhaseSerial PhaseDeepList PhaseDeepCore PhaseDeep PairOneSide
        PairOneLists PairOne PhaseExact
    """.split(),
    "phasewide": """
        PairTwoRows PairTwoPay PairTwoBudget PairTwoLists PairTwo PhaseBarrier PhaseWide
    """.split(),
    "priorfast": """
        AutoPriorOrder AutoPrior AutoPriorFuel AutoPriorEnd AutoPriorTests
        AutoPriorScore AutoPriorEval SliceNames SliceRaw SliceGrow SliceDemand
        SlicePrune SliceFast SlicePath SliceEnd SliceCases
    """.split(),
    "phaseedge": """
        PhaseInside PhaseShallow PhaseSpectrum PhaseBlock PhasePrice
        PhasePriceExact PairForce PairForceCount PairForceFirst
    """.split(),
    "phasecut": """
        PhaseCut PhaseBoundary PairForceDistinct PairForceInjective PairForceCover
        PhaseFrontier
    """.split(),
    "sides": """
        SideFamily SidePack SideWeight SideGrid SideTransfer SideShrink
        SideMove SideTall SideAllowed SideCost
    """.split(),
}
PARENT = {"phases": "signal", "phasewide": "signal", "priorfast": "linked", "phaseedge": "signal",
          "phasecut": "signal", "sides": "signal"}
PRIOR = {"phases": "one", "phasewide": "atlas", "priorfast": "appendpick", "phaseedge": "phasewide",
         "phasecut": "phaseedge", "sides": "phaseedge"}
# Recompile the narrower result against the atlas prefix and check
# all shared artifacts. Count each named query once in the union.
REPEAT = {key: EXTRA["phases"] if key == "phasewide" else [] for key in EXTRA}
MODULES = {}
for key, more in EXTRA.items():
    prior = PRIOR[key]
    if key == "phases":
        prefix = stream_pair.MODULES[prior]
    elif prior in MODULES:
        prefix = MODULES[prior]
    else:
        prefix = atlas_pair.MODULES[prior]
    MODULES[key] = prefix + REPEAT[key] + more

PINS = {
    "phases": (
        "006c471a83d2ed8b7c99c82ba018bad0a05ef4b722c84edc7e133cac4c639523",
        "31bb6b2962e9cddd757a8e2d4ffd670c6bcf48f69177ae9b5da2078a54064690",
        "3cc6cfad9bf261cc6a0af88eefa9d7e75301d3302df19bb3a9dfa723ae72a4d1",
    ),
    "phasewide": (
        "723e5c288307476822f6465f2fa3c7fdf2db31dc107a068adb072aa21f6c8290",
        "43eee0e929bcf4d6e1ef826e07882df88bb801b2af4d8fbaf0cf59a94afcb133",
        "8660aee90c7ac60c36a0f50604514677e2d1ceea8c52a48dbeec0c8f2f2d7bb7",
    ),
    "priorfast": (
        "f5bd8c1b36849bae1f42746ab0fc21b9cfecf2c728e584e949805375006b894f",
        "1618b7e736b6d911c46fcb89183801df8a4cfc837b2d1ea4518a69d41355f260",
        "0bd2b1ff879063879d62346baa2aa6aac4dc3209b09ddfe206cad66edb362e50",
    ),
    "sides": (
        "da4e4257672198874412236938d17419258aa2a340ed42a989f4416e9b7e594d",
        "5eaeaf5876a7f639b5478927bb7adaf9a9955c112a84ff1ba04d2fdf916593e9",
        "2d9b00eccb929fc36ec43b0fdea048c4d8c0121fc5d00b9321bbfb2a10bfc805",
    ),
    "phasecut": (
        "6b9f0ffa09cb2e13a441f7ccbf8fd73948de4541ec873a868fbbd7d0f3bd2bf4",
        "159cb6aa4d054a557a4ddc4088631f1e72b1b1949879ecf431d10f95567db2d2",
        "2c19c4b9875674e6cfde440d7f4df7d98176b4405e82fadc7b066b957a8ea3eb",
    ),
    "phaseedge": (
        "d810e027a1678193249e9e278a826e66e1449c9fb802c72bc3ab72701a700b0d",
        "3d3f2691bc213c23529e9efd5f3b154e7473539d21a56457fe6c7e8fc86e6873",
        "14f779c141a5d7cdeba681b28d34b80878f53f1f26ccab8a701cdf30a1d45552",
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
            if key == "phasewide":
                common(records["phases"][i], data)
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
    require(counts == (1280, 1088, 8702), "union count")
    archives = 2 * (len(records) + 6 + 1)
    require(archives == 200, "archive count")
    print(f"{archives} archives verified, {counts[0]} distinct project objects, "
          f"{counts[1]} indexed modules, {counts[2]} named queries. "
          "Review alone does not execute Rocq.")
    if controls:
        print("Rejected 36 additional in-memory manifest edits and 12 transcript edits.")
    return records, direct


def verify(lean_root, controls=False):
    records, direct = atlas_pair.verify(lean_root, controls)
    return extend(records, direct, controls)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--series", choices=EXTRA, default="phases")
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
