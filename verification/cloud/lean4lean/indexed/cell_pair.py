"""Review and reproduce the admission, collapse and program results."""
import argparse
from pathlib import Path
import subprocess
import sys

from pair import EVIDENCE, HERE, compare, require, review
from convert_pair import checked_pair, common
import extend
import shape_pair


# Each full pair recompiles the listed parent's indexed modules first.
SERIES = {
    "marker": (
        "split",
        ["MarkerCount", "MarkerWorld", "MarkerModel",
         "MarkerRepair", "MarkerSplit", "MarkerLower"],
        {
            "marker": "c9b6f9a437849b63fd65312e07b41948e3a43221cc89d35701a4680b6d6ee951",
            "marker-reproduction": "a449750f301ae82bc40bd97f780acd13a16a14113a699879aa428fe31b12c144",
        },
    ),
    "groups": (
        "padding",
        ["PairTrace", "PairMask", "PairUpper",
         "GroupProbe", "GroupUpper", "GroupTrace",
         "GroupLower", "GroupBinary", "GroupOptimum",
         "GroupUniform", "GroupPartition", "GroupBatch"],
        {
            "groups": "8bc21bcb0c397c34fe3a180003f433c76990fa638c337a57cd94185c3e3c35ed",
            "groups-reproduction": "362df9cb8c6f46e961343fe658525f7433f7aee7022d83711c9a9ff11778609a",
        },
    ),
    "cells": (
        "padding",
        ["DLeafBase", "DLeafSub", "DLeafDecl",
         "DLeafExact", "DLeafApart", "DLeafHistory",
         "DLeafHistoryApart", "DLeafAlgebra", "DLeafPattern",
         "DLeafFamily", "DLeafTyping", "DLeafTrace",
         "DLeafWords", "DLeafBalanced", "DLeafSimple",
         "DLeafRealize", "DLeafMachine", "DLeafDecide",
         "DLeafEscape", "DExecLevel", "DExecRun",
         "DExecAlphaBase", "DExecAlpha", "DExecFrontSort",
         "DExecFrontExpect", "DExecFrontStart", "DExecPre",
         "DExecFrontMinor", "DExecFront", "DExecInfer",
         "DExecAlphaSharp", "DExecAlphaRange", "DExecCrossMiss",
         "DExecCell", "DExecCross", "DExecTarget",
         "DExecRaw", "DExecSubmit", "DExecPublic",
         "DExecBridge", "DExecMixed", "DExecMixAdmit",
         "DExecSpectrum", "DExecLeft", "DExecProbe",
         "DExecRight", "DExecSearch", "DExecFixed"],
        {
            "cells": "39c34d9939b2622572b7b3a3951daab275950ad224f7a2c49f80e0700e24d34e",
            "cells-reproduction": "b962a3519b6ec4d8b29b61d342067f9efedf81e492ec6ad86c5dbd5e82c36cbc",
        },
    ),
    "six": (
        "groups",
        ["GroupSkew", "GroupSixUpper", "GroupSixLower"],
        {
            "six": "a46bc6b6a70e1ea85a1459ef2e36bcfd30f32f5e094c40440e08dbdde23480a0",
            "six-reproduction": "2c9d4ae93c57b2934da8e78c265f7436596d5c3bd5636d1a8c095e3784c9a473",
        },
    ),
    "spill": (
        "six",
        ["SpillProbe", "SpillRound", "SpillStage",
         "SpillStrategy", "SpillGuard", "SpillBound"],
        {
            "spill": "344a2f130f729a1399bc55571b3b6ce0dabc099373d079ff47ac19ce53b455c6",
            "spill-reproduction": "65662b47de4a6c569d1db9915f014835385013e8815d8f41096923bc7e1c0713",
        },
    ),
}

# Both incremental pairs inherit the two cells trees exactly. Only the
# added modules have new compiler logs. Every target is checked again.
ATOM = ["AtomView", "AtomMiss", "AtomCompare", "AtomCost", "AtomInfer",
        "AtomCheck", "AtomAdmit", "AtomBridge", "AtomProof",
        "AtomCongruence", "AtomEquality"]
EXTENSIONS = {
    "atom": (ATOM, {
        "atom": "e2d645d33f94fa7412a98aed9646c8e7a6f40f9bed06fceb875f3fcf23136149",
        "atom-reproduction": "0edd00b99aaf3387cb7a82571bc11dd0e9d2c97f216eefdd96c5dffba51f6ea7",
    }),
    "price": (ATOM + ["AtomPrice", "AtomRaw", "AtomTight", "AtomDecision", "AtomSharp"], {
        "price": "f2221159c84b1261ac8dbdf80f0708e5d4ac62b01321aab7248456cd0f59761f",
        "price-reproduction": "c0b2d641a973e904e7d0b3af0fbc598be993c755a95ae6d5bd71ad3860774f4a",
    }),
}


def extension_pair(name, parents):
    pins = SERIES["cells"][2].values()
    modules, digests = EXTENSIONS[name]
    sides = []
    for (tag, expected), base, pin in zip(digests.items(), parents, pins, strict=True):
        path = EVIDENCE / f"lean4lean-{tag}-v1"
        record = extend.verify(path, base, pin, modules, expected)
        require("Joint.WrappedRunPattern.pat" in record["summary"], f"{name} pattern")
        sides.append(record)
    a, b = sides
    compare(a, b)
    for key in ("base_record", "kernel"):
        require(a[key] != b[key], f"identical {key} in {name}")
    print(f"{name} and reproduction each have {len(a['objects'])} project objects, "
          f"{len(a['libraries'])} libraries and {len(a['closed'])} named queries")
    return a, b


def verify(lean_root):
    records = shape_pair.verify(lean_root)
    pattern = "Joint.WrappedRunPattern.pat"
    for tag, (parent, suffix, pins) in SERIES.items():
        side = checked_pair(pins, lean_root)
        expected = records[parent][0]["modules"] + suffix
        require(side[0]["modules"] == expected, f"module order in {tag}")
        required = tag != "marker"
        require((pattern in side[0]["summary"]) == required, f"pattern summary in {tag}")
        for older in records.values():
            for old, new in zip(older, side, strict=True):
                common(old, new)
        records[tag] = side

    for name in EXTENSIONS:
        records[name] = extension_pair(name, records["cells"])
    for first, second in zip(records["atom"], records["price"], strict=True):
        common(first, second)
    firsts = [p[0] for p in records.values()]
    objects = set().union(*(record["objects"] for record in firsts))
    queries = set().union(*(record["closed"] for record in firsts))
    modules = set().union(*(record["modules"] for record in firsts))
    require((len(objects), len(modules), len(queries)) == (820, 628, 6061), "union count")
    print(f"112 archives verified, {len(objects)} distinct project objects, "
          f"{len(modules)} indexed modules, {len(queries)} named queries. "
          "Review alone does not execute Rocq.")
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--series", choices=[*SERIES, *EXTENSIONS], default="cells")
    parser.add_argument("--build", nargs=2, type=Path, metavar=("PARENT_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    records = verify(args.lean_root)
    if args.build:
        tree, out = args.build
        original = records[args.series][0]
        if args.series in EXTENSIONS:
            modules = EXTENSIONS[args.series][0]
            base = review(tree, args.lean_root)
            compare(records["cells"][0], base)
            pin = extend.check.sha(extend.record(tree) / "result.json")
            extend.build(tree.resolve(), out.resolve(), base, pin, modules)
            compare(original, extend.verify(out, base, pin, modules))
        else:
            subprocess.run([sys.executable, "-B", HERE / "check.py", "build", tree, out,
                            *original["modules"], "--lean-root", args.lean_root], check=True)
            compare(original, review(out, args.lean_root))
        print("Recompiled objects and compiler logs match the reference.")


if __name__ == "__main__":
    main()
