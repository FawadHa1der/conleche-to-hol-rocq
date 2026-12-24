"""Review linked computation, typed preservation and the depth/rank spectrum."""
import argparse
from pathlib import Path

import cell_pair
import extend
import triple_pair
from convert_pair import common
from pair import EVIDENCE, compare, require, review


MODULES = {
    "policy": triple_pair.MODULES["spines"] + """
    PolicyCore PolicyHead PolicyLocal PolicyLink PolicyRounds PolicyImage PolicyTrace
    PolicyScott PolicyHistory PolicyPublic PolicyNative PolicyNativeType PolicyConversion
    PolicyGap
    """.split(),
    "ridge": triple_pair.MODULES["ceiling"] + """
    SignalRouteBoard SignalRoutePay SignalRouteGame EscapePack EscapeLock RidgeGate
    RidgeWorld RidgeWitness RidgeLower RidgeTotal RidgeRank RidgeHigh RidgeEasy RangeRank
    FlatLoud FlatQuiet FlatFork FlatUpper FlatCost FlatList FlatPrice FlatScan FlatFixed
    FlatZero RangeTotal RangeFlip
    """.split(),
    # The typed proof needs only a subset of the earlier computation modules.
    "linked": """
    AtomView AtomMiss AtomCompare AtomCost AtomInfer AtomCheck AtomAdmit AtomBridge
    AtomProof AtomCongruence AtomEquality AtomPrice AtomRaw AtomTight AtomDecision AfterBase
    AfterWorld AfterAlgebra AfterProgram AfterHistory AfterBatch HorizonBase HorizonLazy
    HorizonTag HorizonReverse HorizonCompare HorizonInfer AfterRunReserved HorizonAdmit
    AfterRun BottomWorld BottomProgram BottomNormal BottomLevel BottomView BottomCross
    BottomCompare BottomCost BottomInfer BottomCheck BottomRawInfer BottomRaw BottomDecision
    BottomPublic BottomSelf BottomSelfBill BottomSelfPublic BottomSelfRaw BottomAdmit
    BottomEntry BottomHistory BottomBatch BottomRun ReferenceType ReferenceInfer
    ReferenceHistory ReferencePublic ReferenceWhnf CallEqualRaw CallEqualCost
    CallEqualSemantic SpineInfer SpineType SpineAdmit SpineExtend SpineRun SpineEqual
    PolicyCore PolicyHead PolicyLocal PolicyLink PolicyRounds PolicyImage PolicyTrace
    PolicyHistory PolicyPublic LinkedDelta LinkedBeta LinkedFold LinkedTrace LinkedCheck
    LinkedRun
    """.split(),
}

MODULES["signal"] = MODULES["ridge"] + """
    WinnerHeight WinnerHeightBatch HeightPair HeightForce
    SignalTable SignalCap SignalEdge SignalExact SignalTwo
""".split()

PINS = {
    "signal": (
        "8c8d59820a775852f4fd8ce1b1cc7f0d840bd2c28bfcc1489ff7ed8bf6546627",
        "dc213f2658725939b6bd0b68defa4c685da8af823d07edafadf85348c85802d3",
    ),
    "policy": (
        "c6acf5d903d6a30a8caca483a40c1c587e436857d070c8c61d64034ba4dfdc90",
        "23954dc1d7b87e6ff77faad00d1f0d7924022b73f43847b941cf9c3b3cedae7a",
    ),
    "ridge": (
        "96972af857b20943ddd61e4e32f58a6079e34dc298330b1c95649af9e7ca545f",
        "2214578f7e3993c6954613d49b9298a1ff55cb9e9635e96289b37a454266b56e",
    ),
    "linked": (
        "c8d27c84c544d1090b00fb4c5da538bb69fcdc9a08c9980b30b93e4a3b901ec4",
        "6f37b46acd9fefcef8ef7e78f25fe4396909b91e9c60d970cc04f2d31a9b76df",
    ),
}


def parent_name(series):
    return "marker" if series in ("ridge", "signal") else "cells"


def verify(lean_root):
    records = triple_pair.verify(lean_root)
    require(not records.keys() & MODULES.keys(), 'duplicate series')
    overlaps = {
        "cells": ["price", "horizon", "bottom", "reference", "named", "spines", "wordflow"],
        "marker": ["guard", "liftguard", "routes", "peaks", "optimal",
                   "locked", "prune", "last", "strict", "triples", "ceiling"],
    }
    for name, modules in MODULES.items():
        parent = parent_name(name)
        pins = cell_pair.SERIES[parent][2].values()
        sides = []
        for suffix, base, pin, digest in zip(
            ("", "-reproduction"), records[parent], pins, PINS[name], strict=True
        ):
            path = EVIDENCE / f"lean4lean-{name}{suffix}-v1"
            record = extend.verify(path, base, pin, modules, digest)
            has_pattern = "Joint.WrappedRunPattern.pat" in record["summary"]
            require(has_pattern == (parent == "cells"), f"{name} pattern")
            sides.append(record)
        a, b = sides
        compare(a, b)
        for key in ("base_record", "kernel"):
            require(a[key] != b[key], f"identical {key} in {name}")
        for older in overlaps[parent]:
            for old, new in zip(records[older], sides, strict=True):
                common(old, new)
        overlaps[parent].append(name)
        records[name] = a, b
        print(f"{name} and reproduction each have {len(a['objects'])} project objects, "
              f"{len(a['libraries'])} libraries and {len(a['closed'])} named queries")

    # joint_pair.verify checks six earlier pairs en route to "observe".
    # Their modules and queries are already included in its record.
    archives = 2 * (len(records) + 6)
    require(archives == 154, "number of archives")
    counts = tuple(len(set().union(*(a[k] for a, _ in records.values())))
                   for k in ("objects", "modules", "closed"))
    require(counts == (1083, 891, 7483), "union count")
    print(f"{archives} archives verified, {counts[0]} distinct project objects, "
          f"{counts[1]} indexed modules, {counts[2]} named queries. "
          "Review alone does not execute Rocq.")
    return records


def controls(records):
    """Exercise the inner verifier on changed records without editing the archives."""
    from copy import deepcopy
    from unittest.mock import patch

    rejected = 0
    for name, modules in MODULES.items():
        path = EVIDENCE / f"lean4lean-{name}-v1"
        parent = parent_name(name)
        base = records[parent][0]
        pin = next(iter(cell_pair.SERIES[parent][2].values()))
        original = records[name][0]
        for field in ("proof_acceptance", "full_port_complete", "recursive_kernel_checked",
                      "base_record", "objects", "closed", "commands"):
            data = deepcopy(original)
            if field == "objects":
                del data[field][f"Joint.{modules[-1]}"]
            elif field == "closed":
                data[field].pop()
            elif field == "commands":
                data[field][-1]["sha256"] = "0" * 64
            elif field == "base_record":
                data[field] = "0" * 64
            else:
                data[field] = not data[field]
            with patch.object(extend.check, "load", return_value=data):
                try:
                    extend.verify(path, base, pin, modules)
                except ValueError as error:
                    expected = "kernel" if field == "commands" else "extension inventory"
                    require(str(error) == expected, f"unexpected rejection for {name} {field}")
                    rejected += 1
                else:
                    raise RuntimeError(f"undetected change to {name} {field}")
    require(rejected == 28, "control count")
    print(f"Rejected {rejected} independent in-memory changes without outer digest pins.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--controls", action="store_true", help="test rejection of edited records")
    parser.add_argument("--series", choices=MODULES, default="linked")
    parser.add_argument("--build", nargs=2, type=Path, metavar=("PARENT_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    records = verify(args.lean_root)
    if args.controls:
        controls(records)
    if args.build:
        tree, out = (p.resolve() for p in args.build)
        modules = MODULES[args.series]
        pin = extend.check.sha(extend.record(tree) / "result.json")
        base = review(tree, args.lean_root, pin)
        parent = parent_name(args.series)
        compare(records[parent][0], base)
        extend.build(tree, out, base, pin, modules)
        compare(records[args.series][0], extend.verify(out, base, pin, modules))
        print("Recompiled objects and compiler logs match the reference.")


if __name__ == "__main__":
    main()
