"""Review paired history, bottom and universe crossing proofs, optionally replay one."""
import argparse
from pathlib import Path

import cell_pair
import extend
from convert_pair import common
from pair import EVIDENCE, compare, require, review


# Horizon and bottom recompile price and the common prerequisites over
# cells. Guard and liftguard both extend marker, with seven shared proofs.
SHARED = cell_pair.EXTENSIONS["price"][0] + """
    AfterBase AfterWorld AfterAlgebra AfterProgram AfterHistory AfterBatch
    HorizonBase HorizonLazy HorizonTag HorizonReverse HorizonCompare
    HorizonInfer AfterRunReserved HorizonAdmit AfterRun
""".split()
GUARD = """
    GuardLimit GuardSignal GuardMachine GuardDrop GuardBound GuardFocus GuardCover
""".split()
MODULES = {
    "horizon": SHARED + """
    AfterRunHistory AfterRunControl HorizonProof HorizonRaw HorizonPublic
    FlipCost FlipPublic FlipCap FlipRoute FlipChain FlipSharp FlipClosed
    FlipBoundary FlipBridge FlipTariff FlipClosure FlipDiagonal FlipBind
    FlipDepth FlipOptimal HorizonPath
    """.split(),
    "guard": GUARD,
    "liftguard": GUARD + """
    GuardBudget GuardRaise GuardRaised GuardOrigin GuardRank GuardRay GuardBlock
    """.split(),
    "bottom": SHARED + """
    BottomWorld BottomProgram BottomNormal BottomLevel BottomView BottomCross
    BottomCompare BottomCost BottomInfer BottomCheck BottomRawInfer BottomRaw
    BottomRawBound BottomRawChain BottomRawSharp BottomRawChecked
    BottomRawLimit BottomDecision BottomPublic BottomSelf BottomSelfBill
    BottomSelfPublic BottomSelfRaw BottomRepair BottomSelfSpectrum
    BottomSelfJoint BottomSelfObserve BottomAdmit BottomEntry BottomHistory
    BottomBatch BottomRun
    """.split(),
}
PINS = {
    "horizon": (
        "cd6a264f964d898e2310da409390c042284eae675556ae2fc119b3d22b3543ca",
        "27b6d48891d39979e62e432f11e9bb5d70798864a26d36978d049fd62da959fd",
    ),
    "liftguard": (
        "bc8648c9cf3a7b58c9b2bfe343258b8b6a7d1b70009fe789e89604377224e753",
        "b1d7d0286495e7d3381cb09f543a7e0a22138013099b6cbb1a8720e8ba1ecb87",
    ),
    "guard": (
        "7396510814696ccbfe4a60d290e660e75e03c4f1a4aceb935448dadd32aabd2f",
        "49f5e76d22ef03eccef5b70eb386ec0cbb1dc1533cb02d676dff04b6a6e4033a",
    ),
    "bottom": (
        "2d99718ef7444c4caefb5da434517c2809590ea4ed474d29dde5e635b6c5904c",
        "ac49fdaf7fb62632cc47f1c77d955e5626749122d3a63829783a40ab61d8fcd7",
    ),
}


def verify(lean_root):
    records = cell_pair.verify(lean_root)
    overlaps = {"cells": ["price"], "marker": []}
    for name, modules in MODULES.items():
        parent = "marker" if name in ("guard", "liftguard") else "cells"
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

    counts = tuple(len(set().union(*(a[k] for a, _ in records.values())))
                   for k in ("objects", "modules", "closed"))
    require(counts == (902, 710, 6511), "union count")
    print(f"120 archives verified, {counts[0]} distinct project objects, "
          f"{counts[1]} indexed modules, {counts[2]} named queries. "
          "Review alone does not execute Rocq.")
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--series", choices=MODULES, default="bottom")
    parser.add_argument("--build", nargs=2, type=Path, metavar=("PARENT_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    records = verify(args.lean_root)
    if args.build:
        tree, out = (p.resolve() for p in args.build)
        modules = MODULES[args.series]
        pin = extend.check.sha(extend.record(tree) / "result.json")
        base = review(tree, args.lean_root, pin)
        parent = "marker" if args.series in ("guard", "liftguard") else "cells"
        compare(records[parent][0], base)
        extend.build(tree, out, base, pin, modules)
        compare(records[args.series][0], extend.verify(out, base, pin, modules))
        print("Recompiled objects and compiler logs match the reference.")


if __name__ == "__main__":
    main()
