"""Review selector, escape and reference pairs, optionally rebuild one."""
import argparse
from pathlib import Path

import cell_pair
import extend
import horizon_pair
from convert_pair import common
from pair import EVIDENCE, compare, require, review


ROUTES = horizon_pair.MODULES["liftguard"] + """
    SignalRoute SignalRouteTest SignalRouteFaces SignalRouteFast
    OutputCount OutputMark OutputRepair OutputWorld OutputBudget
    OutputDetect OutputLower OutputCover OutputExact OutputOne
""".split()

MODULES = {
    "routes": ROUTES,
    "peaks": ROUTES + """
    SignalRouteBoard SignalRoutePay SignalRouteGame SignalRouteLower
    OutputPromise OutputPaid OutputOptimum
    PeakCount PeakCuts PeakSpectrum PeakBatch PeakEdit PeakRepair PeakPack
    PeakLower PeakMachine PeakStatic PeakStaticTwo PeakStaticCost
    """.split(),
    "optimal": horizon_pair.MODULES["liftguard"] + """
    SignalRoute SignalRouteTest SignalRouteFast
    PeakCount PeakCuts PeakSpectrum PeakBatch PeakEdit PeakRepair PeakPack PeakLower PeakMachine
    PeakDouble PeakSwitch PeakDecision PeakInterpolate PeakSpecial PeakStep PeakSplit PeakExact
    """.split(),
    "reference": horizon_pair.MODULES["bottom"] + """
    ReferenceType ReferenceInfer ReferenceHistory ReferencePublic
    ReferenceAdmit ReferenceWhnf ReferenceWhnfProgram ReferenceExtend
    ReferenceRun ReferenceWhnfChain ReferenceWhnfTyped ReferenceCap
    """.split(),
}
PINS = {
    "routes": (
        "e16a1df55119943853235a3c47ff977f57c77b70ec21a9218af6ddb308f4489c",
        "217a97b4fe55142a00e5a664ab7a5c8058e6b8130a0b93095863593228a51973",
    ),
    "peaks": (
        "67c0ef20491bfed38fee9e00808c6adddcc646f15f46282429215c2ae9f2ae57",
        "eae79ca527777f6d65601d7ecd1d8054e204695f6e61ccfe8a78b9fc7f2eabe5",
    ),
    "optimal": (
        "d8951957d848350b42bf8815723ed9dae6c72639e4e0ca7ed50b3f16018286a8",
        "c95d282bd8fbe419cec6489d79cc64a9c4e6031d7add97d133b10dfd49cc844e",
    ),
    "reference": (
        "b45f1ecfe3e4747fc8c904f427ed00cc4529f122a172764198a7ee9fd3df4b63",
        "2c09b0514549fb8c14ec5b4d95b26974a1dddff8fd7164e44208b9843cb05731",
    ),
}


def parent_name(series):
    return "cells" if series == "reference" else "marker"


def verify(lean_root):
    records = horizon_pair.verify(lean_root)
    overlaps = {"cells": ["price", "horizon", "bottom"], "marker": ["guard", "liftguard"]}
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

    counts = tuple(len(set().union(*(a[k] for a, _ in records.values())))
                   for k in ("objects", "modules", "closed"))
    require(counts == (955, 763, 6836), "union count")
    print(f"128 archives verified, {counts[0]} distinct project objects, "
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
    print(f"Rejected {rejected} independent in-memory changes without outer digest pins.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--controls", action="store_true", help="test rejection of edited records")
    parser.add_argument("--series", choices=MODULES, default="reference")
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
