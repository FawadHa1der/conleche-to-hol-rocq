"""Review named equality, escape and total-collapse pairs, optionally rebuild one."""
import argparse
from pathlib import Path

import cell_pair
import extend
import horizon_pair
import peak_pair
from convert_pair import common
from pair import EVIDENCE, compare, require, review


PRUNE = peak_pair.MODULES["optimal"] + """
    FilterCount FilterBudget FilterHit FilterReuse FilterHeavy FilterLight FilterTotal
""".split()

MODULES = {
    "named": peak_pair.MODULES["reference"] + """
    CallChainRaw CallChainInfer CallChain CallChainSemantic CallChainPublic CallChainCap
    CallEqualRaw CallEqualCost CallEqualSemantic CallEqualPublic CallEqualEdge
    CallChainConstant CallChainNegative CallEqualPath CallEqualWork
    """.split(),
    "locked": horizon_pair.MODULES["liftguard"] + """
    SignalRoute SignalRouteTest SignalRouteFaces SignalRouteFast
    SignalRouteBoard SignalRoutePay SignalRouteGame SignalRouteLower
    EscapeLock EscapePrice EscapeRow EscapePack EscapeLoud EscapeQuiet
    EscapeFork EscapeZero EscapeExact
    """.split(),
    "prune": PRUNE,
    "last": PRUNE + ["LastPath", "LastPrice", "LastSignal", "LastReserve", "LastTotal"],
    "strict": PRUNE + ["PeakStatic", "PeakStaticTwo", "PeakStaticCost", "FilterStrict"],
}
PINS = {
    "named": (
        "603b7c579e1c5bb88a5bc885fdab5a3195fefc2f6d7724ecd3b1620c445c1e8c",
        "aa610d350f2d976ec568637df8067b298994d7f240890923e65dcf9976c15f9d",
    ),
    "locked": (
        "6b9d1369f65dbb1d983986efaa5682c98c2ca7e2047fe9323ed6467584c0f60a",
        "70b4534a10055451f8ae53eb90b96fbf36b682b66bf66cd9c2092ff3e208c059",
    ),
    "prune": (
        "05e6868db9518a75c1c3f1c940a9d88f8bf9162e14c720153db78b6ecaf8600b",
        "229c7bc5e38e638894cb11a2cf66851e6e82177c3900c63c4d8cee2721a53cfc",
    ),
    "last": (
        "85c1a0e9ca96f2e53d8a6b44c0b8942a58d363d87fe07b179572fac9770c1f42",
        "3ecfeb5e4a2a00efbf696fc69a916bb0871e8abeba170ad134bc2d08772934e4",
    ),
    "strict": (
        "f116262feef68cdea9a21de1cc0880a9e36cc2e45160848eff303ef11b9ec72c",
        "63723a4870b9b73e6341fe437daf1c402aeec5ca6d11f63bfc4f11b5aee2489e",
    ),
}


def parent_name(series):
    return "cells" if series == "named" else "marker"


def verify(lean_root):
    records = peak_pair.verify(lean_root)
    require(not records.keys() & MODULES.keys(), 'duplicate series')
    overlaps = {
        "cells": ["price", "horizon", "bottom", "reference"],
        "marker": ["guard", "liftguard", "routes", "peaks", "optimal"],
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

    counts = tuple(len(set().union(*(a[k] for a, _ in records.values())))
                   for k in ("objects", "modules", "closed"))
    require(counts == (992, 800, 7019), "union count")
    print(f"138 archives verified, {counts[0]} distinct project objects, "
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
    parser.add_argument("--series", choices=MODULES, default="strict")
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
