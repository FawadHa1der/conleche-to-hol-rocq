"""Review the named calls, Scott tests and depth-dependent collapse costs."""
import argparse
from pathlib import Path

import cell_pair
import extend
import lock_pair
import peak_pair
from convert_pair import common
from pair import EVIDENCE, compare, require, review


MODULES = {
    "spines": lock_pair.MODULES["named"] + """
    SpineInfer SpineType SpineAdmit SpineExtend SpineRun SpineEqual
    SpineTrap SpineTrapRaw SpineTrapPublic SpineCompact SpineSquare SpineObserve
    SpineTrapWords SpineTrapProbe SpineTrapLanguage SpineTrapProfile
    """.split(),
    "triples": lock_pair.MODULES["last"] + """
    PeakStatic PeakStaticTwo PeakStaticCost SideGame SideStatic
    TripleRow TripleShape TriplePack TripleRead TripleAsk TripleFill
    TripleAxis TripleHeavy TripleShort TripleLight TripleTotal TripleGap TripleRatio
    """.split(),
    "wordflow": peak_pair.MODULES["reference"] + """
    SpineInfer SpineTrap SpineTrapWords WordFlow WordImage WordTrace WordScott
    """.split(),
}
MODULES["ceiling"] = MODULES["triples"] + """
    DepthFloor DepthRows DepthRay DepthGather DepthTest DepthFinish DepthTotal DepthSmall
""".split()

PINS = {
    "spines": (
        "77b10abb95f444074c8093c671ff6df6bb32cfe39f34e17f6915d84731b15fe0",
        "86139066477de0ee72e28f8bb90acc00aac48b7b46c0407bc1b76d89a316d7af",
    ),
    "triples": (
        "1dbce4691a2cca0583dfe804030fd53c78fe6e2224a5c1ee814fd71909348447",
        "e63e7d49d890d2adefbf384fa3597878e55491d9935e25d5b5da1f8a9e7482a2",
    ),
    "wordflow": (
        "0167f12e69c59503cfc0f9ed3fc68cf9c7eec40d1acaf3ab152f5e3c1d44012b",
        "d40024f0636f675d073aabe29b8b1bc6f83a1f025c4aa139e7a6dbf6eee3ae00",
    ),
    "ceiling": (
        "07bc12a07c5cbf05af99238ed248f495655939565fc9e1fd867022619715c6a6",
        "accd21706edd3ecd96469f1d96a6e289c9bab63f7fbd74d08bac36c13bf8df75",
    ),
}


def parent_name(series):
    return "marker" if series in ("triples", "ceiling") else "cells"


def verify(lean_root):
    records = lock_pair.verify(lean_root)
    require(not records.keys() & MODULES.keys(), 'duplicate series')
    overlaps = {
        "cells": ["price", "horizon", "bottom", "reference", "named"],
        "marker": ["guard", "liftguard", "routes", "peaks", "optimal",
                   "locked", "prune", "last", "strict"],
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
    require(archives == 146, "number of archives")
    counts = tuple(len(set().union(*(a[k] for a, _ in records.values())))
                   for k in ("objects", "modules", "closed"))
    require(counts == (1035, 843, 7236), "union count")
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
    print(f"Rejected {rejected} independent in-memory changes without outer digest pins.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--controls", action="store_true", help="test rejection of edited records")
    parser.add_argument("--series", choices=MODULES, default="ceiling")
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
