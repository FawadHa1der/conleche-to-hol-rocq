"""Verify seven cumulative and five overlapping pairs over the arity parents."""
import argparse
from pathlib import Path
import subprocess
import sys

from pair import HERE, PINS as INDEXED, compare, require, review
from limit_pair import PINS as LIMIT, extends
from composition_pair import PINS as COMPOSITION
from independent_pair import PINS as INDEPENDENT
from rank_pair import PINS as RANK
from zero_pair import PINS as ZERO
from convert_pair import PINS as CONVERT, CAP, EXPOSE, checked_pair, common

PINS = {
    "observe": "95d0fb99149366d4f33549f096e5d4565db6eae177d24c53177743a97c5927d6",
    "observe-reproduction": "2b36a9ad4be74e51b53853ad6552134ec1c892c56c2363307bc6e9c9ae6e5922",
}
PROBE = {
    "probe": "8534c1dd04bbd5ee1a6e999560fc91632794986fa2eaf3f6d3098cb5790ef8d5",
    "probe-reproduction": "4fdc31c951c688d5242dc0de779d3cca32566956a4fda8d29bc3171e490e9d0b",
}
ORACLE = {
    "oracle": "0ef33c9b33d66f4c053a27a6d32ff63ccae549d92e73712fad544fb181b4803c",
    "oracle-reproduction": "976bac8dc2e32eefea55540b335eb5e12bffc31f8e049c570de709cdd5dac2b3",
}

PROBES = ["ProbeOne", "ProbeUnary"]
OPEN = ["OpenIota", "OpenIotaHistory", "OpenIotaChecks", "OpenIotaStream"]
DECISION = ["ProbeOracle", "ProbeDecide"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--series", choices=("observe", "probe", "oracle"), default="observe")
    parser.add_argument("--build", nargs=2, type=Path, metavar=("ARITY_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")

    previous = None
    for pins in (INDEXED, LIMIT, COMPOSITION, INDEPENDENT, RANK, CONVERT, PINS):
        pair = checked_pair(pins, args.lean_root)
        if previous:
            for old, new in zip(previous, pair, strict=True):
                extends(old, new)
        previous = pair

    records = {"observe": pair}
    for pins, extra in [(ZERO, []), (EXPOSE, []), (CAP, []),
                        (PROBE, PROBES + OPEN), (ORACLE, PROBES + DECISION)]:
        tag = next(iter(pins))
        side = checked_pair(pins, args.lean_root)
        for branch in records.values():
            for big, small in zip(branch, side, strict=True):
                common(big, small)
        require([m for m in side[0]["modules"] if m not in pair[0]["modules"]] == extra, tag)
        records[tag] = side

    firsts = [p[0] for p in records.values()]
    objects = set().union(*(record["objects"] for record in firsts))
    queries = set().union(*(record["closed"] for record in firsts))
    require((len(objects), len(queries)) == (398, 3117), "union count")
    print(f"24 archives verified, {len(objects)} distinct project objects, "
          f"{len(queries)} named queries. Review alone does not execute Rocq.")
    if args.build:
        arity, out = args.build
        original = records[args.series][0]
        subprocess.run([sys.executable, "-B", HERE / "check.py", "build", arity, out,
                        *original["modules"], "--lean-root", args.lean_root], check=True)
        compare(original, review(out, args.lean_root))
        print("Recompiled objects and compiler logs match the reference.")


if __name__ == "__main__":
    main()
