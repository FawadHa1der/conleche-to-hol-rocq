"""Verify seven cumulative and seven overlapping pairs over the arity parents."""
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
from observe_pair import PINS as OBSERVE, PROBE, ORACLE, PROBES, OPEN, DECISION

FAMILY = {
    "family": "17e7ceaf8a337e9c42b9640aeeabdefa96576d7117e14a128d6d44ff22d70bb5",
    "family-reproduction": "b58b14025144067c9ad13b8ba481526c842374fd7e27f36638cf4d6be1003a71",
}
PINS = {
    "nested": "853767b5b07c45d48de9693fa10832c639e733f196db8ede869c5b136b746edb",
    "nested-reproduction": "3dda52140f00ebb489518a2346e8ba7299555da8451561526ccab709e0c104c5",
}

RIGIDITY = ["FamilyHead", "FamilySchedule", "FamilyBlocks", "FamilyStream"]
COMPARISON = ["PositiveCompare", "PositiveInfer", "PositiveAdmit", "PositiveBatch"]
PRODUCT = ["ProductCode", "ProductReflect", "ProductShape", "ProductLimits"]
CORE = ["NestedCore", "NestedPlan", "NestedStuck", "NestedLoop"]
REFLECTION = ["NestedActive", "NestedReflect", "NestedPublic", "NestedStream", "NestedExample"]
FIRST = (RIGIDITY + ["FamilyNested"] + COMPARISON +
         ["PositiveChecks", "PositiveSpine", "PositiveFamily"] + PRODUCT + CORE)
SECOND = RIGIDITY + COMPARISON + CORE + REFLECTION


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--series", choices=("family", "nested"), default="nested")
    parser.add_argument("--build", nargs=2, type=Path, metavar=("ARITY_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")

    previous = None
    for pins in (INDEXED, LIMIT, COMPOSITION, INDEPENDENT, RANK, CONVERT, OBSERVE):
        pair = checked_pair(pins, args.lean_root)
        if previous:
            for old, new in zip(previous, pair, strict=True):
                extends(old, new)
        previous = pair

    records = {"observe": pair}
    for pins, extra in [(ZERO, []), (EXPOSE, []), (CAP, []),
                        (PROBE, PROBES + OPEN), (ORACLE, PROBES + DECISION),
                        (FAMILY, OPEN[:3] + FIRST), (PINS, OPEN[:2] + SECOND)]:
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
    require((len(objects), len(queries)) == (423, 3285), "union count")
    modules = set().union(*(record["modules"] for record in firsts))
    require(len(modules) == 231, "indexed module union")
    print(f"28 archives verified, {len(objects)} distinct project objects, "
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
