"""Check cumulative and overlapping pairs, including exact sampling bounds."""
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
from nested_pair import (PINS as NESTED, FAMILY, RIGIDITY, COMPARISON, CORE,
                         REFLECTION, FIRST, SECOND)

TWIN = {
    "twin": "4a57132eb01be2ada6129ac9eb33df7ce666c1287722a4e130e0ec0a1e466f92",
    "twin-reproduction": "496445a157cc314513929994c453bda820c5ede6e194dd57928642aee25c9d92"
}
HINTS = {
    "hints": "a35d61df8921a8ce38a73262e978ee6c7783f87e5c2f9afbc48236a624ebadad",
    "hints-reproduction": "f33cb9b7ef1d9b50f311da5aabe3bbf337077fda6269ceb0d9d615b7c1163952"
}
MIXED = {
    "mixed": "15a38436e1cf190a091a8d9d20464a3235a4fc39e01a54ce38f056cdb7ca01c2",
    "mixed-reproduction": "85bb16e4a578921172c6527a4900c70606f4fa823d615582c84cfed7ab4d8471"
}
AXIS = {
    "axis": "759c4366ea81a6e0c2bf106b1101fcba2ad9d6fadb1f1ea0103c264917ed283f",
    "axis-reproduction": "baaae41a84565fbc6a4aeeae494e8c3c4fbd38edc9a807caf3fcb04baa310877"
}
SHALLOW = {
    "shallow": "e449c3231c338ce4205f4b9b8baff6d30a20d036c5c9044bb933a0662496315e",
    "shallow-reproduction": "8703d3c2fedb639360352f3e32d03ee9b43a8308d8ec1e0ddd14b7fbf42e0e38"
}

EARLY = OPEN[:2] + RIGIDITY + COMPARISON + CORE + REFLECTION[:2]
BOTH = ["TwinHeadCore", "TwinHeadSchedule", "TwinHead", "TwinTyped", "MixedLoop"]
ARROWS = ["WrappedRunPattern", "WrappedRunImage", "WrappedRunSound",
          "WrappedRunStuck", "WrappedRunPlan", "WrappedRunChecks"]
LAZY = ["LazyCompare", "LazyThreshold", "LazyInfer", "LazyAdmit", "LazyBatch",
        "LazyFamily", "LazyHints", "LazyCost", "LazyLadder", "LazyChecks"]
TWIN_EXTRA = EARLY + BOTH + ARROWS[:3] + LAZY[:6]
HINTS_EXTRA = OPEN[:2] + SECOND + ARROWS + LAZY
MIXED_EXTRA = (EARLY + ["NestedPublic"] + BOTH +
               ["TwinStep", "TwinCore", "MixedLookup", "MixedActive", "MixedReflect",
                "MixedPublic", "LazyCompare", "LazyInfer", "LazyAdmit", "LazyBatch",
                "MixedStream", "MixedExample", "TwinSpectrumOpen", "TwinSpectrum",
                "TwinSpectrumGrid", "TwinDecision"])
AXIS_EXTRA = ["LevelPeak", "LevelAxis", "LevelRays", "LevelTable", "RaySpectrum",
              "RayLabels", "RaySeparate", "RayOptimal", "RayEquivalence"]
SHALLOW_EXTRA = AXIS_EXTRA + ["RaySmall", "RayHalf", "RayMinimum"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--series", choices=("twin", "hints", "mixed", "axis", "shallow"),
                        default="shallow")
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
                        (FAMILY, OPEN[:3] + FIRST), (NESTED, OPEN[:2] + SECOND),
                        (TWIN, TWIN_EXTRA), (HINTS, HINTS_EXTRA), (MIXED, MIXED_EXTRA),
                        (AXIS, AXIS_EXTRA), (SHALLOW, SHALLOW_EXTRA)]:
        tag = next(iter(pins))
        side = checked_pair(pins, args.lean_root)
        for branch in records.values():
            for big, small in zip(branch, side, strict=True):
                common(big, small)
        require([m for m in side[0]["modules"] if m not in pair[0]["modules"]] == extra, tag)
        extra_pattern = "Joint.WrappedRunPattern.pat" in side[0]["summary"]
        require(extra_pattern == (tag in ("twin", "hints")), f"pattern summary in {tag}")
        records[tag] = side

    firsts = [p[0] for p in records.values()]
    objects = set().union(*(record["objects"] for record in firsts))
    queries = set().union(*(record["closed"] for record in firsts))
    require((len(objects), len(queries)) == (468, 3599), "union count")
    modules = set().union(*(record["modules"] for record in firsts))
    require(len(modules) == 276, "indexed module union")
    print(f"38 archives verified, {len(objects)} distinct project objects, "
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
