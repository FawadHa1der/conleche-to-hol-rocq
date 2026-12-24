"""Verify the indexed series through active reduction and the origin criterion."""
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
from nested_pair import PINS as NESTED, FAMILY, FIRST, SECOND
from axis_pair import (TWIN, HINTS, MIXED, AXIS, SHALLOW, TWIN_EXTRA,
                       HINTS_EXTRA, MIXED_EXTRA, AXIS_EXTRA, SHALLOW_EXTRA)

TARGET = {
    "target": "e4aa57c756734a2784553d33d3be1e8d6e0972bd1e581666b5e491560a3b87af",
    "target-reproduction": "67eb44bd0019662ba53730fde6c7b4c0226986358ffe86ed3ea911f7bb049be1",
}
RESUME = {
    "resume": "68a7ac2d6d898c9fcaf5abf21c37dce7c445a720fa4e191b7d90500c43730619",
    "resume-reproduction": "a98b59cc079e3ec39d8054739475e74b78db3d417e6232a9abef8b23fd7a041b",
}
JOINT = {
    "joint": "e1c65888511830a694d2e886458e3f4a4a06cffd138ccadc279b1194e6736143",
    "joint-reproduction": "89fa91a3034b0d8deef7194655d2c263544e8697543c98e650f3cd3e863f35c7",
}
CHOICE = {
    "choice": "3d1f9768f60cb0e4960931cb262e4c2bc6a163440261bd0b7a35f3091855ad61",
    "choice-reproduction": "8a716338c1b117d97d6253e092e037c4bc38bcb0760504e14eba3e8a6af65e5a",
}
ADAPTIVE = {
    "adaptive": "a02a1ffe7a91547c363ee3fe51acb9c1ef73090f9f88c4a916bfe6812b1a54cd",
    "adaptive-reproduction": "abe67c40089f6871b9e79dc895958060de07b120bca16b50428080664e4eb952",
}
ORIGIN = {
    "origin": "c64fd244b4452e94b6b6591c5b6d6916680f3a36bc84ae3f8dce4874211a95ff",
    "origin-reproduction": "2f4a99cde1e07f0e02d7c3492867b38953d366ed6471a9840fe359f78cbc9f1d",
}

# Each tuple lists the parent inventories to concatenate, then the new suffix.
# Keep the first occurrence of every shared prerequisite.
SERIES = {
    "target": (TARGET, ["mixed", "shallow"],
               ["WrappedRunPattern", "JointPatterns", "TwinRayZero", "TwinRay", "TwinRayOracle"]),
    "resume": (RESUME, ["hints"],
               ["ResumeCompare", "ResumeBatch", "ResumeDelay", "ResumeCost", "ResumeFamily",
                "ResumePrepare", "DebtBatch", "DebtStuck", "DebtSplit", "DebtDepth"]),
    "joint": (JOINT, ["mixed", "hints"],
              ["ResumeCompare", "JointPatterns", "JointNormal", "JointRest", "JointSafety",
               "JointRoute", "JointStop", "JointIdle", "JointLoop", "JointCore", "JointPublic",
               "JointStream", "SwitchKey", "SwitchTree", "SwitchImage"]),
    "choice": (CHOICE, ["joint", "resume", "target"],
               ["SwitchSteps", "SwitchBounds", "SwitchSpectrum", "SwitchTyping", "SwitchControl",
                "JointChecks", "TwinAdaptive", "TwinAdaptiveLower"]),
    "adaptive": (ADAPTIVE, ["shallow"],
                 ["MaskCount", "AdaptiveSupport", "AdaptiveTests", "AdaptiveOrder", "AdaptiveLower",
                  "AdaptiveThree", "AdaptiveThreeTree", "AdaptiveExact"]),
    "origin": (ORIGIN, ["shallow"], ["OriginAxis", "OriginCollapse"]),
}


def check_sibling(pins, lean_root, records):
    tag = next(iter(pins))
    side = checked_pair(pins, lean_root)
    for branch in records.values():
        for big, small in zip(branch, side, strict=True):
            common(big, small)
    pattern = "Joint.WrappedRunPattern.pat"
    required = tag in ("twin", "hints", "target", "resume", "joint", "choice")
    require((pattern in side[0]["summary"]) == required, f"pattern summary in {tag}")
    records[tag] = side
    return side[0]["modules"]


def verify(lean_root):
    previous = None
    for pins in (INDEXED, LIMIT, COMPOSITION, INDEPENDENT, RANK, CONVERT, OBSERVE):
        pair = checked_pair(pins, lean_root)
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
        mods = check_sibling(pins, lean_root, records)
        require([m for m in mods if m not in pair[0]["modules"]] == extra, next(iter(pins)))

    for tag, (pins, parents, suffix) in SERIES.items():
        names = (m for parent in parents for m in records[parent][0]["modules"])
        base = list(dict.fromkeys(names))
        if tag == "origin":
            base = base[:base.index("SharedSpectrum") + 1]
        expected = base + suffix
        require(check_sibling(pins, lean_root, records) == expected, f"module order in {tag}")

    firsts = [p[0] for p in records.values()]
    objects = set().union(*(record["objects"] for record in firsts))
    queries = set().union(*(record["closed"] for record in firsts))
    modules = set().union(*(record["modules"] for record in firsts))
    require((len(objects), len(modules), len(queries)) == (513, 321, 3911), "union count")
    print(f"50 archives verified, {len(objects)} distinct project objects, "
          f"{len(modules)} indexed modules, {len(queries)} named queries. "
          "Review alone does not execute Rocq.")
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--series", choices=SERIES, default="choice")
    parser.add_argument("--build", nargs=2, type=Path, metavar=("ARITY_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    records = verify(args.lean_root)
    if args.build:
        arity, out = args.build
        original = records[args.series][0]
        subprocess.run([sys.executable, "-B", HERE / "check.py", "build", arity, out,
                        *original["modules"], "--lean-root", args.lean_root], check=True)
        compare(original, review(out, args.lean_root))
        print("Recompiled objects and compiler logs match the reference.")


if __name__ == "__main__":
    main()
