"""Verify computed decisions, admission and selector results over the joint series."""
import argparse
from pathlib import Path
import subprocess
import sys

from pair import HERE, compare, require, review
from convert_pair import checked_pair, common
import joint_pair


# Ordered parent inventory, module suffix and pinned manifests. The rigid
# builds also reuse SwitchTyping and SwitchControl from the choice series.
SERIES = {
    "height": (
        "adaptive",
        ["HeightLower", "HeightTree", "HeightExact"],
        {
            "height": "0991bc360c7e910e3ba25704e1d801071dbd5f39974552df9504190f9233a1d0",
            "height-reproduction": "dddd6d14df96dce17b8c99d5a5c021d5f8b8a21ebcb806471cb4ff7b1486c847",
        },
    ),
    "face": (
        "origin",
        ["ZeroFace", "ZeroFaceBlock", "ZeroFaceLive",
         "ZeroFaceTotal", "ZeroFaceExamples"],
        {
            "face": "9e4f3f866e837da1bd7072926341f1fea6eb9fbac1480000c990178318b97549",
            "face-reproduction": "2cbc51902ae6c2196a03a18d74874b3b5d8b400363e5941818a0f076e1571180",
        },
    ),
    "frontier": (
        "face",
        ["AxisPrefix", "AxisPrefixRow", "AxisPrefixOrigin",
         "AxisPrefixSpectrum", "AxisPrefixExamples", "AxisPrefixDetect",
         "AxisPrefixNormal"],
        {
            "frontier": "168a06c6be322558575aba018a3a298e9b39aea8d1678540b261a5e42528ccad",
            "frontier-reproduction": "e942e1d664f3a4814f4d6387624792e98be167596f8af8191759c2c5d79cfe24",
        },
    ),
    "domain": (
        "resume",
        ["DomainPair", "DomainAdmit", "DomainPrepare",
         "DomainControls", "DomainTree", "DomainTreeGrade",
         "DomainTreeAdmit", "DomainTreePrepare", "DomainTreePaths"],
        {
            "domain": "13da8cbc2294b59736b0064790b828b670c971fd153bc783a0881d496c372621",
            "domain-reproduction": "e0014040a46e65a04432482fb268f93fbe7c87df49e8a0d15ad9bbacbc08a10e",
        },
    ),
    "decision": (
        "joint",
        ["DecisionPaint", "DecisionCost", "DecisionTree",
         "DecisionActive", "DecisionTrace", "DecisionExamples"],
        {
            "decision": "23c22967b309450c08633f42e7d44a36b4792de2d2d6ee47b24504a7e0f94287",
            "decision-reproduction": "affdc0328e7673d474b6efbd898532e0e94e00a69e133e704eab475d4a565e64",
        },
    ),
    "rigid": (
        "decision",
        ["SwitchTyping", "SwitchControl", "DecisionChurch",
         "DecisionTyping", "DecisionIndex", "DecisionParity",
         "DecisionRigidBase", "DecisionRigidSteps", "DecisionRigid",
         "DecisionCanonical"],
        {
            "rigid": "71bbb3a6f1573f8aa124f31ffe7734764bb79eb15114ef52edf2ae4bda9d3e8f",
            "rigid-reproduction": "00aa661653a8a1958bafe6feef8e47f9bdba211c8764ddbf9f4ab14ee01a791f",
        },
    ),
    "sync": (
        "rigid",
        ["SyncTyping", "SyncRuntime", "SyncSample",
         "SyncChoice"],
        {
            "sync": "712d2ed32aa637e62aa418e61f2a79e76d3c00e057e6dcf9c8f60a97dc989218",
            "sync-reproduction": "1bd22301f02b0a7f017d5bdb09fac237c2e5d2aa94c3e0ec3eb53826303aecb4",
        },
    ),
    "hidden": (
        "frontier",
        ["HiddenModel", "HiddenUpper", "HiddenLower",
         "HiddenWitness", "HiddenHeight", "HiddenExact",
         "HiddenCount", "HiddenBoard", "HiddenCap",
         "HiddenShift", "HiddenExtra", "HiddenSolve"],
        {
            "hidden": "b65b02ae46ade2d386433c79a159887473b646e77a01494e01718538761ec9f9",
            "hidden-reproduction": "271524c45f61d10f9e5fc2c76385ca770a7a5b7b7fd5605da69d33db122c3441",
        },
    ),
}


def verify(lean_root):
    records = joint_pair.verify(lean_root)
    pattern = "Joint.WrappedRunPattern.pat"
    for tag, (parent, suffix, pins) in SERIES.items():
        side = checked_pair(pins, lean_root)
        expected = records[parent][0]["modules"] + suffix
        require(side[0]["modules"] == expected, f"module order in {tag}")
        required = tag in ("domain", "decision", "rigid", "sync")
        require((pattern in side[0]["summary"]) == required, f"pattern summary in {tag}")
        for older in records.values():
            for old, new in zip(older, side, strict=True):
                common(old, new)
        records[tag] = side

    firsts = [p[0] for p in records.values()]
    objects = set().union(*(record["objects"] for record in firsts))
    queries = set().union(*(record["closed"] for record in firsts))
    modules = set().union(*(record["modules"] for record in firsts))
    require((len(objects), len(modules), len(queries)) == (567, 375, 4354), "union count")
    print(f"66 archives verified, {len(objects)} distinct project objects, "
          f"{len(modules)} indexed modules, {len(queries)} named queries. "
          "Review alone does not execute Rocq.")
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--series", choices=SERIES, default="hidden")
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
