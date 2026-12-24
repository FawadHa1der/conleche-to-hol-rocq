"""Review exact collapse costs, tree motives and adaptive admission queries."""
import argparse
from pathlib import Path
import subprocess
import sys

from pair import HERE, compare, require, review
from convert_pair import checked_pair, common
import level_pair


# Check each extension after its parent.
SERIES = {
    "split": (
        "window",
        ["WindowExact", "WindowExactCount", "WindowExactLower",
         "WindowExactSplit"],
        {
            "split": "8ca2bf7b0cab6ce394855c6c07f4f0256627c73b776adda288dd9d1bebc9c331",
            "split-reproduction": "42ae732d46ec8265bbe8c91e079da091676f051ddb300116af44123f4a5b6fe2",
        },
    ),
    "shape": (
        "motive",
        ["LevelNormalize", "ShapeBase", "ShapeLevel",
         "ShapeCompare", "ShapeSub", "ShapeDecl",
         "ShapeDeclExact", "ShapeDeclApart", "ShapeRun",
         "ShapeAlphaBase", "ShapeAlpha", "ShapeFrontSort",
         "ShapeFrontExpect", "ShapePre", "ShapeFrontStart",
         "ShapeFrontMinor", "ShapeFront", "ShapeInfer",
         "ShapeAlphaSharp", "ShapeAlphaRange", "ShapeAlphaTwins",
         "ShapeAlphaSpectrum", "ShapeHistory", "ShapeHistoryFuture",
         "ShapeHistoryApart", "ShapeHistoryWords", "ShapeSubmit",
         "ShapeCrossMiss", "ShapeCross", "ShapeTarget",
         "ShapeRaw", "ShapePublic", "ShapeBridge",
         "ShapeMixed", "ShapeMixAdmit"],
        {
            "shape": "21da55a394a2ae09c53a0fee425fda89ab01ab29645ed965adc9ff9db37ccc74",
            "shape-reproduction": "c2d57ed9050a55e58aee9d225dff05cfe449f0f76d9c86606a984bb4f631cbc4",
        },
    ),
    "word": (
        "shape",
        ["ShapeAuditPath", "ShapeAudit"],
        {
            "word": "1a614d41628f3551365927803a476002761e6939a3a9f65d761108df9f5cea4c",
            "word-reproduction": "f1989189be4b2c84a111b01a36d632616064d0ee508fbcf43765f429bfce5fca",
        },
    ),
    "padding": (
        "word",
        ["ShapePad", "ShapePadBound", "ShapeTwo",
         "ShapePadGame"],
        {
            "padding": "74b0691df59c0a48635e6b8fbd36dfa3629f12226c5d4a2085eb4d3887c8b251",
            "padding-reproduction": "749734643acef7334fd90191306cc1ba9b685c902a9299786d1497105b466924",
        },
    ),
}


def verify(lean_root):
    records = level_pair.verify(lean_root)
    pattern = "Joint.WrappedRunPattern.pat"
    for tag, (parent, suffix, pins) in SERIES.items():
        side = checked_pair(pins, lean_root)
        expected = records[parent][0]["modules"] + suffix
        require(side[0]["modules"] == expected, f"module order in {tag}")
        required = tag != "split"
        require((pattern in side[0]["summary"]) == required, f"pattern summary in {tag}")
        for older in records.values():
            for old, new in zip(older, side, strict=True):
                common(old, new)
        records[tag] = side

    firsts = [p[0] for p in records.values()]
    objects = set().union(*(record["objects"] for record in firsts))
    queries = set().union(*(record["closed"] for record in firsts))
    modules = set().union(*(record["modules"] for record in firsts))
    require((len(objects), len(modules), len(queries)) == (729, 537, 5478), "union count")
    print(f"98 archives verified, {len(objects)} distinct project objects, "
          f"{len(modules)} indexed modules, {len(queries)} named queries. "
          "Review alone does not execute Rocq.")
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--series", choices=SERIES, default="padding")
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
