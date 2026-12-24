"""Review support samples, penalty spectra, dependent checking and level identification."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

from pair import HERE, compare, require, review
from convert_pair import checked_pair, common
import penalty_pair


# Insertion order matters. Two extensions start from the support pair.
SERIES = {
    "support": (
        "penalty",
        ["SupportCost", "SupportBoard", "SupportProfile",
         "SupportSample", "SupportSpectrum", "SupportMachine"],
        {
            "support": "8480c11ce9335fbc49a1740343337597ec3f37df3339b1c75a87e9643c1334e3",
            "support-reproduction": "4be10f0cf0270fe9437d226411013e244ff558dcc23c07299ada5c08f16bd626",
        },
    ),
    "ray": (
        "penalty",
        ["PenaltyRay", "PenaltyUpper", "PenaltyHeight",
         "PenaltyDelay", "PenaltyLower", "PenaltyOptimum",
         "PenaltyCut", "PenaltySpectrum", "PenaltyRank",
         "PenaltyMask", "PenaltyAdversary", "PenaltyNumerical"],
        {
            "ray": "83b4af5a93ce371c5acbe70f5ad877e30b2832a1a5b9b0f97069eef28d9d7dc9",
            "ray-reproduction": "6849aef3105be1e505f15c1a9e1de00bfeb2383e02b5c29c3837bdb7d73dbd39",
        },
    ),
    "motive": (
        "gates",
        ["Motive", "MotiveDecl", "MotiveDeclExact",
         "MotiveUnder", "MotiveInfer", "MotiveRun",
         "MotiveCompare", "MotiveRaw", "MotivePublic",
         "MotiveDeclHistory", "MotiveDeclOpaque", "MotiveDeclFuture",
         "MotiveAdmit", "MotiveBridge"],
        {
            "motive": "6b67997566f580cba0be6a0b4054bab7843b270407b83d77d64d579664d27d59",
            "motive-reproduction": "e1e4533a8dad8cb93c4bb2d8434dc39b67fc7e8f488c2e4421a49fb9817fdf56",
        },
    ),
    "winner": (
        "support",
        ["SupportWeight", "SupportLadder", "SupportHard",
         "SupportLift", "SupportSurvey", "SupportJoint",
         "SupportMixed", "UnaryTest", "UnaryLower",
         "UnarySpectrum", "UnaryBlind", "UnaryOrigin",
         "UnaryAll", "BlindRow", "BlindRowBlock",
         "BlindRowMachine", "BlindRowHard", "BlindRowExact",
         "BlindRowLedger", "BlindRowSelector", "BlindRowExamples",
         "BothTotal", "WinnerPeak", "WinnerErase",
         "WinnerFocus", "WinnerWorld", "WinnerCount",
         "WinnerLower", "WinnerFloor", "WinnerExact",
         "WinnerGame"],
        {
            "winner": "d4025d8e6db41a7c34baedad1725fe75201db2baba19fbab334e56f8e6e5f06f",
            "winner-reproduction": "7c629d0622956cc5ec2cad902d581c471d464196c370e6be074b74b2252cb0c0",
        },
    ),
    "compare": (
        "support",
        ["SupportWeight", "SupportLadder", "SupportLift",
         "SupportSurvey", "SupportJoint", "WinnerPeak",
         "WinnerErase", "WinnerFocus", "WinnerWorld",
         "WinnerCount", "WinnerLower", "WinnerFloor",
         "WinnerExact", "UniverseCompleteness", "LevelNormalize",
         "LevelReflect", "LevelThreshold", "LevelSort",
         "LevelProbe", "WinnerHeight", "WinnerHeightReference",
         "WinnerHeightBatch", "WinnerHeightFirst"],
        {
            "compare": "f54ced1c9c142bcb429e9cde4961be75004acfde6ac35ced98a13ca589ab77f3",
            "compare-reproduction": "0120a9b454481cb9bdb77b460aef9b149c2fedb2aa95a48f3105210f5bdb3352",
        },
    ),
    "window": (
        "winner",
        ["WindowCount", "WindowGuard", "WindowWorld",
         "WindowLower"],
        {
            "window": "7b5c34c06e2ff985f664d22590d4c1719ade53a5da6aca5475ab350b65559200",
            "window-reproduction": "98c17b350a65669213cd4ab1d03ad3db21629134106efa01253d3f863f6e72f4",
        },
    ),
}


def upstream(lean_root):
    """Allow exactly the documented provenance note and one import spelling."""
    notice = (
        b"(* Imported from LeanPort 5aaf5789ca978a823f2bca76d8882281b61cdf79,\n"
        b"   rocq/UniverseCompleteness.v. Changed the Coq import to Stdlib for\n"
        b"   Rocq 9.3.1. See ../LeanPort-LICENSE and ../LeanPort-NOTICE. *)\n"
    )
    source = (HERE / "UniverseCompleteness.v").read_bytes()
    require(source.startswith(notice), "missing upstream provenance")
    body = source[len(notice):]
    require(body.count(b"From Stdlib Require Import") == 1, "completeness import")
    raw = body.replace(b"From Stdlib Require Import", b"From Coq Require Import")
    require(sha256(raw).hexdigest() ==
            "84fdaed33f78bec66b494c10fc20c69051f23b16f89f84409928e203cd4b2448",
            "completeness source digest")
    if lean_root:
        path = lean_root / "rocq" / "UniverseCompleteness.v"
        require(path.read_bytes() == raw, "completeness source differs from LeanPort")


def verify(lean_root):
    upstream(lean_root)
    records = penalty_pair.verify(lean_root)
    pattern = "Joint.WrappedRunPattern.pat"
    for tag, (parent, suffix, pins) in SERIES.items():
        side = checked_pair(pins, lean_root)
        expected = records[parent][0]["modules"] + suffix
        require(side[0]["modules"] == expected, f"module order in {tag}")
        required = tag == "motive"
        require((pattern in side[0]["summary"]) == required, f"pattern summary in {tag}")
        for older in records.values():
            for old, new in zip(older, side, strict=True):
                common(old, new)
        records[tag] = side

    firsts = [p[0] for p in records.values()]
    objects = set().union(*(record["objects"] for record in firsts))
    queries = set().union(*(record["closed"] for record in firsts))
    modules = set().union(*(record["modules"] for record in firsts))
    require((len(objects), len(modules), len(queries)) == (685, 493, 5179), "union count")
    print(f"90 archives verified, {len(objects)} distinct project objects, "
          f"{len(modules)} indexed modules, {len(queries)} named queries. "
          "Review alone does not execute Rocq.")
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--series", choices=SERIES, default="window")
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
