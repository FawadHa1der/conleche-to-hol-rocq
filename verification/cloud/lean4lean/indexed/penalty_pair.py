"""Review the hidden-level games, computed gate checks and neutral admissions."""
import argparse
from pathlib import Path
import subprocess
import sys

from pair import HERE, compare, require, review
from convert_pair import checked_pair, common
import sync_pair


# Each suffix extends the exact ordered parent on both toolchains.
# Some siblings reuse earlier modules, including SharedCNF.
SERIES = {
    "unary": (
        "hidden",
        ["UnaryTest", "UnaryLower", "UnarySpectrum",
         "UnaryBlind", "UnaryOrigin", "UnaryAll"],
        {
            "unary": "75a692b5f6f6c580a2119f834c5e2806fd444e9abd95886fedf8354b27969aba",
            "unary-reproduction": "017496583bfb82e2c24648d6d920874e30b35c5adb80188c99211748deff9655",
        },
    ),
    "neutral": (
        "domain",
        ["NeutralDomain", "NeutralDomainCompare", "NeutralDomainAdmit",
         "NeutralDomainPrepare", "NeutralDomainControls"],
        {
            "neutral": "09a303584aae1abb779f43ca8d6c8ff875a995a9d05d3e865eec625a11afcadf",
            "neutral-reproduction": "87f428ee2ea46f011f9d83ae7105a3270892cd450daf294cba176dc947ddaec7",
        },
    ),
    "blind": (
        "unary",
        ["BlindRow", "BlindRowBlock", "BlindRowMachine",
         "BlindRowHard", "BlindRowExact", "BlindRowLedger",
         "BlindRowSelector", "BlindRowExamples", "BothTotal",
         "BothTotalLower", "BothTotalExact", "BothTotalCap",
         "BothTotalTrade", "BothTotalControls", "SharedCNF",
         "SparseGate", "SparseQueries"],
        {
            "blind": "4f45e1778d1b03ce28506df6183c06a106f2666d0b026d7e28d32b95c46cb78d",
            "blind-reproduction": "44b55fdeac5a2741a3ecaab3151faadb52084712d3b765cb9538f144bcbfcf54",
        },
    ),
    "gates": (
        "sync",
        ["Gates", "GatesTrace", "GatesActive",
         "GatesTyping", "GatesExact", "GatesMask",
         "GatesMaskTyping", "GatesCount", "SyncFilter",
         "SyncDetect", "GateMinors", "GateBill",
         "GateEquality", "GateAdmit", "GateWitness"],
        {
            "gates": "e04a5fe676ff56d1e9b510628924a149c1b7a717a0663426d38b854ce1e80b60",
            "gates-reproduction": "2b1cdd7449e344bb91c5d0de40d3e1d459a1c7f615cab526178d4e6c0a26ba87",
        },
    ),
    "coupled": (
        "unary",
        ["BlindRow", "BlindRowBlock", "BlindRowMachine",
         "BlindRowHard", "BlindRowExact", "BlindRowLedger",
         "BlindRowSelector", "BlindRowExamples", "BothTotal",
         "BothTotalLower", "BothTotalExact", "BothTotalCap",
         "BothTotalTrade", "BothTotalControls", "JointTotal",
         "JointTotalUpper", "JointTotalLower", "JointTotalUnary",
         "JointTotalExact"],
        {
            "coupled": "32b4f5bcff1684400089140489ad4bbe756ac9b737c80d376344cc144eaaea1c",
            "coupled-reproduction": "774ea43d89583615cde50ee256bc37f10f07f91797a63505c92263c70029087c",
        },
    ),
    "penalty": (
        "hidden",
        ["SharedCNF", "SparseGate", "SparseQueries",
         "SparseLast", "SparseLastCost", "SparseConflict",
         "SparseConflictFamily", "SparseConflictCost", "SparseCap",
         "SparseUpper", "SparseRank", "SparseOptimum"],
        {
            "penalty": "cc08420984169d755fef3eca770cbe33772b66a5c5f2d695f1e52914bab417c8",
            "penalty-reproduction": "9aaa8ebf99d507cdf9c1ad2d7df047dc19a3bc676c7d6ed670141c8877e98822",
        },
    ),
}


def verify(lean_root):
    records = sync_pair.verify(lean_root)
    pattern = "Joint.WrappedRunPattern.pat"
    for tag, (parent, suffix, pins) in SERIES.items():
        side = checked_pair(pins, lean_root)
        expected = records[parent][0]["modules"] + suffix
        require(side[0]["modules"] == expected, f"module order in {tag}")
        required = tag in ("neutral", "gates")
        require((pattern in side[0]["summary"]) == required, f"pattern summary in {tag}")
        for older in records.values():
            for old, new in zip(older, side, strict=True):
                common(old, new)
        records[tag] = side

    firsts = [p[0] for p in records.values()]
    objects = set().union(*(record["objects"] for record in firsts))
    queries = set().union(*(record["closed"] for record in firsts))
    modules = set().union(*(record["modules"] for record in firsts))
    require((len(objects), len(modules), len(queries)) == (623, 431, 4742), "union count")
    print(f"78 archives verified, {len(objects)} distinct project objects, "
          f"{len(modules)} indexed modules, {len(queries)} named queries. "
          "Review alone does not execute Rocq.")
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--series", choices=SERIES, default="penalty")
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
