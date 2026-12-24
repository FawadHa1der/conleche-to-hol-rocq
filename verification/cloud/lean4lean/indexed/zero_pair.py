"""Review the separate zero comparison pair over the same arity parents."""
import argparse
from pathlib import Path
import subprocess
import sys

from pair import HERE, EVIDENCE, compare, require, review

PINS = {
    "zero": "c948b29f20b30da262c3ddfc3e59186279c8769ec63b6b457c82152c0539c15b",
    "zero-reproduction": "375c95f9d359edf5f25073a1c48775d67edca3dcf01af5c4e576c92ebf631e74",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--build", nargs=2, type=Path, metavar=("ARITY_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    first, second = [review(EVIDENCE / f"lean4lean-{tag}-v1", args.lean_root, pin)
                     for tag, pin in PINS.items()]
    compare(first, second)
    for key in ("base_record", "kernel"):
        require(first[key] != second[key], f"identical {key}")
    require(first["modules"] == ["ZeroFuel"], "unexpected module")
    print("Paired archives verified. Review alone does not execute Rocq.")
    if args.build:
        arity, out = args.build
        subprocess.run([sys.executable, "-B", HERE / "check.py", "build", arity, out,
                        *first["modules"], "--lean-root", args.lean_root], check=True)
        compare(first, review(out, args.lean_root))
        print("Recompiled objects and compiler logs match the reference.")


if __name__ == "__main__":
    main()
