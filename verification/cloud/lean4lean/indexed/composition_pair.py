"""Check paired replays of the finite recursor and executable program results."""
import argparse
from pathlib import Path
import subprocess
import sys

from pair import HERE, EVIDENCE, PINS as INDEXED, compare, require, review
from limit_pair import PINS as LIMIT, extends

PINS = {
    "composition": "77a36c26e18841c1d36b4536bfd8696c5e928412b15e834c08206b471de69239",
    "composition-reproduction": "43981a179f0d4abeded6cdb0f20271d48fa4d5dd32a59c1b97fe1d5277616476",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--build", nargs=2, type=Path, metavar=("ARITY_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    previous = None
    for pins in (INDEXED, LIMIT, PINS):
        pair = [review(EVIDENCE / f"lean4lean-{tag}-v1", args.lean_root, pin)
                for tag, pin in pins.items()]
        a, b = pair
        compare(a, b)
        for key in ("base_record", "kernel"):
            require(a[key] != b[key], f"identical {key}")
        if previous:
            for old, new in zip(previous, pair, strict=True):
                extends(old, new)
        previous = pair
    print("Six archives and cumulative prefixes verified. Review does not execute Rocq.")
    if args.build:
        arity, out = args.build
        subprocess.run([sys.executable, "-B", HERE / "check.py", "build", arity, out,
                        *a["modules"], "--lean-root", args.lean_root], check=True)
        compare(a, review(out, args.lean_root))
        print("Recompiled objects and compiler logs match the reference.")


if __name__ == "__main__":
    main()
