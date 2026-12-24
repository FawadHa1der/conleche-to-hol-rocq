"""Check all five cumulative pairs through the shared-rank and CNF proofs."""
import argparse
from pathlib import Path
import subprocess
import sys

from pair import HERE, EVIDENCE, PINS as INDEXED, compare, require, review
from limit_pair import PINS as LIMIT, extends
from composition_pair import PINS as COMPOSITION
from independent_pair import PINS as INDEPENDENT

PINS = {
    "rank": "4ecbcbc4b6848051e46fbc27dc54f2632631aaf878d53ea4f607f91a6123b244",
    "rank-reproduction": "c6bcb2e48421e2df2b0a2a3a85e3746e1827a3edc1eb9644ad5c38416b2239cd",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--build", nargs=2, type=Path, metavar=("ARITY_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    previous = None
    for pins in (INDEXED, LIMIT, COMPOSITION, INDEPENDENT, PINS):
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
    print("Ten archives and cumulative prefixes verified. Review does not execute Rocq.")
    if args.build:
        arity, out = args.build
        subprocess.run([sys.executable, "-B", HERE / "check.py", "build", arity, out,
                        *a["modules"], "--lean-root", args.lean_root], check=True)
        compare(a, review(out, args.lean_root))
        print("Recompiled objects and compiler logs match the reference.")


if __name__ == "__main__":
    main()
