"""Check paired replays of the independent universes, open calls and mixed admissions."""
import argparse
from pathlib import Path
import subprocess
import sys

from pair import HERE, EVIDENCE, PINS as INDEXED, compare, require, review
from limit_pair import PINS as LIMIT, extends
from composition_pair import PINS as COMPOSITION

PINS = {
    "independent": "3f498fa829ce109ff9a9ad4b74e5dfed11958a7826c51551c3cb5bd32c8ddefd",
    "independent-reproduction": "67c87af5de96fb1bb8fb404ccb6c88ee03c63be1570d157eec8ef894b74a173e",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--build", nargs=2, type=Path, metavar=("ARITY_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    previous = None
    for pins in (INDEXED, LIMIT, COMPOSITION, PINS):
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
    print("Eight archives and cumulative prefixes verified. Review does not execute Rocq.")
    if args.build:
        arity, out = args.build
        subprocess.run([sys.executable, "-B", HERE / "check.py", "build", arity, out,
                        *a["modules"], "--lean-root", args.lean_root], check=True)
        compare(a, review(out, args.lean_root))
        print("Recompiled objects and compiler logs match the reference.")


if __name__ == "__main__":
    main()
