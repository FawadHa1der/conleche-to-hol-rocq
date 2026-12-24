"""Verify both cumulative limit archives and their indexed prefixes."""
import argparse
from pathlib import Path
import subprocess
import sys

from pair import HERE, EVIDENCE, PINS as INDEXED_PINS, compare, require, review

PINS = {
    "limit": "6db440d1ea60061b0656eea71b37b1945f81b543ee79018ea28665f797dce710",
    "limit-reproduction": "14425f78d1b31450c068ab5c4b22d2e71961ceb173531e678b56a2b82b9725d8",
}


def extends(before, after):
    for key in ("driver", "reviewer", "arity_pin", "base_record", "version"):
        require(before[key] == after[key], f"changed {key}")
    for key in ("modules", "closed", "targets"):
        require(before[key] == after[key][:len(before[key])], f"changed prefix of {key}")
    for key in ("sources", "objects"):
        require(before[key].items() <= after[key].items(), f"changed {key}")
    old = before["commands"][:-1]
    compare({"commands": old}, {"commands": after["commands"][:len(old)]})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--build", nargs=2, type=Path, metavar=("ARITY_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    pairs = []
    for pins in (INDEXED_PINS, PINS):
        a, b = [review(EVIDENCE / f"lean4lean-{tag}-v1", args.lean_root, pin)
                for tag, pin in pins.items()]
        compare(a, b)
        for key in ("base_record", "kernel"):
            require(a[key] != b[key], f"identical {key}")
        pairs.append((a, b))
    for before, after in zip(*pairs, strict=True):
        extends(before, after)
    first = pairs[1][0]
    print("Verified both pairs and unchanged prefixes. Archive review does not run Rocq.")
    if args.build:
        arity, out = args.build
        subprocess.run([sys.executable, "-B", HERE / "check.py", "build", arity, out,
                        *first["modules"], "--lean-root", args.lean_root], check=True)
        compare(first, review(out, args.lean_root))
        print("Recompiled objects and compiler logs match the reference.")


if __name__ == "__main__":
    main()
