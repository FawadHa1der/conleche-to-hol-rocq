"""Check six cumulative and three overlapping pairs over the arity parents."""
import argparse
from pathlib import Path
import subprocess
import sys

from pair import HERE, EVIDENCE, PINS as INDEXED, compare, require, review
from limit_pair import PINS as LIMIT, extends
from composition_pair import PINS as COMPOSITION
from independent_pair import PINS as INDEPENDENT
from rank_pair import PINS as RANK
from zero_pair import PINS as ZERO

PINS = {
    "convert": "75b61b253caf0f7ef88262b12f7b69f8affb8e7fc3d3883021a2c066eb1c7a67",
    "convert-reproduction": "22767e639753da093602ce0e48bb78eb0a7278746eaf92f803c862915e60a88e",
}
EXPOSE = {
    "expose": "050d098f399e9fa9dfcb3d9495dafb1062bb47e2ab1191a597e95a28be00363f",
    "expose-reproduction": "e8bc671dd5ae42e2ad16a20d1e6c4f6382d67e646f31141885a3e317f1d83bbb",
}
CAP = {
    "cap": "cad6997be9644657938e52dc1ce6a351dc7ba7af4ec42de34591387808aa74ef",
    "cap-reproduction": "af69ec2aa4cffecb99e5b88be89b282c5e7dbe035ec201c11659193499082a6d",
}


def checked_pair(pins, lean_root):
    a, b = [review(EVIDENCE / f"lean4lean-{tag}-v1", lean_root, pin)
            for tag, pin in pins.items()]
    compare(a, b)
    for key in ("base_record", "kernel"):
        require(a[key] != b[key], f"identical {key}")
    return a, b


def common(a, b):
    for key in ("driver", "reviewer", "arity_pin", "base_record", "version"):
        require(a[key] == b[key], f"changed {key}")
    for key in ("sources", "objects"):
        for file in a[key].keys() & b[key].keys():
            require(a[key][file] == b[key][file], f"changed {key} for {file}")
    # Compare compiler output for every overlapping indexed source,
    # even though the focused builds have different compile orders.
    commands = [{r["argv"][-1]: r for r in data["commands"][1:-1]} for data in (a, b)]
    files = sorted(commands[0].keys() & commands[1].keys())
    compare(*[{"commands": [m[file] for file in files]} for m in commands])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--series", choices=("convert", "expose", "cap"), default="convert")
    parser.add_argument("--build", nargs=2, type=Path, metavar=("ARITY_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    previous = None
    for pins in (INDEXED, LIMIT, COMPOSITION, INDEPENDENT, RANK, PINS):
        pair = checked_pair(pins, args.lean_root)
        if previous:
            for old, new in zip(previous, pair, strict=True):
                extends(old, new)
        previous = pair

    records = {"convert": pair}
    for pins, extra in [(ZERO, []),
                        (EXPOSE, ["Expose", "ExposeTyping", "ExposeStream", "ExposeChecks"]),
                        (CAP, ["EscapeCap"])]:
        tag = next(iter(pins))
        side = checked_pair(pins, args.lean_root)
        for branch in records.values():
            for big, small in zip(branch, side, strict=True):
                common(big, small)
        mods = side[0]["modules"]
        if tag == "zero":
            require(mods == ["ZeroFuel"], "unexpected zero module")
        require([m for m in mods if m not in pair[0]["modules"]] == extra, tag)
        records[tag] = side

    firsts = [p[0] for p in records.values()]
    objects = set().union(*(record["objects"] for record in firsts))
    queries = set().union(*(record["closed"] for record in firsts))
    require((len(objects), len(queries)) == (370, 2933), "union count")
    print(f"18 archives verified, {len(objects)} distinct project objects, "
          f"{len(queries)} named queries. Review alone does not execute Rocq.")
    if args.build:
        arity, out = args.build
        original = records[args.series][0]
        subprocess.run([sys.executable, "-B", HERE / "check.py", "build", arity, out,
                        *original["modules"], "--lean-root", args.lean_root], check=True)
        compare(original, review(out, args.lean_root))
        print("Recompiled objects and compiler logs match the reference.")


if __name__ == "__main__":
    main()
