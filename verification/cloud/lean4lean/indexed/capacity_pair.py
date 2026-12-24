"""Check the sharp capacity results and the independent LeanPort composition replay."""
import argparse
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

import doubling
import layers
import policy_pair
import seed_pair
from convert_pair import common
from pair import EVIDENCE, compare, require


MORE = """
    SeedBudget SeedMeter SeedUniform SeedCover SeedProduct SeedOverlap SeedInner SeedLast
    SeedUnion SeedDisjoint SeedSharp SeedAttain
""".split()
MODULES = seed_pair.MODULES["seedrun"] + MORE
PINS = (
    "d0bf8b7de48b393996942ebf811effffebb08dd4cc2b56fe97dcdd9447805fed",
    "3b7282e93861fe1633aae2e96171cda9d7e0044f1de92ae10a5dda877517bc57",
)
DOUBLE = (
    "c7521fe56ad2ff5e7e9da42b697e6d7e134b10b2ef2c61fdfcf94446b32f039b",
    "188eeaff14302b512119703b140f1156414274f7ff9bfab5e58714cf536f90f2",
)


def same_double(a, b):
    for key in a.keys() | b.keys():
        if key in ("kernel", "parent"):
            require(a[key] != b[key], f"identical {key}")
        else:
            require(a[key] == b[key], f"changed {key}")


def verify(lean_root):
    records = seed_pair.verify(lean_root)
    sides, direct = [], []
    extra = seed_pair.inventory(MORE)
    require(len(extra) == 69, "new declarations")
    for suffix, base, prior, pin, expected, supplement in zip(
        ("", "-reproduction"), records["linked"], records["seedrun"],
        policy_pair.PINS["linked"], PINS, DOUBLE, strict=True
    ):
        path = EVIDENCE / f"lean4lean-capacity{suffix}-v1"
        data = layers.verify(path, base, pin, MODULES, expected)
        common(prior, data)
        require(data["closed"] == prior["closed"] + extra, "capacity queries")
        require("Joint.WrappedRunPattern.pat" in data["summary"], "missing pattern entry")
        sides.append(data)
        path = EVIDENCE / f"lean4lean-doubling{suffix}-v1"
        direct.append(doubling.review(path, base, pin, supplement))
    a, b = sides
    compare(a, b)
    for key in ("base_record", "kernel"):
        require(a[key] != b[key], f"identical {key}")
    same_double(*direct)
    print(f"capacity and reproduction each have {len(a['objects'])} project objects, "
          f"{len(a['libraries'])} libraries and {len(a['closed'])} named queries")
    records["capacity"] = a, b
    # The standalone proof shares nine existing LeanPort objects. Add its one
    # source, object and 16 queries to the union exactly once.
    direct_a = direct[0]
    additions = (["Joint.Doubling"], ["Doubling"], direct_a["closed"])
    counts = tuple(len(set(new).union(*(a[k] for a, _ in records.values())))
                   for k, new in zip(("objects", "modules", "closed"), additions, strict=True))
    require(counts == (1123, 931, 7734), "union count")
    archives = 2 * (len(records) + 6 + 1)
    require(archives == 162, "archive count")
    print(f"{archives} archives verified, {counts[0]} distinct project objects, "
          f"{counts[1]} indexed modules, {counts[2]} named queries. "
          "Review alone does not execute Rocq.")
    return records, direct


def controls(records, direct):
    seed_pair.controls(records)
    base = records["linked"][0]
    pin = policy_pair.PINS["linked"][0]
    # Supply corrupt data after the outer digest check, leaving the files intact.
    for name, original in (("capacity", records["capacity"][0]), ("doubling", direct[0])):
        path = EVIDENCE / f"lean4lean-{name}-v1"
        for field in ("full_port_complete", "proof_acceptance", "recursive_kernel_checked",
                      "closed", "driver", "kernel"):
            altered = deepcopy(original)
            if field in ("driver", "kernel"):
                altered[field] = "0" * 64
            elif field == "closed":
                altered[field].pop()
            else:
                altered[field] = not altered[field]
            with patch.object(layers.check, "load", return_value=altered):
                try:
                    if name == "capacity":
                        layers.verify(path, base, pin, MODULES, PINS[0])
                    else:
                        doubling.review(path, base, pin, DOUBLE[0])
                except ValueError as exc:
                    expected = "extension inventory" if name == "capacity" else "doubling replay"
                    require(str(exc) == expected, f"unexpected rejection for {name} {field}")
                else:
                    raise RuntimeError(f"undetected edit of {name} {field}")
    print("Rejected another 12 independent in-memory changes after the file digest checks.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--build", nargs=2, type=Path, metavar=("LINKED_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    records, direct = verify(args.lean_root)
    if args.controls:
        controls(records, direct)
    if args.build:
        tree, out = (p.resolve() for p in args.build)
        base = layers.check.load(layers.record(tree))
        compare(records["linked"][0], base)
        pin = layers.check.sha(layers.record(tree) / "result.json")
        layers.build(tree, out, base, pin, MODULES)
        compare(records["capacity"][0], layers.verify(out, base, pin, MODULES))
        print("Recompiled objects and compiler logs match the reference.")
