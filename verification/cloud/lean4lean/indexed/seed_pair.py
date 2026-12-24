"""Review stored programs and jointly optimal selector strategies."""
import argparse
from pathlib import Path
import re

import layers
import policy_pair
from pair import EVIDENCE, HERE, compare, require


MODULES = {
    "both": "JointDeepBounds JointDeepRows JointDeep JointFlat JointBoth JointFlatList".split(),
    "seedrun": """
        SeedGraph SeedCost SeedStep SeedRounds SeedImage SeedDelta SeedFold SeedTyped
        SeedInfer SeedCheck SeedAdmit SeedBatch SeedEqualRaw SeedEqual SeedRetain
        SeedPublic SeedTower SeedInstall SeedTowerType SeedScott SeedSwitch
    """.split(),
}
PARENT = {"both": "signal", "seedrun": "linked"}
PINS = {
    "both": (
        "188f5bced3eca2abfc72d7cbc4a2385652487265744e46e71900149eae4b174a",
        "3667e093b7a96a18bf58b9bb53c77d492eb3cfbe310d1715580adf2a794b0a3b",
    ),
    "seedrun": (
        "0e7c6cb3842e37a398176e2c08896ea6fed11264177c3f0da2d25b1812c4d063",
        "ee363930edd41b8c46710e9ac1147c0c9c59ec09e165bc698cd2d3baff84e623",
    ),
}


def inventory(modules):
    # All top-level proofs in this extension have explicit assumption queries.
    names = []
    for module in modules:
        source = (HERE / (module + ".v")).read_text()
        lemmas = re.findall(r"^(?:Theorem|Lemma|Example|Corollary|Proposition|Fact) ([\w']+)",
                            source, re.M)
        require(lemmas == re.findall(r"^Print Assumptions ([\w']+)\.$", source, re.M),
                f"missing or reordered queries in {module}")
        names.extend(f"Joint.{module}.{name}" for name in lemmas)
    return names


def verify(lean_root):
    records = policy_pair.verify(lean_root)
    require(not records.keys() & MODULES.keys(), "duplicate series")
    for name, modules in MODULES.items():
        parent = PARENT[name]
        new = inventory(modules)
        sides = []
        for suffix, base, pin, digest in zip(
            ("", "-reproduction"), records[parent], policy_pair.PINS[parent], PINS[name], strict=True
        ):
            path = EVIDENCE / f"lean4lean-{name}{suffix}-v1"
            record = layers.verify(path, base, pin, modules, digest)
            require(record["closed"] == base["closed"] + new, "query inventory")
            has_pattern = "Joint.WrappedRunPattern.pat" in record["summary"]
            require(has_pattern == (parent == "linked"), f"{name} pattern")
            sides.append(record)
        a, b = sides
        compare(a, b)
        for key in ("base_record", "kernel"):
            require(a[key] != b[key], f"identical {key} in {name}")
        records[name] = a, b
        print(f"{name} and reproduction each have {len(a['objects'])} project objects, "
              f"{len(a['libraries'])} libraries and {len(a['closed'])} named queries, "
              f"including {len(new)} new ones")

    # Six earlier pairs were checked en route to "observe".
    archives = 2 * (len(records) + 6)
    require(archives == 158, "number of archives")
    counts = tuple(len(set().union(*(a[k] for a, _ in records.values())))
                   for k in ("objects", "modules", "closed"))
    require(counts == (1110, 918, 7649), "union count")
    print(f"{archives} archives verified, {counts[0]} distinct project objects, "
          f"{counts[1]} indexed modules, {counts[2]} named queries. "
          "Review alone does not execute Rocq.")
    return records


def controls(records):
    """Exercise the inner verifier on changed records without editing the archives."""
    from copy import deepcopy
    from unittest.mock import patch

    rejected = 0
    for name, modules in MODULES.items():
        path = EVIDENCE / f"lean4lean-{name}-v1"
        parent = PARENT[name]
        base = records[parent][0]
        pin = policy_pair.PINS[parent][0]
        original = records[name][0]
        for field in ("proof_acceptance", "full_port_complete", "recursive_kernel_checked",
                      "base_record", "objects", "closed", "commands"):
            data = deepcopy(original)
            if field == "objects":
                del data[field][f"Joint.{modules[-1]}"]
            elif field == "closed":
                data[field].pop()
            elif field == "commands":
                data[field][-1]["sha256"] = "0" * 64
            elif field == "base_record":
                data[field] = "0" * 64
            else:
                data[field] = not data[field]
            with patch.object(layers.check, "load", return_value=data):
                try:
                    layers.verify(path, base, pin, modules)
                except ValueError as error:
                    expected = "kernel" if field == "commands" else "extension inventory"
                    require(str(error) == expected, f"unexpected rejection for {name} {field}")
                    rejected += 1
                else:
                    raise RuntimeError(f"undetected change to {name} {field}")
    require(rejected == 14, "control count")
    print(f"Rejected {rejected} independent in-memory changes without outer digest pins.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--controls", action="store_true", help="test rejection of edited records")
    parser.add_argument("--series", choices=MODULES, default="seedrun")
    parser.add_argument("--build", nargs=2, type=Path, metavar=("PARENT_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    records = verify(args.lean_root)
    if args.controls:
        controls(records)
    if args.build:
        tree, out = (p.resolve() for p in args.build)
        modules = MODULES[args.series]
        # A rebuilt parent may have different timings and path-sensitive kernel log.
        # Demand identical objects, sources, queries and compile commands and logs.
        base = layers.check.load(layers.record(tree))
        compare(records[PARENT[args.series]][0], base)
        pin = layers.check.sha(layers.record(tree) / "result.json")
        layers.build(tree, out, base, pin, modules)
        compare(records[args.series][0], layers.verify(out, base, pin, modules))
        print("Recompiled objects and compiler logs match the reference.")


if __name__ == "__main__":
    main()
