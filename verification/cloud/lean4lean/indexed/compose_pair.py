"""Replay the composition and deep fixed-list layers and review all earlier pairs."""
import argparse
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch
import zipfile

import capacity_pair
import layers
import policy_pair
import seed_pair
from convert_pair import common
from pair import EVIDENCE, compare, require


EXTRA = {
    "compose": """
        ComposeData ComposeTable ComposeCert ComposeEquation ComposeInfer ComposeAdmit
        ComposePublic ComposeStep ComposeRun ComposeImage ComposeSwitch ComposeTyped ComposeLocal
        ComposeOpt ComposeMax ComposePeriod ComposePeriodFast ComposePeriodShape ComposePeriodUnique
        ComposeThreshold ComposeScott ComposeWitness ComposeCollapse
    """.split(),
    "inside": ["DeepInside"],
}
PRIOR = {"compose": "seedrun", "inside": "both"}
MODULES = {key: seed_pair.MODULES[PRIOR[key]] + more for key, more in EXTRA.items()}
# Each pair pins the complete ZIP bytes and its uncompressed result.json.
PINS = {
    "compose": (
        ("2f5c5f5ec66822f10a468f00a1293f1ed517647e57e8b36417fe7a3d89934f97",
         "63b9a097b6ce792e4cadfd905373ede06eaf2a98e263c32239ec12759e679067"),
        ("315c841dde9aca5f8c7f1138e0ae4ad52363a611ecbd1b42a420a24119f1e8d6",
         "2793e9513aa81cf6783b0622e9e7393d89818fda3f5dc46034ca0712be531744"),
    ),
    "inside": (
        ("2bef38e1c852daf614a75fcb4125c1f504a10c0c0965aa05a814919482d0c741",
         "b295411871c60b34c21c8b4505fb55abbd346e666948507dd822735c51eb33ad"),
        ("c13ac075d01388766a0dbd27ab261f5ae224710a32ed7f5af90006daf9ccf469",
         "c0ae30be1ed75d6b45926fb86c18a0ea486a86d461548213b5eef284045a3ee3"),
    ),
}


def review(key, side, base):
    suffix = ("", "-reproduction")[side]
    path = EVIDENCE / f"lean4lean-{key}{suffix}-v1.zip"
    parent = seed_pair.PARENT[PRIOR[key]]
    pin = policy_pair.PINS[parent][side]
    archive, digest = PINS[key][side]
    require(layers.check.sha(path) == archive, f"{key} archive")
    with zipfile.ZipFile(path) as z:
        require(len(set(z.namelist())) == len(z.namelist()), "duplicate member")
        return layers.verify(zipfile.Path(z), base, pin, MODULES[key], digest)


def verify(lean_root):
    records, direct = capacity_pair.verify(lean_root)
    for key, more in EXTRA.items():
        prior = PRIOR[key]
        parent = seed_pair.PARENT[prior]
        extra = seed_pair.inventory(more)
        sides = []
        for i in (0, 1):
            data = review(key, i, records[parent][i])
            old = records[prior][i]
            common(old, data)
            require(data["closed"] == old["closed"] + extra, f"{key} queries")
            require(data["summary"] == old["summary"], f"{key} kernel assumptions")
            sides.append(data)
        a, b = sides
        compare(a, b)
        for field in ("base_record", "kernel"):
            require(a[field] != b[field], f"identical {field}")
        print(f"{key} and reproduction each have {len(a['objects'])} project objects, "
              f"{len(a['libraries'])} libraries and {len(a['closed'])} named queries")
        records[key] = a, b

    additions = (["Joint.Doubling"], ["Doubling"], direct[0]["closed"])
    counts = tuple(len(set(new).union(*(left[k] for left, _ in records.values())))
                   for k, new in zip(("objects", "modules", "closed"), additions, strict=True))
    require(counts == (1147, 955, 7890), "union count")
    archives = 2 * (len(records) + 6 + 1)
    require(archives == 166, "archive count")
    print(f"{archives} archives verified, {counts[0]} distinct project objects, "
          f"{counts[1]} indexed modules, {counts[2]} named queries. "
          "Review alone does not execute Rocq.")
    return records, direct


def controls(records, direct):
    capacity_pair.controls(records, direct)
    for key in EXTRA:
        base = records[seed_pair.PARENT[PRIOR[key]]][0]
        # Supply corrupt data after the digest checks. Never write to the archive.
        for field in ("full_port_complete", "proof_acceptance", "recursive_kernel_checked",
                      "closed", "driver", "kernel", "objects", "base_record"):
            altered = deepcopy(records[key][0])
            if field in ("driver", "kernel", "base_record"):
                altered[field] = "0" * 64
            elif field == "objects":
                altered[field]["Joint." + EXTRA[key][-1]] = "0" * 64
            elif field == "closed":
                altered[field][-2:] = reversed(altered[field][-2:])
            else:
                altered[field] = not altered[field]
            with patch.object(layers.check, "load", return_value=altered):
                try:
                    review(key, 0, base)
                except ValueError as exc:
                    require(str(exc) == "extension inventory", f"unexpected rejection for {field}")
                else:
                    raise RuntimeError(f"undetected edit of {key} {field}")
    print("Rejected 16 additional in-memory edits after the archive and manifest checks.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--series", choices=EXTRA, default="compose")
    parser.add_argument("--build", nargs=2, type=Path, metavar=("PARENT_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    records, direct = verify(args.lean_root)
    if args.controls:
        controls(records, direct)
    if args.build:
        tree, out = (p.resolve() for p in args.build)
        parent = seed_pair.PARENT[PRIOR[args.series]]
        base, pin = layers.pinned(tree, parent)
        compare(records[parent][0], base)
        modules = MODULES[args.series]
        layers.build(tree, out, base, pin, modules)
        compare(records[args.series][0], layers.verify(out, base, pin, modules))
        print("Recompiled objects and compiler logs match the reference.")
