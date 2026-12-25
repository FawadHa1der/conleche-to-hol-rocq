"""Review the binary-cost, typed-call and arithmetic records against both parent pairs."""
import argparse
from collections import Counter
from contextlib import nullcontext
from copy import deepcopy
import json
import lzma
from pathlib import Path

import bridge_pair
import many_pair
import layers
from count import build, calls, pure, replay, shared
from head import audit as head
from link.build import SHA
from pair import EVIDENCE, require

PINS = {
    "shared": "c1ce95ae0e15e40dcf5840a28aa76fa76dcd020d5e45a5dcd8e1108b044732ce",
    "prices": "844053a64b8ea240122c65b6d26883dd2cf51b991ac5872e550d70e025fdfc8f",
    "calls": "af9c89b8a76dc414888b959c4ffb9df72d9e8ceec705688783341395ad5ade07",
    "pure": "a4440a7198a656b4c1f0410928fe97cca65a0b59096a27c86386999678072409",
}
COUNTS = {"prices": 79, "calls": 95, "pure": 66, "shared": 31}


def archive(key):
    return EVIDENCE / f"lean4lean-count-{key}-pair-v1.json.xz"


def review(key, row, side, base, front, bridge):
    fields = {"evidence", "objects", "logs"}
    if key not in ("pure", "shared"):
        fields.update(("parent", "bridge"))
        require(row["parent"] == build.bridge.PINS[side], "indexed parent")
        require(row["bridge"] == bridge_pair.PIN, "bridge parent")
    if key != "calls":
        fields.update(("replay", "bytecode_compiler"))
        require(row["bytecode_compiler"] is True and
                row["replay"] == SHA(replay.HERE / "replay.py"), "replay")
    require(set(row) == fields, "inventory")
    with {"calls": calls.series, "shared": shared.series}.get(key, nullcontext)():
        if key in ("pure", "shared"):
            expected = pure.validate(row["logs"])
        else:
            expected = build.validate(row["logs"], base, front, bridge)
    actual = row["evidence"]
    require(actual == expected and actual["recursive_kernel_checked"] is True and
            actual["proof_acceptance"] is False and actual["full_port_complete"] is False,
            "evidence")
    require(expected["version"].strip() == base["version"], "version")
    require(set(row["objects"]) == expected["queries"].keys() and
            all(layers.check.digest(x) for x in row["objects"].values()), "objects")
    require(sum(map(len, expected["queries"].values())) == COUNTS[key], "queries")


def controls(key, row, parents):
    def reject(bad, why):
        try:
            review(key, bad, 0, *parents)
        except ValueError as exc:
            require(str(exc) == why, "unexpected rejection " + repr(exc))
        else:
            raise RuntimeError("undetected change to " + why)

    for field in ("recursive_kernel_checked", "full_port_complete", "proof_acceptance"):
        bad = deepcopy(row)
        bad["evidence"][field] = not bad["evidence"][field]
        reject(bad, "evidence")
    bad = deepcopy(row)
    bad["evidence"]["sources"]["Search.v"] = "0"*64
    reject(bad, "evidence")
    if key == "calls":
        reject(dict(row, bridge="0"*64), "bridge parent")
    else:
        reject(dict(row, bytecode_compiler=False), "replay")
    mod, proof = {"prices": ("Lower", "normal"), "calls": ("Separation", "minimum"),
                  "shared": ("Shared", "boundaries"), "pure": ("Verified", "excludes")}[key]
    q = "Count." + mod + "." + proof
    for tag, target, reason in (
        (mod, "Closed under the global context", mod),
        ("kernel", "checking cst:" + q + "\n", q),
        ("kernel", "* Axioms: <none>", "Axioms"),
    ):
        bad = deepcopy(row)
        require(target in bad["logs"][tag], target)
        bad["logs"][tag] = bad["logs"][tag].replace(target, "omitted", 1)
        reject(bad, reason)


def extend(records, bridges, check_controls=False, fresh=()):
    parents = list(zip(records["namedmixed"], head.review(), bridges, strict=True))
    results = {}
    objects, queries = {}, set()
    for key, pin in PINS.items():
        path = archive(key)
        require(SHA(path) == pin, key + " digest")
        left, right = json.loads(lzma.decompress(path.read_bytes()))
        for i, row in enumerate((left, right)):
            review(key, row, i, *parents[i])
            for mod, digest in row["objects"].items():
                require(objects.setdefault(mod, digest) == digest, "object " + mod)
                queries.update(row["evidence"]["queries"][mod])
        require(left["logs"]["kernel"] != right["logs"]["kernel"], "duplicate transcript")
        require(bridge_pair.shared(left) == bridge_pair.shared(right), "different outputs")
        results[key] = left, right
        libs = left["evidence"]["libraries"]
        groups = Counter(name.split(".")[0] for name in libs)
        print(key, len(left["objects"]), "modules,", COUNTS[key], "queries,",
              len(libs), "libraries per side", dict(groups))
        if check_controls:
            controls(key, left, parents[0])
    require(len(objects) == 22 and len(queries) == 148, "count union")
    for key, directory in fresh:
        folder = Path(directory)
        row = json.loads((folder / "record.json").read_text())
        i = build.bridge.PINS.index(row["parent"]) if key not in ("pure", "shared") else 0
        review(key, row, i, *parents[i])
        require(bridge_pair.shared(row) == bridge_pair.shared(results[key][i]), "fresh outputs")
        for name, digest in row["objects"].items():
            require(SHA(folder / (name + ".vo")) == digest, name)
        for name, transcript in row["logs"].items():
            require((folder / (name + ".log")).read_text() == transcript, name)
        print("Fresh build matches", folder)
    if check_controls:
        print("Rejected 20 further manifest edits and 12 transcript edits.")
    print("Count union has 22 modules and 148 named queries outside Bridge, Front and Joint.")
    print("Review alone does not execute Rocq.")
    print("full_port_complete=false proof_acceptance=false")
    return results


def verify(lean_root=None, check_controls=False, fresh=()):
    records, direct = many_pair.verify(lean_root, check_controls)
    bridges = bridge_pair.extend(records, direct, check_controls)
    return extend(records, bridges, check_controls, fresh)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--fresh", nargs=2, action="append", metavar=("SERIES", "DIRECTORY"))
    args = parser.parse_args()
    verify(args.lean_root, args.controls, args.fresh or ())
