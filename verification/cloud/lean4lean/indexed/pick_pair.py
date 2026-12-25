"""Verify the indexed archive including the selector bounds and named forwarding graphs."""
import argparse
from copy import deepcopy
import gzip
import io
import json
import lzma
from pathlib import Path
from unittest.mock import patch
import zipfile

import stream_pair
import edge_pair
import layers
import policy_pair
import seed_pair
from convert_pair import common
from pair import EVIDENCE, compare, require


EXTRA = {
    "two": """
        TwinProbe TwinRows TwinUpper TwinMarker TwoSide TwoMixed TwoLower TwinExact
    """.split(),
    "latch": ["OutsideLatch", "OutsideLow"],
    "outerpack": ["OutsideHigh", "OutsidePack"],
    "pick": """
        PickTable PickRead PickCert PickInfer PickAdmit PickOrder PickBatch
        PickRun PickEquation PickTyped PickEnd PickHook PickTests
    """.split(),
}
PARENT = {"two": "signal", "latch": "signal", "outerpack": "signal", "pick": "linked"}
PRIOR = {"two": "edge", "latch": "edge", "outerpack": "latch", "pick": "stream"}
PREFIX = {
    "edge": edge_pair.MODULES,
    "latch": edge_pair.MODULES + EXTRA["latch"],
    "stream": stream_pair.MODULES["stream"],
}
MODULES = {k: PREFIX[PRIOR[k]] + more for k, more in EXTRA.items()}
# One pin for the whole pair followed by the uncompressed manifests in order.
PINS = {
    "two": (
        "e4652e62421ccf0cbe3e604a2b7d19c45799ffce17ac8f4dc84aed23c66f2bb0",
        "50f651e5292ff4298c60b54837080345d263e42b908d10ab9484cfea6a477a2a",
        "45e1ac00dc1a288c224e67cadcf3c9ee368b4f705d69a50b9fc1c6aa7bc60eea",
    ),
    "latch": (
        "d0e6ebc83478f3d2684cc7223059056111bc8bc5531d392e39a583aed384f940",
        "92f8be30751387124f0a0cfbec63565a9ebcd7e0bcd7dcd5d7272d7eff854264",
        "0e57840746412d0cf73051f517af2350f2789daffcb9edacd61b09a56fc17305",
    ),
    "outerpack": (
        "9a8fa491512ad6577b434f43892c57c4809d8ba8f8778b3d81d81c821d18eb36",
        "424c6925f996d0b1725a43bbcc6b364efc76a2427f9a734ae3e2c9d493a10f95",
        "fbeb55c92291a05e36670e0a9f20bffff5519bb4ad532239681612d4b2535250",
    ),
    "pick": (
        "452d3fbfd910f9d92a3fb2fcfd09fd924a728ac79fa621854ac8f49d5f0e81f6",
        "24509420fb340909fddb6de131654695918738b4d511ed137d7382acb3d3e3f4",
        "0deceecb00d895fba1bf04084b165a947f59120ebbfe152faf6cf82778722d92",
    ),
}


def review(key, texts, base, i):
    with zipfile.ZipFile(io.BytesIO(), "w") as z:
        for name, text in texts.items():
            raw = text.encode("utf-8")
            z.writestr(name, gzip.compress(raw, mtime=0) if name.endswith(".gz") else raw)
        pin = policy_pair.PINS[PARENT[key]][i]
        return layers.verify(zipfile.Path(z), base, pin, MODULES[key], PINS[key][i+1])


def reject_changes(key, texts, base, original):
    for field in ("full_port_complete", "proof_acceptance", "recursive_kernel_checked",
                  "closed", "driver", "base_record"):
        altered = deepcopy(original)
        if field == "closed":
            altered[field].pop()
        elif field in ("driver", "base_record"):
            altered[field] = "0" * 64
        else:
            altered[field] = not altered[field]
        with patch.object(layers.check, "load", return_value=altered):
            try:
                review(key, texts, base, 0)
            except ValueError as exc:
                require(str(exc) == "extension inventory", f"unexpected rejection for {field}")
            else:
                raise RuntimeError(f"undetected edit of {field}")
    for name in ("kernel", "compile-" + EXTRA[key][-1]):
        damaged = dict(texts)
        damaged[name + ".log.gz"] += "changed"
        try:
            review(key, damaged, base, 0)
        except ValueError as exc:
            require(str(exc) == name, "unexpected transcript rejection")
        else:
            raise RuntimeError(f"undetected transcript edit in {name}")


def extend(records, direct, controls=False):
    require(not records.keys() & EXTRA.keys(), "duplicate series")
    for key in EXTRA:
        path = EVIDENCE / f"lean4lean-{key}-pair-v1.json.xz"
        require(layers.check.sha(path) == PINS[key][0], f"{key} archive")
        first, second = json.loads(lzma.decompress(path.read_bytes()))
        extra = seed_pair.inventory(EXTRA[key])
        sides = []
        for i, texts in enumerate((first, second)):
            old = records[PRIOR[key]][i]
            data = review(key, texts, records[PARENT[key]][i], i)
            common(old, data)
            require(data["closed"] == old["closed"] + extra, f"{key} queries")
            require(data["summary"] == old["summary"], f"{key} kernel assumptions")
            sides.append(data)
        a, b = sides
        compare(a, b)
        for field in ("base_record", "kernel"):
            require(a[field] != b[field], f"identical {field}")
        records[key] = a, b
        print(f"{key} and reproduction each have {len(a['objects'])} project objects, "
              f"{len(a['libraries'])} libraries and {len(a['closed'])} named queries, "
              f"including {len(extra)} new ones")
        if controls:
            reject_changes(key, first, records[PARENT[key]][0], a)

    additions = (["Joint.Doubling"], ["Doubling"], direct[0]["closed"])
    counts = tuple(len(set(new).union(*(left[k] for left, _ in records.values())))
                   for k, new in zip(("objects", "modules", "closed"), additions, strict=True))
    require(counts == (1196, 1004, 8269), "union count")
    archives = 2 * (len(records) + 6 + 1)
    require(archives == 182, "archive count")
    print(f"{archives} archives verified, {counts[0]} distinct project objects, "
          f"{counts[1]} indexed modules, {counts[2]} named queries. "
          "Review alone does not execute Rocq.")
    if controls:
        print("Rejected 24 additional in-memory manifest edits and 8 transcript edits.")
    return records, direct


def verify(lean_root, controls=False):
    records, direct = stream_pair.verify(lean_root, controls)
    return extend(records, direct, controls)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--series", choices=EXTRA, default="pick")
    parser.add_argument("--build", nargs=2, type=Path, metavar=("PARENT_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    records, direct = verify(args.lean_root, args.controls)
    if args.build:
        tree, out = (p.resolve() for p in args.build)
        parent = PARENT[args.series]
        base, pin = layers.pinned(tree, parent)
        compare(records[parent][0], base)
        modules = MODULES[args.series]
        layers.build(tree, out, base, pin, modules)
        compare(records[args.series][0], layers.verify(out, base, pin, modules))
        print("Recompiled objects and compiler logs match the reference.")
