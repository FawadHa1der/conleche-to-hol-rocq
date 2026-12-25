"""Check fixed-list and mixed-environment proofs and the cumulative indexed archive."""
import argparse
from copy import deepcopy
import gzip
import io
import json
import lzma
from pathlib import Path
from unittest.mock import patch
import zipfile

import compose_pair
import edge_pair
import layers
import policy_pair
import seed_pair
from convert_pair import common
from pair import EVIDENCE, compare, require


EXTRA = {
    "solo": "SoloMarker SoloOutside SoloUpper SoloExact".split(),
    "one": """
        OneBox OnePrice OneHigh OnePack OneSide OneUpperCore OneUpper OneExact
    """.split(),
    "stream": """
        StreamRead StreamReadTable StreamReadRequest StreamReadTests
        StreamRun StreamEquation StreamTyped
    """.split(),
}
PARENT = {"solo": "signal", "one": "signal", "stream": "linked"}
PRIOR = {"solo": "edge", "one": "edge", "stream": "compose"}
PREFIX = {"edge": edge_pair.MODULES, "compose": compose_pair.MODULES["compose"]}
MODULES = {k: PREFIX[PRIOR[k]] + more for k, more in EXTRA.items()}
# One pin for the whole pair followed by the uncompressed manifests in order.
PINS = {
    "solo": (
        "f4d67cf47ce4060775a201ce2f5a8a52433b93246da43f52b1a48ffeaebbf562",
        "63656726fa1dd6aecc942de1d32c33422db62f8c669e4d356fc614dd539bd4dc",
        "479acebb31d5508e0503698e6b6e3c10def83f0f8e161b3553842434543104cc",
    ),
    "one": (
        "8f561f17abbc71be3d02002c7a0ed4df89bb900efdd359ead49f7257a8dbd8bd",
        "42efcdded61f478b54e13149a2bbb624daa735cffee0dd9f82487a16b0d08bca",
        "d2d71297c69e2c8c89b728a74b5038b3184236bacdd72a1e73423274b13823f1",
    ),
    "stream": (
        "ae7ddd63b184ffd05bc0fa3de50fb3c970cd439d0d6ae25f6bc36ddf5ea633a0",
        "a09bfe2608ad526f88ab2ec3d6954ba2f1e6bf9f77ae182763faef87538e1c25",
        "f9d27cda7057df38c83130a044f526a3d4b6eb05eff86053513f57f7f99a3d44",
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
    require(counts == (1171, 979, 8073), "union count")
    archives = 2 * (len(records) + 6 + 1)
    require(archives == 174, "archive count")
    print(f"{archives} archives verified, {counts[0]} distinct project objects, "
          f"{counts[1]} indexed modules, {counts[2]} named queries. "
          "Review alone does not execute Rocq.")
    if controls:
        print("Rejected 18 additional in-memory manifest edits and 6 transcript edits.")
    return records, direct


def verify(lean_root, controls=False):
    records, direct = edge_pair.verify(lean_root, controls)
    return extend(records, direct, controls)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--series", choices=EXTRA, default="stream")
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
