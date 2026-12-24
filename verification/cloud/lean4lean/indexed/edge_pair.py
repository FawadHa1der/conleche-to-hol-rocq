"""Review the deep fixed-list pair, then optionally replay it in a fresh tree."""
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
import layers
import policy_pair
import seed_pair
from convert_pair import common
from pair import EVIDENCE, compare, require


MORE = "DeepPoint DeepLower DeepSide DeepRoster DeepEdge".split()
MODULES = compose_pair.MODULES["inside"] + MORE
ARCHIVE = EVIDENCE / "lean4lean-edge-pair-v1.json.xz"
PIN = "b21839e6ab772570687252e786a96936564c867ad2d59ed2c3b9e6de9d1aba43"
PINS = (
    "f003aed07f2d88885edb00ea96189d41fb4a01b08c4d252ab7f042f80f222ecf",
    "50b899dfae7a57d538256e205ef415d7bd6c90da3fd006d4b707949b5fe03869",
)


def collect(tree):
    """Store each uncompressed transcript exactly, including final newline."""
    result = {}
    for path in sorted(layers.record(tree).iterdir()):
        raw = path.read_bytes()
        if path.suffix == ".gz":
            raw = gzip.decompress(raw)
        result[path.name] = raw.decode("utf-8")
    return result


def pack(first, second, dest):
    """Compress the two complete sets of UTF-8 files together, without overwriting."""
    raw = json.dumps([collect(first), collect(second)], separators=(",", ":")).encode()
    with dest.open("xb") as f:
        f.write(lzma.compress(raw, preset=7))


def review(texts, base, i):
    # The historical verifier expects .log.gz files. Restore these in memory.
    # All original raw transcript hashes and both manifest hashes are checked.
    with zipfile.ZipFile(io.BytesIO(), "w") as z:
        for name, text in texts.items():
            raw = text.encode("utf-8")
            z.writestr(name, gzip.compress(raw, mtime=0) if name.endswith(".gz") else raw)
        return layers.verify(zipfile.Path(z), base, policy_pair.PINS["signal"][i], MODULES, PINS[i])


def verify(lean_root, controls=False):
    records, direct = compose_pair.verify(lean_root)
    require(layers.check.sha(ARCHIVE) == PIN, "edge archive")
    first, second = json.loads(lzma.decompress(ARCHIVE.read_bytes()))
    extra = seed_pair.inventory(MORE)
    require(len(extra) == 42, "edge declarations")
    sides = []
    for i, texts in enumerate((first, second)):
        old = records["inside"][i]
        data = review(texts, records["signal"][i], i)
        common(old, data)
        require(data["closed"] == old["closed"] + extra, "edge queries")
        require(data["summary"] == old["summary"], "edge assumptions")
        sides.append(data)
    a, b = sides
    compare(a, b)
    for field in ("base_record", "kernel"):
        require(a[field] != b[field], f"identical {field}")
    records["edge"] = a, b
    print(f"edge and reproduction each have {len(a['objects'])} project objects, "
          f"{len(a['libraries'])} libraries and {len(a['closed'])} named queries")
    additions = (["Joint.Doubling"], ["Doubling"], direct[0]["closed"])
    counts = tuple(len(set(new).union(*(left[k] for left, _ in records.values())))
                   for k, new in zip(("objects", "modules", "closed"), additions, strict=True))
    require(counts == (1152, 960, 7932), "union count")
    archives = 2 * (len(records) + 6 + 1)
    require(archives == 168, "archive count")
    print(f"{archives} archives verified, {counts[0]} distinct project objects, "
          f"{counts[1]} indexed modules, {counts[2]} named queries. "
          "Review alone does not execute Rocq.")
    if controls:
        compose_pair.controls(records, direct)
        base = records["signal"][0]
        for field in ("full_port_complete", "proof_acceptance", "recursive_kernel_checked", "closed"):
            altered = deepcopy(a)
            if field == "closed":
                altered[field].pop()
            else:
                altered[field] = not altered[field]
            with patch.object(layers.check, "load", return_value=altered):
                try:
                    review(first, base, 0)
                except ValueError as exc:
                    require(str(exc) == "extension inventory", f"unexpected rejection for {field}")
                else:
                    raise RuntimeError(f"undetected edit of {field}")
        for name in ("kernel", "compile-DeepEdge"):
            damaged = dict(first)
            damaged[name + ".log.gz"] += "changed"
            try:
                review(damaged, base, 0)
            except ValueError as exc:
                require(str(exc) == name, "unexpected transcript rejection")
            else:
                raise RuntimeError(f"undetected transcript edit in {name}")
        print("Rejected 4 additional manifest changes and 2 raw transcript changes in memory.")
    return records, direct


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--build", nargs=2, type=Path, metavar=("SIGNAL_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    records, direct = verify(args.lean_root, args.controls)
    if args.build:
        tree, out = (p.resolve() for p in args.build)
        base, pin = layers.pinned(tree, "signal")
        compare(records["signal"][0], base)
        layers.build(tree, out, base, pin, MODULES)
        compare(records["edge"][0], layers.verify(out, base, pin, MODULES))
        print("Recompiled objects and compiler logs match the reference.")
