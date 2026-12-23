"""Compare the two archived research builds, without invoking the prover."""
from argparse import ArgumentParser
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE.parents[1] / "evidence"
sys.path.insert(0, str(HERE.parent / "bounded"))
from replay import require, sha, verify_log


def read(folder):
    return json.loads((folder / "result.json").read_bytes())


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--lean-root", type=Path)
    args = ap.parse_args()
    extra = ["--lean-root", args.lean_root] if args.lean_root else []
    first = EVIDENCE / "lean4lean-admission-v1"
    second = EVIDENCE / "lean4lean-reproduction-v1"
    for folder in (first, second):
        subprocess.run([sys.executable, "-B", HERE / "check.py", "review", folder, *extra],
                       check=True, stdout=subprocess.DEVNULL)
    a, b = read(first), read(second)
    for key in a.keys() | b.keys():
        if key not in ("commands", "base_record", "kernel"):
            require(a[key] == b[key], key)
    print(len(b["objects"]), "matching project object digests,",
          len(b["libraries"]), "libraries,", len(b["closed"]), "assumption queries")
    # The second bounded record differs from the original by timings and
    # the recursive log, whose paths include the new toolchain directory.
    # Identical compile logs are already in the original bounded archive.
    preserve = second / "baseline/baseline"
    folder = preserve / "bounded"
    require(sha(folder / "result.json") == read(preserve)["base_record"], "bounded parent")
    old, fresh = read(EVIDENCE / "lean4lean-bounded-v1"), read(folder)
    before = old.pop("commands")
    after = fresh.pop("commands")
    require(old == fresh and len(before) == len(after), "bounded metadata")
    for left, right in zip(before, after):
        require(left["argv"] == right["argv"], "bounded command")
        if left["argv"][0] != "check":
            require(left["sha256"] == right["sha256"], right["argv"][-1])
    raw = gzip.decompress((folder / "kernel.log.gz").read_bytes())
    require(sha256(raw).hexdigest() == after[-1]["sha256"], "second bounded kernel")
    libs, summary = verify_log(raw.decode(), fresh["targets"], fresh["closed"])
    require(libs == fresh["libraries"] and summary == fresh["summary"], "second summary")
    print("Both archive chains verified. No proofs recompiled.")
    print("full_port_complete=false proof_acceptance=false")


if __name__ == "__main__":
    main()
