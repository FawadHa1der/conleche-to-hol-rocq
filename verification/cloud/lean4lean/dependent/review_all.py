"""Check all four research archives and deduplicate their coverage.

Python 3.10+, no prover, no network and no extraction of archived files.
Use --lean-root to check external sources too. With --git, also check all
inputs against the actual Git objects at the audited and upstream commits.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha1, sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EVIDENCE = HERE.parents[1] / "evidence"
LEAN = "5aaf5789ca978a823f2bca76d8882281b61cdf79"
CON = "d4cb0b1e6bf5b0cfb03ba81e08d52dfee71e67f4"
RUNS = (
    ("core", "injectivity", "58e9bdfdc45bdb88ddaf3028e781af6f80b000c4"),
    ("", "observers", "8c6a8aed95c590e903a3c30b9d055f9a5148140d"),
    ("collapse", "collapse", "a60833f06a3686cd6186484bf0c2a0a2a5eba901"),
    ("spectrum", "spectrum", "e6c5c8d82662a26063ecf8c762957d73ba78ab40"),
)


def require(value, info):
    if not value:
        raise ValueError(info)


def git_blobs(root, commit):
    """Read only the tracked tree. Never change the working copy."""
    raw = subprocess.check_output(
        ["git", "-C", str(root), "ls-tree", "-rz", commit, "--", "rocq", "verification/cloud"]
    )
    blobs = {}
    for entry in raw.split(b"\0"):
        if entry:
            header, path = entry.split(b"\t", 1)
            _, kind, oid = header.split()
            if kind == b"blob":
                blobs[path.decode("utf-8", errors="surrogateescape")] = oid.decode()
    return blobs


def blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--lean-root", type=Path, help="Root of the pinned LeanPort sources")
    ap.add_argument("--git", action="store_true", help="Check Git object IDs at the pinned revisions")
    ap.add_argument("--lean-tree", type=Path, help="Use a saved GitHub recursive LeanPort tree with --git")
    args = ap.parse_args()
    if args.git and args.lean_root is None:
        ap.error("--git requires --lean-root")
    if args.lean_tree:
        if not args.git:
            ap.error("--lean-tree requires --git")
        tree = json.loads(args.lean_tree.read_bytes())
        require(tree["sha"] == LEAN and tree["truncated"] is False, "LeanPort tree")
        upstream = {r["path"]: r["sha"] for r in tree["tree"] if r["type"] == "blob"}
    else:
        upstream = git_blobs(args.lean_root, LEAN) if args.git else {}
    con = git_blobs(ROOT, CON) if args.git else {}
    libraries = {}
    queries = set()
    selections = {}
    for part, name, commit in RUNS:
        src = HERE / part
        archive = EVIDENCE / f"lean4lean-{name}-v1"
        local = git_blobs(ROOT, commit) if args.git else {}
        if args.git:
            for path in [src / "pins.json", src / "check.py"] + [
                HERE.parents[1] / f for f in ("linux_job.py", "rocq_dependencies.py", "rocq_fresh_v2.py")
            ]:
                require(local.get(path.relative_to(ROOT).as_posix()) == blob(path.read_bytes()), path)
        pins = json.loads((src / "pins.json").read_bytes())
        require(pins["lean_revision"] == LEAN, name)
        if name == "observers":
            require(pins["con_revision"] == CON, name)
        modules = set()
        for row in pins["files"]:
            ns, rel = row["namespace"], row["path"]
            require(ns in {"Joint", "ConLeche", "LeanPort"}, row)
            if name != "observers":
                require(ns != "ConLeche", row)
            key = ns + "." + Path(rel).stem
            require(key not in modules and libraries.setdefault(key, row) == row, key)
            modules.add(key)
            if ns == "LeanPort" and args.lean_root is None:
                continue
            data = ((args.lean_root if ns == "LeanPort" else ROOT) / rel).read_bytes()
            require(sha256(data).hexdigest() == row["sha256"] and blob(data) == row["blob"], rel)
            if args.git:
                require((upstream if ns == "LeanPort" else local).get(rel) == row["blob"], rel)
                if ns == "ConLeche":
                    require(con.get(rel) == row["blob"], rel)
        selections[name] = modules
        named = pins["assumptions"]
        require({"Joint." + m for m in named} == {m for m in modules if m.startswith("Joint.")}, name)
        for m, labels in named.items():
            require(labels and len(set(labels)) == len(labels), m)
            queries.update((m, q) for q in labels)
        result = subprocess.check_output([sys.executable, "-B", str(archive / "review.py")])
        require(result == (archive / "review.log").read_bytes(), archive)
        print(name, result.decode().splitlines()[0], flush=True)
    require(selections["injectivity"] < selections["collapse"] < selections["spectrum"], "scope")
    require(selections["spectrum"] - selections["collapse"] == {"Joint.Spectrum"}, "extension")
    require(selections["injectivity"] <= selections["observers"], "core coverage")
    local_files = {p.relative_to(ROOT).as_posix() for p in HERE.rglob("*.v")}
    missing = local_files - {row["path"] for row in libraries.values() if row["namespace"] == "Joint"}
    require(not missing, sorted(missing))
    counts = Counter(row["namespace"] for row in libraries.values())
    print(f"Union of overlapping audits: {len(libraries)} libraries {dict(counts)}, "
          f"{len(queries)} named queries, {len(local_files)} local .v files covered")
    print("LeanPort source bytes checked" if args.lean_root else
          "External LeanPort files checked by recorded digest only")
    if args.git:
        print("Source blob IDs match both pinned upstream trees and all four audited commits")
        if args.lean_tree:
            print("LeanPort tree read from supplied JSON. Its provenance is trusted.")
    print("proof_acceptance=false full_port_complete=false")


if __name__ == "__main__":
    main()
