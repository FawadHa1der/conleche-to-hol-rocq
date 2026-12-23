"""Replay or review the executable inductive-admission extension of the census."""
import argparse
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parents[1] / "evidence/lean4lean-census-v1"
PIN = "f0097470910e107f3d9a511a795f81bfaba7093731db49985f260e785089f87f"
UPSTREAM = dict(revision="5aaf5789ca978a823f2bca76d8882281b61cdf79",
                path="rocq/Inductive.v", blob="cf51612e2a789230ed3dbfda32c5e5eb8e0128fd",
                sha256="64ab205dd1fb0d952331f028ffe616d0d15d40e0c6d32a0382d95e61be51934b")
sys.path.insert(0, str(HERE.parent / "safety"))
from review import FLAGS, digest, require, review, sha, totals, validate


def baseline(folder, lean_root):
    require(sha(CENSUS / "result.json") == PIN, "census pin")
    pinned = json.loads((CENSUS / "result.json").read_bytes())
    review(folder, lean_root)
    record = json.loads((folder / "result.json").read_bytes())
    # Fresh replays can have new timings, build paths and command logs.
    for key in ("sources", "closed", "targets", "objects", "version", "modules"):
        require(record[key] == pinned[key], ("census", key))
    if lean_root:
        src = lean_root / UPSTREAM["path"]
        require(sha(src) == UPSTREAM["sha256"], src)
        if (lean_root / ".git").exists():
            blob = subprocess.check_output(["git", "-C", lean_root, "rev-parse",
                UPSTREAM["revision"] + ":" + UPSTREAM["path"]], text=True).strip()
            require(blob == UPSTREAM["blob"], "Inductive revision")
    return record


def inputs(base, base_hash, modules):
    sources = dict(base["sources"])
    sources["LeanPort/Inductive.v"] = UPSTREAM["sha256"]
    closed = list(base["closed"])
    require(isinstance(modules, list) and modules, "missing modules")
    for name in modules:
        require(re.fullmatch("[A-Za-z][A-Za-z0-9_]*", name), name)
        src = HERE / (name + ".v")
        key = "Joint/" + src.name
        require(key not in sources and not src.is_symlink(), key)
        sources[key] = sha(src)
        text = src.read_text()
        labels = re.findall(r"^Print Assumptions ([\w.]+)\.$", text, re.M)
        require(labels and len(labels) == len(re.findall(r"\bPrint\s+Assumptions\b", text)), name)
        closed.extend(f"Joint.{name}.{q}" for q in labels)
    require(len(set(closed)) == len(closed), "duplicate query")
    return dict(driver=sha(Path(__file__)), census_pin=PIN, base_record=base_hash,
                upstream=UPSTREAM, modules=modules, version=base["version"],
                sources=sources, closed=closed, targets=[k[:-2].replace("/", ".") for k in sources])


def plan(data):
    yield "version", ["rocq", "--version"], 60
    yield "inductive", ["rocq", "compile", "-q", *FLAGS, "LeanPort/Inductive.v"], 300
    for name in data["modules"]:
        yield "compile-" + name, ["rocq", "compile", "-q", *FLAGS, f"Joint/{name}.v"], 300
    yield "kernel", ["rocq", "check", "-o", *FLAGS, *data["targets"]], 3600


def check_log(tag, raw, data):
    if tag == "inductive":
        require(not raw, raw[:1000])  # unchanged upstream has no Print commands
    else:
        return validate(tag, raw.decode(), data)


def build(args):
    for var in ("ROCQPATH", "COQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"):
        require(not os.environ.get(var), var)
    root = args.build.resolve()
    out = root / "evidence"
    root.mkdir()
    out.mkdir()
    folder = args.census / "evidence"
    base_hash = sha(folder / "result.json")
    base = baseline(folder, args.lean_root)
    if base_hash != PIN:
        shutil.copytree(folder, out / "baseline")
    data = inputs(base, base_hash, args.modules)
    objects = dict(base["objects"])
    hashes = {folder / "result.json": base_hash, args.census / "kernel.log": base["kernel"]}
    require(sha(args.census / "kernel.log") == base["kernel"], "census kernel")

    def copy(src, key, expected):
        require(not src.is_symlink() and sha(src) == expected, src)
        dest = root / key
        dest.parent.mkdir(exist_ok=True)
        with dest.open("xb") as f:
            f.write(src.read_bytes())
        require(sha(dest) == expected, dest)
        hashes[src] = hashes[dest] = expected

    for key, value in base["sources"].items():
        copy(args.census / key, key, value)
        copy(args.census / (key + "o"), key + "o", objects[key[:-2].replace("/", ".")])

    commands = []
    for tag, argv, timeout in plan(data):
        if argv[1] == "compile":
            key = argv[-1]
            src = args.lean_root / UPSTREAM["path"] if tag == "inductive" else HERE / Path(key).name
            copy(src, key, data["sources"][key])
        start = time.monotonic()
        proc = subprocess.run(argv, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              timeout=timeout)
        elapsed = round(time.monotonic() - start, 3)
        raw = proc.stdout
        (out / (tag + ".log.gz")).write_bytes(gzip.compress(raw, mtime=0))
        require(proc.returncode == 0, (tag, raw[-2000:].decode(errors="replace")))
        result = check_log(tag, raw, data)
        row = dict(argv=argv, exit_code=proc.returncode, sha256=sha256(raw).hexdigest(), seconds=elapsed)
        if argv[1] == "compile":
            vo = root / (key + "o")
            row["object"] = hashes[vo] = objects[key[:-2].replace("/", ".")] = sha(vo)
        elif tag == "kernel":
            libraries, summary = result
            (root / "kernel.log").write_bytes(raw)
        commands.append(row)
        print(tag, elapsed, flush=True)

    for suffix in (".v", ".vo"):
        require(set(root.rglob("*" + suffix)) ==
                {p for p in hashes if p.parent.parent == root and p.suffix == suffix}, suffix)
    for p, value in hashes.items():
        require(sha(p) == value, p)
    require(data == inputs(base, base_hash, args.modules), "inputs changed")
    data.update(commands=commands, objects=objects, libraries=libraries, summary=summary,
                kernel=commands[-1]["sha256"], recursive_kernel_checked=True,
                full_port_complete=False, proof_acceptance=False)
    (out / "result.json").write_text(json.dumps(data, indent=2) + "\n")
    (out / "check.log").write_text(totals(data))
    print(totals(data), end="")


def offline(args):
    folder = args.archive
    if (folder / "evidence").is_dir():
        folder = folder / "evidence"
    data = json.loads((folder / "result.json").read_bytes())
    archive = CENSUS if data["base_record"] == PIN else folder / "baseline"
    base = baseline(archive, args.lean_root)
    for key, value in inputs(base, sha(archive / "result.json"), data["modules"]).items():
        require(data[key] == value, key)
    objects = dict(base["objects"])
    commands = list(plan(data))
    require(len(commands) == len(data["commands"]), "commands")
    for (tag, argv, _), row in zip(commands, data["commands"]):
        require(row["argv"] == argv and row["exit_code"] == 0, tag)
        raw = gzip.decompress((folder / (tag + ".log.gz")).read_bytes())
        require(sha256(raw).hexdigest() == row["sha256"], tag)
        result = check_log(tag, raw, data)
        if argv[1] == "compile":
            require(digest(row["object"]), tag)
            objects[argv[-1][:-2].replace("/", ".")] = row["object"]
        elif tag == "kernel":
            require(data["kernel"] == row["sha256"], "kernel digest")
            require(result == (data["libraries"], data["summary"]), "kernel result")
    require(data["objects"] == objects, "object inventory")
    require(data["recursive_kernel_checked"] is True and
            data["proof_acceptance"] is False and data["full_port_complete"] is False, "flags")
    require((folder / "check.log").read_text() == totals(data), "summary")
    print(totals(data), end="")
    print("Archive integrity only. No proofs recompiled.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(required=True)
    run = actions.add_parser("build")
    run.add_argument("census", type=Path)
    run.add_argument("build", type=Path)
    run.add_argument("modules", nargs="+", metavar="MODULE")
    run.add_argument("--lean-root", type=Path, required=True)
    run.set_defaults(func=build)
    verify = actions.add_parser("review")
    verify.add_argument("archive", type=Path)
    verify.add_argument("--lean-root", type=Path)
    verify.set_defaults(func=offline)
    args = parser.parse_args()
    args.func(args)
