"""Offline verification of a safety archive against the preservation replay."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PRESERVED = HERE.parents[1] / "evidence/lean4lean-preservation-v1"
PIN = "e86cde1d3e27bc42fecd09178c4057ab08fc90a5f48a07017b76b9463c4d3072"
sys.path.insert(0, str(HERE.parent / "bounded"))
from replay import FLAGS, require, sha, verify_log


def digest(value):
    return isinstance(value, str) and bool(re.fullmatch("[0-9a-f]{64}", value))


def baseline(folder, lean_root):
    cmd = [sys.executable, "-B", HERE.parent / "comparison/review.py"]
    if lean_root:
        cmd.extend(["--lean-root", lean_root])
    subprocess.run(cmd, check=True)
    reference = PRESERVED / "result.json"
    require(sha(reference) == PIN, "preservation record")
    pinned = json.loads(reference.read_bytes())
    record = json.loads((folder / "result.json").read_bytes())
    # A fresh replay changes paths in the kernel log and elapsed times
    # in the bounded record. Every source and object digest stays pinned.
    for key in ("base_record", "kernel"):
        require(digest(record[key]), key)
        pinned[key] = record[key]
    require(record == pinned, "preservation inputs or results differ")
    kernel = gzip.decompress((folder / "kernel.log.gz").read_bytes())
    require(sha256(kernel).hexdigest() == record["kernel"], "preservation kernel")
    libs, summary = verify_log(kernel.decode(), list(record["objects"]), record["closed"])
    require(libs == record["libraries"] and summary == record["summary"], "base check")
    return record


def inputs(base, base_hash, modules):
    sources = base["sources"].copy()
    closed = base["closed"].copy()
    require(isinstance(modules, list) and modules, "missing modules")
    for name in modules:
        require(re.fullmatch("[A-Za-z][A-Za-z0-9_]*", name), name)
        src = HERE / (name + ".v")
        key = "Joint/" + src.name
        require(key not in sources and not src.is_symlink(), key)
        sources[key] = sha(src)
        text = src.read_text()
        labels = re.findall(r"^Print Assumptions ([\w.]+)\.$", text, re.M)
        require(labels and len(labels) == len(re.findall(r"\bPrint\s+Assumptions\b", text)),
                f"{name}: expected one Print Assumptions per line")
        closed.extend(f"Joint.{name}.{q}" for q in labels)
    require(len(set(closed)) == len(closed), "duplicate query")
    targets = [key[:-2].replace("/", ".") for key in sources]
    return dict(driver=sha(HERE / "check.py"), reviewer=sha(HERE / "review.py"),
                base_record=base_hash, modules=modules, version=base["version"],
                sources=sources, closed=closed, targets=targets)


def plan(data):
    yield "version", ["rocq", "--version"], 60
    for name in data["modules"]:
        yield "compile-" + name, ["rocq", "compile", "-q", *FLAGS, f"Joint/{name}.v"], 300
    yield "kernel", ["rocq", "check", "-o", *FLAGS, *data["targets"]], 3600


def validate(tag, text, data):
    if tag == "version":
        require(text.strip() == data["version"], "version")
    elif tag == "kernel":
        return verify_log(text, data["targets"], data["closed"])
    else:
        prefix = "Joint." + tag[len("compile-"):] + "."
        count = sum(q.startswith(prefix) for q in data["closed"])
        require(text.splitlines() == ["Closed under the global context"] * count, (tag, text))


def totals(data):
    summary = "\n".join(line.rstrip() for line in data["summary"].splitlines())
    return (f'{len(data["targets"])} project libraries, {len(data["libraries"])} with dependencies\n'
            f'{len(data["closed"])} named queries including preservation\n'
            f'{summary}\nfull_port_complete=false proof_acceptance=false\n')


def review(folder, lean_root):
    if (folder / "evidence").is_dir():
        folder = folder / "evidence"
    data = json.loads((folder / "result.json").read_bytes())
    base_dir = PRESERVED if data["base_record"] == PIN else folder / "baseline"
    base = baseline(base_dir, lean_root)
    expected = inputs(base, sha(base_dir / "result.json"), data["modules"])
    for key, value in expected.items():
        require(data[key] == value, key)
    objects = data["objects"]
    require(set(objects) == set(data["targets"]) and base["objects"].items() <= objects.items()
            and all(digest(v) for v in objects.values()), "object inventory")
    commands = list(plan(data))
    require(len(commands) == len(data["commands"]), "command count")
    for (tag, argv, _), row in zip(commands, data["commands"]):
        require(row["argv"] == argv and row["exit_code"] == 0, tag)
        raw = gzip.decompress((folder / (tag + ".log.gz")).read_bytes())
        require(sha256(raw).hexdigest() == row["sha256"], tag)
        result = validate(tag, raw.decode(), data)
        if tag == "kernel":
            require(data["kernel"] == row["sha256"], "kernel digest")
            require(result == (data["libraries"], data["summary"]), "kernel result")
    require(data["recursive_kernel_checked"] is True and
            data["proof_acceptance"] is False and data["full_port_complete"] is False, "flags")
    require((folder / "check.log").read_text() == totals(data), "run summary")
    print(totals(data), end="")
    print("Archive integrity only. No proofs recompiled.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--lean-root", type=Path)
    args = parser.parse_args()
    review(args.archive.resolve(), args.lean_root)
