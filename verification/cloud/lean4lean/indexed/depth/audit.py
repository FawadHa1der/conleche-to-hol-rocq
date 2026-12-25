"""Compile and recursively check the metadata series, or verify both compressed records."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import layers
import many_pair
from head import audit as head
from link import build as bridge
from pair import EVIDENCE, require

MODULES = ["Budget", "Series", "Examples"]
TARGETS = ["Depth." + name for name in MODULES]
ARCHIVE = HERE / "pair.json.xz"


def inputs():
    sources = {"audit.py": bridge.SHA(Path(__file__))}
    queries = {}
    for name in MODULES:
        path = HERE / (name + ".v")
        sources[path.name] = bridge.SHA(path)
        labels = re.findall(r"^Print Assumptions (\w+)\.$", path.read_text(), re.M)
        proofs = re.findall(r"^(?:Theorem|Example|Lemma|Corollary|Fact|Proposition) (\w+)",
                            path.read_text(), re.M)
        require(labels == proofs and len(set(proofs)) == len(proofs), name + " labels")
        queries[name] = ["Depth." + name + "." + x for x in labels]
    require(sum(map(len, queries.values())) == 17, "query count")
    return sources, queries


def validate(logs, base, front):
    sources, queries = inputs()
    require(set(logs) == set(MODULES + ["kernel", "version"]), "transcripts")
    require(logs["version"].strip() == base["version"], "version")
    for name in MODULES:
        require(logs[name] == "Closed under the global context\n"*len(queries[name]), name)
    text = logs["kernel"]
    require(text.count("Modules were successfully checked") == 1, "completion")
    libs = sorted(re.findall(r"^Checking library: (\S+)$", text, re.M))
    require(len(libs) == len(set(libs)), "duplicates")
    require([x for x in libs if x.startswith("Depth.")] == sorted(TARGETS), "targets")
    require([x for x in libs if x.startswith("Front.")] == ["Front.HeadScan", "Front.HeadStep"],
            "front imports")
    require("LeanPort.Declarations" in libs and "LeanPort.Checker" in libs, "checker")
    known = set(base["libraries"]) | set(front["evidence"]["libraries"]) | set(TARGETS)
    require(set(libs) <= known and not any(x.startswith("Joint.") for x in libs), "imports")
    imports = dict(base["objects"])
    imports.update({"Front." + k: v for k, v in front["objects"].items()})
    checked = re.findall(r"^  checking cst:(Depth\.\S+)$", text, re.M)
    for group in queries.values():
        for label in group:
            require(checked.count(label) == 1, label)
    require(text.count("CONTEXT SUMMARY") == 1, "context")
    summary = text.split("CONTEXT SUMMARY")[-1].strip()
    for field in ("Axioms", "Constants/Inductives relying on type-in-type",
                  "Constants/Inductives relying on unsafe (co)fixpoints",
                  "Inductives whose positivity is assumed"):
        require("* " + field + ": <none>" in summary.splitlines(), field)
    return dict(sources=sources, queries=queries, version=logs["version"],
                dependencies={x: imports[x] for x in libs if x in imports},
                libraries=libs, summary=summary, recursive_kernel_checked=True,
                full_port_complete=False, proof_acceptance=False)


def build(tree, front, folder):
    for var in ("ROCQPATH", "COQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"):
        require(not os.environ.get(var), var)
    parent, base, direct = bridge.parents(tree, front)
    sources, _ = inputs()
    folder.mkdir()
    flags = ["-Q", str(tree / "LeanPort"), "LeanPort", "-Q", str(front), "Front",
             "-Q", ".", "Depth"]
    logs, objects = {}, {}

    def run(key, *argv):
        print(key, flush=True)
        p = subprocess.run(argv, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           timeout=900)
        (folder / (key + ".log")).write_bytes(p.stdout)
        require(p.returncode == 0, p.stdout[-1000:])
        logs[key] = p.stdout.decode()

    run("version", "rocq", "--version")
    for name in MODULES:
        src = name + ".v"
        (folder / src).write_bytes((HERE / src).read_bytes())
        require(bridge.SHA(folder / src) == sources[src], src)
        run(name, "rocq", "compile", "-q", "-noglob", *flags, src)
        objects[name] = bridge.SHA(folder / (name + ".vo"))
    run("kernel", "rocq", "check", "-o", *flags, *TARGETS)
    evidence = validate(logs, base, direct)
    require(sources == evidence["sources"] and bridge.parents(tree, front)[0] == parent, "inputs")
    row = dict(parent=parent, front=bridge.FRONT, logs=logs, objects=objects, evidence=evidence)
    (folder / "record.json").write_text(json.dumps(row, sort_keys=True))
    print("Recursive replay passed", len(evidence["libraries"]), "libraries")


def review(side, row, base, direct):
    require(set(row) == {"parent", "front", "logs", "objects", "evidence"}, "fields")
    require(row["parent"] == bridge.PINS[side] and row["front"] == bridge.FRONT, "parents")
    expected = validate(row["logs"], base, direct)
    data = row["evidence"]
    require(data == expected and data["proof_acceptance"] is False and
            data["full_port_complete"] is False and data["recursive_kernel_checked"] is True,
            "evidence")
    require(set(row["objects"]) == set(MODULES) and
            all(layers.check.digest(v) for v in row["objects"].values()), "objects")


def verify(controls=False, fresh=()):
    require(bridge.SHA(ARCHIVE) == (HERE / "pair.sha256").read_text().strip(), "depth pin")
    left, right = json.loads(lzma.decompress(ARCHIVE.read_bytes()))
    path = EVIDENCE / "lean4lean-namedmixed-pair-v1.json.xz"
    require(bridge.SHA(path) == many_pair.PINS["namedmixed"][0], "namedmixed pin")
    require(bridge.SHA(head.ARCHIVE) == bridge.FRONT, "front pin")
    direct = head.review()
    parents = []
    for i, source in enumerate(json.loads(lzma.decompress(path.read_bytes()))):
        text = source["result.json"]
        require(sha256(text.encode()).hexdigest() == bridge.PINS[i], "record pin")
        parents.append((json.loads(text), direct[i]))
    for i, row in enumerate((left, right)):
        review(i, row, *parents[i])
    require(left["logs"]["kernel"] != right["logs"]["kernel"], "duplicate transcript")
    for key in ("objects", "evidence"):
        require(left[key] == right[key], key)
    for folder in fresh:
        row = json.loads((folder / "record.json").read_text())
        i = bridge.PINS.index(row["parent"])
        review(i, row, *parents[i])
        require(row["objects"] == left["objects"] and row["evidence"] == left["evidence"],
                "reproduction")
        for key, text in row["logs"].items():
            require((folder / (key + ".log")).read_text() == text, key)
        for name, digest in row["objects"].items():
            require(bridge.SHA(folder / (name + ".vo")) == digest, name)
        print("Fresh build matches", folder)
    if controls:
        for key, why in (("parent", "parents"), ("proof_acceptance", "evidence"),
                         ("full_port_complete", "evidence"), ("recursive_kernel_checked", "evidence"),
                         ("Series", "Series"), ("kernel", "Depth.Series.accepts")):
            bad = deepcopy(left)
            if key == "parent":
                bad[key] = "0"*64
            elif key == "kernel":
                bad["logs"][key] = bad["logs"][key].replace("checking cst:" + why + "\n", "")
            elif key == "Series":
                bad["logs"][key] = ""
            else:
                bad["evidence"][key] = not bad["evidence"][key]
            try:
                review(0, bad, *parents[0])
            except ValueError as exc:
                require(str(exc) == why, "wrong rejection")
            else:
                raise RuntimeError("undetected edit " + key)
        print("Rejected six depth record changes.")
    print("Depth 3 modules, 17 queries,", len(left["evidence"]["libraries"]), "libraries per side")
    print("Review alone does not execute Rocq.")
    print("full_port_complete=false proof_acceptance=false")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", nargs=3, type=Path, metavar=("MIXED", "FRONT", "NEW"))
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--fresh", type=Path, action="append", default=[])
    args = parser.parse_args()
    if args.build:
        build(*(p.resolve() for p in args.build))
    else:
        verify(args.controls, args.fresh)
