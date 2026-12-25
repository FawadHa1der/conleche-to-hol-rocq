"""Build and recursively check the binary spectrum over a pinned bridge tree."""
import argparse
import json
import lzma
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import bridge_pair
from link import build as bridge
from pair import require

MODULES = ("Chain Normal Gap Necessary Generate Typed Search Spectrum "
           "Certificate Limits Lower").split()
TARGETS = ["Count." + name for name in MODULES]


def inputs():
    sources = {"build.py": bridge.SHA(HERE / "build.py")}
    queries = {}
    for name in MODULES:
        p = HERE / (name + ".v")
        sources[p.name] = bridge.SHA(p)
        labels = re.findall(r"^Print Assumptions (\w+)\.$", p.read_text(), re.M)
        proofs = re.findall(r"^(?:Example|Lemma|Theorem|Corollary|Fact|Proposition) (\w+)",
                            p.read_text(), re.M)
        require(labels == proofs and len(set(labels)) == len(labels), name)
        queries[name] = ["Count." + name + "." + q for q in labels]
    return sources, queries


def parents(tree, front, root):
    pin, base, head = bridge.parents(tree, front)
    i = bridge.PINS.index(pin)
    require(bridge.SHA(bridge_pair.ARCHIVE) == bridge_pair.PIN, "bridge pin")
    data = json.loads(lzma.decompress(bridge_pair.ARCHIVE.read_bytes()))[i]
    bridge_pair.review(i, data, base, head)
    expected = {name + ".vo": digest for name, digest in data["objects"].items()}
    expected.update({name: digest for name, digest in data["evidence"]["sources"].items()
                     if name.endswith(".v")})
    require(expected.keys() == {str(p.relative_to(root)) for p in root.rglob("*")
                                if p.suffix in (".v", ".vo")}, "bridge files")
    for name, digest in expected.items():
        require(not (root / name).is_symlink() and bridge.SHA(root / name) == digest, name)
    return pin, base, head, data


def validate(logs, base, head, data):
    sources, queries = inputs()
    require(set(logs) == set(MODULES + ["version", "kernel"]), "transcripts")
    require(logs["version"] == data["logs"]["version"], "version")
    for name in MODULES:
        require(logs[name] == "Closed under the global context\n"*len(queries[name]), name)
    text = logs["kernel"]
    require(text.count("Modules were successfully checked") == 1, "completion")
    libs = sorted(re.findall(r"^Checking library: (\S+)$", text, re.M))
    require(len(libs) == len(set(libs)), "duplicates")
    require([x for x in libs if x.startswith("Count.")] == sorted(TARGETS), "targets")
    known = set(base["libraries"]) | set(head["evidence"]["libraries"]) | set(bridge.TARGETS)
    # StronglySorted brings two further standard libraries into the closure.
    known.update(("Stdlib.Sorting.Sorted", "Stdlib.Sets.Relations_1"))
    require(set(libs) <= known | set(TARGETS), "imports")
    for name in ("Bridge.Chronology", "Bridge.Double", "Front.HeadDecision", "LeanPort.Checker",
                 "Joint.ComposeCert", "Joint.ComposePublic", "Joint.ComposeEquation"):
        require(name in libs, name)
    imports = dict(base["objects"])
    for tag, row in (("Bridge", data), ("Front", head)):
        imports.update({tag + "." + k: v for k, v in row["objects"].items()})
    checked = re.findall(r"^  checking cst:(Count\.\S+)$", text, re.M)
    for group in queries.values():
        for q in group:
            require(checked.count(q) == 1, q)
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


def build(tree, front, root, folder):
    for var in ("ROCQPATH", "COQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"):
        require(not os.environ.get(var), var)
    pin, base, head, data = parents(tree, front, root)
    sources, queries = inputs()
    print(sum(map(len, queries.values())), "expected queries")
    folder.mkdir()
    flags = ["-Q", str(tree / "LeanPort"), "LeanPort", "-Q", str(tree / "Joint"), "Joint",
             "-Q", str(front), "Front", "-Q", str(root), "Bridge", "-Q", ".", "Count"]
    logs = {}

    def run(key, *argv):
        print(key, flush=True)
        p = subprocess.run(argv, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           timeout=3600)
        (folder / (key + ".log")).write_bytes(p.stdout)
        require(p.returncode == 0, p.stdout[-1500:])
        logs[key] = p.stdout.decode()

    run("version", "rocq", "--version")
    objects = {}
    for name in MODULES:
        src = name + ".v"
        (folder / src).write_bytes((HERE / src).read_bytes())
        require(bridge.SHA(folder / src) == sources[src], src)
        run(name, "rocq", "compile", "-q", "-noglob", *flags, src)
        objects[name] = bridge.SHA(folder / (name + ".vo"))
    run("kernel", "rocq", "check", "-o", *flags, *TARGETS)
    evidence = validate(logs, base, head, data)
    require(sources == evidence["sources"], "sources")
    require(parents(tree, front, root)[0] == pin, "parents")
    record = dict(parent=pin, bridge=bridge_pair.PIN, objects=objects, logs=logs, evidence=evidence)
    (folder / "record.json").write_text(json.dumps(record, sort_keys=True))
    print("Recursive replay passed", len(evidence["libraries"]), "libraries")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("namedmixed", "front", "bridge", "fresh_directory"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    build(*(p.resolve() for p in vars(args).values()))
