"""Fresh Peel replay over pinned namedmixed, Front, Bridge, Count, Live and Depth."""
import argparse
from collections import Counter
import json
import lzma
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import bridge_pair
import spectrum_pair
import live_pair
from live import build as live
from depth import audit as depth
from link.build import PINS, SHA
from pair import require

DEPTH = "371db46f3fd37405712d6dd042ceca75088b2a03e0a7dcb3ff471b317da72c1b"
MODULES = ("Strip Charge Lookup Value Relay Prefix Pending Path Signals Jump Refine Expose "
           "Residual Outcomes Diagonal Preserve Stable PathCases Hidden Admission Cert Mask "
           "Family Free Width Six Prices Tests").split()
TARGETS = ["Peel." + name for name in MODULES]
SERIES = ("calls", "shared")


def inputs():
    sources = {"build.py": SHA(HERE / "build.py")}
    queries = {}
    require(set(MODULES) == {p.stem for p in HERE.glob("*.v")}, "source inventory")
    for name in MODULES:
        p = HERE / (name + ".v")
        sources[p.name] = SHA(p)
        src = p.read_text()
        labels = re.findall(r"^Print Assumptions (\w+)\.$", src, re.M)
        proofs = re.findall(r"^(?:Example|Lemma|Theorem|Corollary|Fact|Proposition) (\w+)", src, re.M)
        require(labels == proofs and len(set(labels)) == len(labels), name + " proofs")
        queries[name] = ["Peel." + name + "." + q for q in labels]
    return sources, queries


def parents(tree, front, bridge, calls, shared, root, depths):
    pin, ancestors, files = live.parents(tree, front, bridge, calls, shared)
    side = PINS.index(pin)
    require(SHA(live_pair.ARCHIVE) == live_pair.PIN, "live digest")
    history = json.loads(lzma.decompress(live_pair.ARCHIVE.read_bytes()))[side]
    live_pair.review(side, history, *ancestors)
    require(SHA(depth.ARCHIVE) == DEPTH, "depth digest")
    budget = json.loads(lzma.decompress(depth.ARCHIVE.read_bytes()))[side]
    depth.review(side, budget, *ancestors[:2])
    live.inventory(root / "Live", history)
    live.inventory(depths, budget)
    union = root / "Count"
    require(set(files) == {str(p.relative_to(union)) for p in union.rglob("*")
                           if p.suffix in (".v", ".vo")}, "union inventory")
    for key, digest in files.items():
        require(not (union / key).is_symlink() and SHA(union / key) == digest, key)
    return pin, (*ancestors, history, budget)


def validate(logs, base, head, data, calls, shared, history, budget):
    sources, queries = inputs()
    require(set(logs) == set(MODULES + ["version", "kernel"]), "transcripts")
    require(logs["version"] == data["logs"]["version"], "version")
    for name in MODULES:
        require(logs[name] == "Closed under the global context\n"*len(queries[name]), name)
    text = logs["kernel"]
    require(text.count("Modules were successfully checked") == 1, "completion")
    libs = sorted(re.findall(r"^Checking library: (\S+)$", text, re.M))
    require(len(libs) == len(set(libs)), "duplicate library")
    require([x for x in libs if x.startswith("Peel.")] == sorted(TARGETS), "targets")
    known, imports = set(base["libraries"]), dict(base["objects"])
    for tag, row in (("Front", head), ("Bridge", data), ("Count", calls), ("Count", shared),
                     ("Live", history), ("Depth", budget)):
        known.update(row["evidence"]["libraries"])
        for mod, digest in row["objects"].items():
            key = tag + "." + mod
            require(imports.setdefault(key, digest) == digest, key)
    require(set(libs) <= known | set(TARGETS), "imports")
    for name in ("LeanPort.Checker", "LeanPort.Declarations", "Joint.ComposeCert",
                 "Joint.ComposeSwitch", "Front.HeadDecision", "Bridge.Chronology",
                 "Count.Limits", "Live.Twins", "Live.Boundaries", "Depth.Budget", "Depth.Examples"):
        require(name in libs, name)
    checked = Counter(re.findall(r"^  checking cst:(Peel\.\S+)$", text, re.M))
    for group in queries.values():
        for name in group:
            require(checked[name] == 1, name)
    require(text.count("CONTEXT SUMMARY") == 1, "context")
    summary = text.split("CONTEXT SUMMARY")[-1].strip()
    for field in ("Axioms", "Constants/Inductives relying on type-in-type",
                  "Constants/Inductives relying on unsafe (co)fixpoints",
                  "Inductives whose positivity is assumed"):
        require([x for x in summary.splitlines() if x.startswith("* " + field + ":")] ==
                ["* " + field + ": <none>"], field)
    return dict(sources=sources, queries=queries, version=logs["version"],
                dependencies={x: imports[x] for x in libs if x in imports},
                libraries=libs, summary=summary, recursive_kernel_checked=True,
                full_port_complete=False, proof_acceptance=False)


def ancestry(side):
    return dict(parent=PINS[side], bridge=bridge_pair.PIN, live=live_pair.PIN,
                depth=DEPTH, bytecode_compiler=True,
                count={key: spectrum_pair.PINS[key] for key in SERIES})


def build(tree, front, bridge, calls, shared, root, depths, folder):
    for var in ("ROCQPATH", "COQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"):
        require(not os.environ.get(var), var)
    sources, queries = inputs()
    print(sum(map(len, queries.values())), "expected queries")
    roots = tree, front, bridge, calls, shared, root, depths
    pin, ancestors = parents(*roots)
    folder.mkdir()
    local = folder
    flags = ["-Q", str(tree / "LeanPort"), "LeanPort", "-Q", str(tree / "Joint"), "Joint",
             "-Q", str(front), "Front", "-Q", str(bridge), "Bridge",
             "-Q", str(root / "Count"), "Count", "-Q", str(root / "Live"), "Live",
             "-Q", str(depths), "Depth", "-Q", ".", "Peel"]
    logs, objects = {}, {}

    def run(key, *argv):
        print(key, flush=True)
        log = folder / (key + ".log")
        with log.open("xb") as stream:
            p = subprocess.run(argv, cwd=folder, stdout=stream, stderr=subprocess.STDOUT,
                               timeout=3600)
        logs[key] = log.read_text()
        require(p.returncode == 0, logs[key][-1500:])

    run("version", "rocq", "--version")
    for name in MODULES:
        src = name + ".v"
        shutil.copyfile(HERE / src, local / src)
        require(SHA(local / src) == sources[src], src)
        run(name, "rocq", "compile", "-q", "-noglob", *flags, src)
        objects[name] = SHA(local / (name + ".vo"))
    run("kernel", "rocq", "check", "-o", "-bytecode-compiler", "yes", *flags, *TARGETS)
    evidence = validate(logs, *ancestors)
    require(sources == evidence["sources"], "sources")
    require(parents(*roots)[0] == pin, "parents")
    for name, digest in objects.items():
        require(SHA(local / (name + ".vo")) == digest, name)
    row = dict(**ancestry(PINS.index(pin)), objects=objects, logs=logs, evidence=evidence)
    (folder / "record.json").write_text(json.dumps(row, sort_keys=True))
    print("Recursive replay passed", len(evidence["libraries"]), "libraries")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("namedmixed", "front", "bridge", "calls", "shared", "live_root", "depth", "fresh_directory"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    build(*(p.resolve() for p in vars(args).values()))
