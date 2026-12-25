"""Fresh Live build over pinned namedmixed, Front, Bridge and both Count parents."""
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
from count import build as count
from link.build import PINS, SHA
from pair import require

MODULES = ("Gates Needed Install Weights Second Arity Uniform Boundaries Threshold "
           "Resume Compressed Suspend Eta Probe Controls Interrupt Metadata Twins").split()
TARGETS = ["Live." + name for name in MODULES]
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
        queries[name] = ["Live." + name + "." + q for q in labels]
    return sources, queries


def inventory(folder, row):
    files = {name + ".vo": digest for name, digest in row["objects"].items()}
    files.update({key: v for key, v in row["evidence"]["sources"].items() if key.endswith(".v")})
    require(set(files) == {str(p.relative_to(folder)) for p in folder.rglob("*")
                           if p.suffix in (".v", ".vo")}, "count files")
    for key, digest in files.items():
        path = folder / key
        require(not path.is_symlink() and SHA(path) == digest, key)
    return files


def parents(tree, front, bridge, calls, shared):
    pin, base, head, data = count.parents(tree, front, bridge)
    side = PINS.index(pin)
    rows, files = [], {}
    for key, folder in zip(SERIES, (calls, shared), strict=True):
        archive = spectrum_pair.archive(key)
        require(SHA(archive) == spectrum_pair.PINS[key], key + " pin")
        row = json.loads(lzma.decompress(archive.read_bytes()))[side]
        spectrum_pair.review(key, row, side, base, head, data)
        rows.append(row)
        for name, digest in inventory(folder, row).items():
            require(files.setdefault(name, digest) == digest, name)
    return pin, (base, head, data, *rows), files


def validate(logs, base, head, data, calls, shared):
    sources, queries = inputs()
    require(set(logs) == set(MODULES + ["version", "kernel"]), "transcripts")
    require(logs["version"] == data["logs"]["version"], "version")
    for name in MODULES:
        require(logs[name] == "Closed under the global context\n"*len(queries[name]), name)
    text = logs["kernel"]
    require(text.count("Modules were successfully checked") == 1, "completion")
    libs = sorted(re.findall(r"^Checking library: (\S+)$", text, re.M))
    require(len(libs) == len(set(libs)), "duplicate library")
    require([x for x in libs if x.startswith("Live.")] == sorted(TARGETS), "targets")
    known, imports = set(base["libraries"]), dict(base["objects"])
    for tag, row in (("Front", head), ("Bridge", data), ("Count", calls), ("Count", shared)):
        known.update(row["evidence"]["libraries"])
        for mod, digest in row["objects"].items():
            key = tag + "." + mod
            require(imports.setdefault(key, digest) == digest, key)
    require(set(libs) <= known | set(TARGETS), "imports")
    for name in ("LeanPort.Checker", "LeanPort.Declarations", "Joint.MixedCases",
                 "Joint.ComposePublic", "Front.HeadDecision", "Bridge.Observe",
                 "Bridge.Alarm", "Count.Shared", "Count.Realize"):
        require(name in libs, name)
    checked = Counter(re.findall(r"^  checking cst:(Live\.\S+)$", text, re.M))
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
    return dict(parent=PINS[side], bridge=bridge_pair.PIN, bytecode_compiler=True,
                count={key: spectrum_pair.PINS[key] for key in SERIES})


def build(tree, front, bridge, calls, shared, folder):
    for var in ("ROCQPATH", "COQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"):
        require(not os.environ.get(var), var)
    sources, queries = inputs()
    print(sum(map(len, queries.values())), "expected queries")
    roots = tree, front, bridge, calls, shared
    pin, ancestors, files = parents(*roots)
    folder.mkdir()
    union = folder / "Count"
    union.mkdir()
    for name, digest in files.items():
        src = calls / name if (calls / name).exists() else shared / name
        shutil.copyfile(src, union / name)
        require(SHA(union / name) == digest, name)
    local = folder / "Live"
    local.mkdir()
    flags = ["-Q", str(tree / "LeanPort"), "LeanPort", "-Q", str(tree / "Joint"), "Joint",
             "-Q", str(front), "Front", "-Q", str(bridge), "Bridge",
             "-Q", "Count", "Count", "-Q", "Live", "Live"]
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
        run(name, "rocq", "compile", "-q", "-noglob", *flags, "Live/" + src)
        objects[name] = SHA(local / (name + ".vo"))
    run("kernel", "rocq", "check", "-o", "-bytecode-compiler", "yes", *flags, *TARGETS)
    evidence = validate(logs, *ancestors)
    require(sources == evidence["sources"], "sources")
    require(parents(*roots)[0] == pin, "parents")
    for name, digest in files.items():
        require(SHA(union / name) == digest, name)
    for name, digest in objects.items():
        require(SHA(local / (name + ".vo")) == digest, name)
    row = dict(**ancestry(PINS.index(pin)), objects=objects, logs=logs, evidence=evidence)
    (folder / "record.json").write_text(json.dumps(row, sort_keys=True))
    print("Recursive replay passed", len(evidence["libraries"]), "libraries")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("namedmixed", "front", "bridge", "calls", "shared", "fresh_directory"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    build(*(p.resolve() for p in vars(args).values()))
