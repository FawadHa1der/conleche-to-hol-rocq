"""Compile the tighter search and replay the arithmetic proof independently."""
import argparse
from pathlib import Path
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from link.build import SHA
from pair import require

MODULES = "Chain Normal Search Certificate Four Odd Envelope Optimum Trio Quick Verified".split()
TARGETS = ["Count." + mod for mod in MODULES]


def inputs():
    sources = {"pure.py": SHA(HERE / "pure.py")}
    queries = {}
    for mod in MODULES:
        src = HERE / (mod + ".v")
        sources[src.name] = SHA(src)
        labels = re.findall(r"^Print Assumptions (\w+)\.$", src.read_text(), re.M)
        proofs = re.findall(r"^(?:Theorem|Lemma|Corollary|Example|Fact|Proposition) (\w+)",
                            src.read_text(), re.M)
        require(labels == proofs and len(set(labels)) == len(labels), mod)
        queries[mod] = ["Count." + mod + "." + x for x in labels]
    return sources, queries


def validate(logs):
    sources, queries = inputs()
    require(set(logs) == set(MODULES + ["kernel", "version"]), "transcripts")
    for mod in MODULES:
        require(logs[mod] == "Closed under the global context\n"*len(queries[mod]), mod)
    text = logs["kernel"]
    require(text.count("Modules were successfully checked") == 1, "completion")
    libraries = sorted(re.findall(r"^Checking library: (\S+)$", text, re.M))
    require(len(libraries) == len(set(libraries)), "duplicates")
    require([x for x in libraries if not x.startswith(("Corelib.", "Stdlib."))]
            == sorted(TARGETS), "targets")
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
                libraries=libraries, summary=summary, recursive_kernel_checked=True,
                full_port_complete=False, proof_acceptance=False)


def build(folder):
    for var in ("ROCQPATH", "COQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"):
        require(not os.environ.get(var), var)
    sources, queries = inputs()
    print(sum(map(len, queries.values())), "expected queries")
    folder.mkdir()
    logs = {}
    flags = ["-Q", ".", "Count"]

    def run(key, *argv):
        print(key, flush=True)
        p = subprocess.run(argv, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           timeout=3600)
        (folder / (key + ".log")).write_bytes(p.stdout)
        require(p.returncode == 0, p.stdout[-1500:])
        logs[key] = p.stdout.decode()

    run("version", "rocq", "--version")
    objects = {}
    for mod in MODULES:
        src = mod + ".v"
        (folder / src).write_bytes((HERE / src).read_bytes())
        require(SHA(folder / src) == sources[src], src)
        run(mod, "rocq", "compile", "-q", "-noglob", *flags, src)
        objects[mod] = SHA(folder / (mod + ".vo"))
    run("kernel", "rocq", "check", "-o", *flags, *TARGETS)
    evidence = validate(logs)
    require(sources == evidence["sources"], "sources")
    result = dict(objects=objects, evidence=evidence, logs=logs)
    (folder / "record.json").write_text(json.dumps(result, sort_keys=True))
    print("Recursive replay passed", len(evidence["libraries"]), "libraries")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fresh_directory", type=Path)
    build(parser.parse_args().fresh_directory.resolve())
