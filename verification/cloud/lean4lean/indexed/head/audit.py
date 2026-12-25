"""Build the head expansion proofs over one pinned LeanPort tree or review both records."""
import argparse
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
import policy_pair
from pair import require

MODULES = ("HeadScan HeadStep HeadExact HeadPath HeadPump HeadDecide "
           "HeadResult HeadDecision HeadCases").split()
TARGETS = ["Front." + m for m in MODULES]
ARCHIVE = HERE / "pair.json.xz"


def inputs():
    sources = {"audit.py": layers.check.sha(Path(__file__))}
    queries = {}
    for mod in MODULES:
        src = HERE / (mod + ".v")
        sources[src.name] = layers.check.sha(src)
        proofs = re.findall(r"^(?:Theorem|Example|Lemma|Corollary|Fact|Proposition) (\w+)", src.read_text(), re.M)
        labels = re.findall(r"^Print Assumptions (\w+)\.$", src.read_text(), re.M)
        require(labels == proofs and len(set(proofs)) == len(proofs), mod)
        queries[mod] = ["Front." + mod + "." + x for x in labels]
    require(sum(map(len, queries.values())) == 74, "query count")
    return sources, queries


def validate(logs):
    sources, queries = inputs()
    require(set(logs) == set(MODULES + ["version", "kernel"]), "transcript inventory")
    for mod in MODULES:
        require(logs[mod] == "Closed under the global context\n" * len(queries[mod]), mod)
    text = logs["kernel"]
    require(text.count("Modules were successfully checked") == 1, "kernel completion")
    libraries = re.findall(r"^Checking library: (\S+)$", text, re.M)
    require(sorted(x for x in libraries if x.startswith("Front.")) == sorted(TARGETS), "targets")
    require(not any(x.startswith("Joint.") for x in libraries), "unexpected Joint import")
    ports = sorted(x for x in libraries if x.startswith("LeanPort."))
    require(ports and "LeanPort.Checker" in ports, "missing checker")
    checked = re.findall(r"^  checking cst:(Front\.\S+)$", text, re.M)
    for group in queries.values():
        for q in group:
            require(checked.count(q) == 1, q)
    summary = text.split("CONTEXT SUMMARY")[-1].strip()
    for field in ("Axioms", "Constants/Inductives relying on type-in-type",
                  "Constants/Inductives relying on unsafe (co)fixpoints",
                  "Inductives whose positivity is assumed"):
        require("* " + field + ": <none>" in summary.splitlines(), field)
    return dict(sources=sources, queries=queries, version=logs["version"], ports=ports,
                libraries=sorted(libraries), summary=summary, recursive_kernel_checked=True,
                full_port_complete=False, proof_acceptance=False)


def build(tree, folder):
    for var in ("ROCQPATH", "COQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"):
        require(not os.environ.get(var), var)
    base, pin = layers.pinned(tree, "linked")
    sources, _ = inputs()
    folder.mkdir()
    logs = {}
    flags = ["-Q", str(tree / "LeanPort"), "LeanPort", "-Q", ".", "Front"]

    def run(key, *argv):
        p = subprocess.run(argv, cwd=folder, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=600)
        (folder / (key + ".log")).write_bytes(p.stdout)
        require(p.returncode == 0, p.stdout[-1500:])
        logs[key] = p.stdout.decode()
        print(key, flush=True)

    run("version", "rocq", "--version")
    require(logs["version"].strip() == base["version"], "version")
    objects = {}
    for mod in MODULES:
        src = mod + ".v"
        (folder / src).write_bytes((HERE / src).read_bytes())
        require(layers.check.sha(folder / src) == sources[src], src)
        run(mod, "rocq", "compile", "-q", "-noglob", *flags, src)
        objects[mod] = layers.check.sha(folder / (mod + ".vo"))
    run("kernel", "rocq", "check", "-o", *flags, *TARGETS)
    evidence = validate(logs)
    require(sources == evidence["sources"], "changed sources")
    layers.check.check_tree(tree, base)
    ports = {name: base["objects"][name] for name in evidence["ports"]}
    result = dict(parent=pin, objects=objects, ports=ports, evidence=evidence, logs=logs)
    if ARCHIVE.exists():
        require(shared(result) == shared(review()[0]), "fresh build differs")
    (folder / "record.json").write_text(json.dumps(result))
    print("Recursive replay passed", len(evidence["libraries"]), "libraries")


def shared(record):
    return {k: record[k] for k in ("objects", "ports", "evidence")}


def review():
    digest = sha256(ARCHIVE.read_bytes()).hexdigest()
    require(digest == (HERE / "pair.sha256").read_text().strip(), "archive digest")
    left, right = json.loads(lzma.decompress(ARCHIVE.read_bytes()))
    for i, record in enumerate([left, right]):
        require(record["parent"] == policy_pair.PINS["linked"][i], "pinned parent")
        details = validate(record["logs"])
        require(record["evidence"] == details, "inventory")
        require(sorted(record["ports"]) == details["ports"], "LeanPort inventory")
        require(set(record["objects"]) == set(MODULES), "object inventory")
        require(all(layers.check.digest(x) for group in ("objects", "ports")
                    for x in record[group].values()), "object hash")
    require(left["logs"]["kernel"] != right["logs"]["kernel"], "duplicate transcript")
    require(shared(left) == shared(right), "reproduction differs")
    print(len(MODULES), "modules, 74 queries,", len(left["ports"]), "LeanPort libraries,",
          len(left["evidence"]["libraries"]), "total per side")
    print("Recorded transcripts verified. Review alone does not run Rocq.")
    print("full_port_complete=false proof_acceptance=false")
    return left, right


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", nargs=2, type=Path, metavar=("LINKED_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build:
        build(*(p.resolve() for p in args.build))
    else:
        review()
