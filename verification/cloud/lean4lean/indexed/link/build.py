"""Recompile the correspondence layer and recursively replay its entire import closure."""
import argparse
import json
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
from pair import require

MODULES = ("Agreement RankPaths Chronology Admitted CostTable Release Observe "
           "Bare BareCases Alarm Fast Stable Interface Storage Double Rigid").split()
TARGETS = ["Bridge." + mod for mod in MODULES]
PINS = many_pair.PINS["namedmixed"][1:]
FRONT = "fc1a2318f59396696d252e6331dd375126134168563f5ca4ed273ae03a6408b4"
SHA = layers.check.sha


def inputs():
    hashes = {"build.py": SHA(HERE / "build.py")}
    queries = {}
    for mod in MODULES:
        src = HERE / (mod + ".v")
        hashes[src.name] = SHA(src)
        code = src.read_text()
        labels = re.findall(r"^Print Assumptions (\w+)\.$", code, re.M)
        proofs = re.findall(r"^(?:Theorem|Example|Lemma|Corollary|Fact|Proposition) (\w+)", code, re.M)
        require(labels and labels == proofs and len(set(labels)) == len(labels), mod)
        queries[mod] = ["Bridge." + mod + "." + x for x in labels]
    return hashes, queries


def parents(tree, front):
    pin = SHA(tree / "evidence" / "result.json")
    i = PINS.index(pin)
    base = layers.check.load(tree / "evidence")
    require(base["modules"] == many_pair.MODULES["namedmixed"], "parent inventory")
    layers.check.check_tree(tree, base)
    require(SHA(head.ARCHIVE) == FRONT, "head archive")
    direct = head.review()[i]
    files = {m + ".v": direct["evidence"]["sources"][m + ".v"] for m in head.MODULES}
    files.update({m + ".vo": v for m, v in direct["objects"].items()})
    actual = {str(p.relative_to(front)) for p in front.rglob("*") if p.suffix in (".v", ".vo")}
    require(actual == files.keys(), "head files")
    for key, digest in files.items():
        require(not (front / key).is_symlink() and SHA(front / key) == digest, key)
    for name, digest in direct["ports"].items():
        require(base["objects"][name] == digest, name)
    return pin, base, direct


def validate(logs, base, direct):
    sources, queries = inputs()
    require(set(logs) == set(MODULES + ["version", "kernel"]), "transcripts")
    require(logs["version"].strip() == base["version"] == direct["evidence"]["version"].strip(),
            "version")
    for mod in MODULES:
        require(logs[mod] == "Closed under the global context\n" * len(queries[mod]), mod)
    text = logs["kernel"]
    require(text.count("Modules were successfully checked") == 1, "completion")
    libs = sorted(re.findall(r"^Checking library: (\S+)$", text, re.M))
    require(len(libs) == len(set(libs)), "duplicate library")
    require([n for n in libs if n.startswith("Bridge.")] == sorted(TARGETS), "targets")
    dependencies = dict(base["objects"])
    dependencies.update({"Front." + m: h for m, h in direct["objects"].items()})
    known = set(base["libraries"]) | set(direct["evidence"]["libraries"]) | set(TARGETS)
    require(set(libs) <= known, "unknown library")
    for name in ("LeanPort.Checker", "LeanPort.Declarations", "Front.HeadDecision",
                 "Joint.MixedProbe", "Joint.MixedCases"):
        require(name in libs, name)
    checked = re.findall(r"^  checking cst:(Bridge\.\S+)$", text, re.M)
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
                dependencies={x: dependencies[x] for x in libs if x in dependencies},
                libraries=libs, summary=summary, recursive_kernel_checked=True,
                full_port_complete=False, proof_acceptance=False)


def build(tree, front, folder):
    for var in ("ROCQPATH", "COQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"):
        require(not os.environ.get(var), var)
    pin, base, direct = parents(tree, front)
    sources, queries = inputs()
    print("Closed queries expected", sum(map(len, queries.values())))
    folder.mkdir()
    logs = {}
    flags = ["-Q", str(tree / "LeanPort"), "LeanPort", "-Q", str(tree / "Joint"), "Joint",
             "-Q", str(front), "Front", "-Q", ".", "Bridge"]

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
    evidence = validate(logs, base, direct)
    require(sources == evidence["sources"], "changed inputs")
    require(pin == parents(tree, front)[0], "changed parents")
    result = dict(parent=pin, front=FRONT, objects=objects, evidence=evidence, logs=logs)
    (folder / "record.json").write_text(json.dumps(result, sort_keys=True))
    print("Recursive replay passed", len(evidence["libraries"]), "libraries")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("namedmixed_tree", "front_tree", "fresh_directory"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    build(*(p.resolve() for p in vars(args).values()))
