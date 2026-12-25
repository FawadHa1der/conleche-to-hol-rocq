"""Rebuild and recursively check Verdict over a verified Canopy pair."""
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
import canopy_pair
from canopy import build as parent
from live import build as live
from link.build import PINS, SHA
from pair import require

SERIES = {
    "Verdict": "Check Admission Conversion ConversionTyped Mask Diagonal Uniform".split(),
}
MODULES = [tag+"/"+name for tag, names in SERIES.items() for name in names]
TARGETS = [path.replace("/", ".") for path in MODULES]


def source(rel):
    tag, name = rel.split("/")
    return HERE.parent / tag.lower() / name


def inputs():
    sources = {"build.py": SHA(HERE / "build.py")}
    queries = {}
    for tag, names in SERIES.items():
        directory = HERE.parent / tag.lower()
        require(set(names) == {p.stem for p in directory.glob("*.v")}, tag + " inventory")
    for name in MODULES:
        p = source(name + ".v")
        sources[name+".v"] = SHA(p)
        src = p.read_text()
        labels = re.findall(r"^Print Assumptions (\w+)\.$", src, re.M)
        proofs = re.findall(r"^(?:Example|Lemma|Theorem|Corollary|Fact|Proposition) (\w+)", src, re.M)
        require(labels and labels == proofs and len(set(labels)) == len(labels), name + " proofs")
        queries[name] = [name.replace("/", ".") + "." + q for q in labels]
    return sources, queries


def parents(tree, front, bridge, calls, shared, root, depths, peeled, charges, cuts, lets, total, beta, relay, least, weave, chord, grove, canopy):
    pin, ancestors = parent.parents(tree, front, bridge, calls, shared, root, depths,
                                    peeled, charges, cuts, lets, total, beta, relay, least, weave, chord, grove)
    side = PINS.index(pin)
    require(SHA(canopy_pair.ARCHIVE) == canopy_pair.PIN, "canopy digest")
    row = json.loads(lzma.decompress(canopy_pair.ARCHIVE.read_bytes()))[side]
    canopy_pair.review(side, row, *ancestors)
    live.inventory(canopy, row)
    return pin, (*ancestors, row)


def validate(logs, base, head, data, calls, shared, history, budget, peeled, charges, cuts, lets, total, beta, relay, least, weave, chord, grove, canopy):
    sources, queries = inputs()
    require(set(logs) == set(MODULES + ["version", "kernel"]), "transcripts")
    require(logs["version"] == data["logs"]["version"], "version")
    for name in MODULES:
        require(logs[name] == "Closed under the global context\n"*len(queries[name]), name)
    text = logs["kernel"]
    require(text.count("Modules were successfully checked") == 1, "completion")
    libs = sorted(re.findall(r"^Checking library: (\S+)$", text, re.M))
    require(len(libs) == len(set(libs)), "duplicate library")
    require([x for x in libs if x.split(".")[0] in SERIES] == sorted(TARGETS), "targets")
    known, imports = set(base["libraries"]), dict(base["objects"])
    for tag, row in (("Front", head), ("Bridge", data), ("Count", calls), ("Count", shared),
                     ("Live", history), ("Depth", budget), ("Peel", peeled), ("Slots", charges),
                     ("Forty", cuts), ("Zeta", lets), ("Total", total), ("Beta", beta)):
        known.update(row["evidence"]["libraries"])
        for mod, digest in row["objects"].items():
            key = tag + "." + mod
            require(imports.setdefault(key, digest) == digest, key)
    for row in (relay, least, weave, chord, grove, canopy):
        known.update(row["evidence"]["libraries"])
        for mod, digest in row["objects"].items():
            key = mod.replace("/", ".")
            require(imports.setdefault(key, digest) == digest, key)
    require(set(libs) <= known | set(TARGETS), "imports")
    for name in ("LeanPort.Checker", "LeanPort.Declarations", "Joint.ArrowMachine",
                 "Joint.SparseSpectrum", "Joint.PrefixMatchBridge", "Least.Compute", "Least.DoubleRun",
                 "Joint.BottomProgram", "Joint.Scott", "Joint.Escape", "Weave.PairCert",
                 "Chord.Action", "Grove.SelectorLocal", "Grove.Transaction", "Grove.Safe",
                 "Canopy.PairModel", "Canopy.Classifier", "Joint.BottomEntry", "Joint.BottomCompare"):
        require(name in libs, name)
    checked = Counter(re.findall(r"^  checking cst:(Verdict\.\S+)$", text, re.M))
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
    return dict(**parent.ancestry(side), canopy=canopy_pair.PIN)


def build(tree, front, bridge, calls, shared, root, depths, peeled, charges, cuts, lets, total, beta, relay, least, weave, chord, grove, canopy, folder):
    for var in ("ROCQPATH", "COQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"):
        require(not os.environ.get(var), var)
    sources, queries = inputs()
    print(sum(map(len, queries.values())), "expected queries")
    roots = tree, front, bridge, calls, shared, root, depths, peeled, charges, cuts, lets, total, beta, relay, least, weave, chord, grove, canopy
    pin, ancestors = parents(*roots)
    folder.mkdir()
    local = folder
    flags = ["-Q", str(tree / "LeanPort"), "LeanPort", "-Q", str(tree / "Joint"), "Joint",
             "-Q", str(front), "Front", "-Q", str(bridge), "Bridge",
             "-Q", str(root / "Count"), "Count", "-Q", str(root / "Live"), "Live",
             "-Q", str(depths), "Depth", "-Q", str(peeled), "Peel",
             "-Q", str(charges), "Slots", "-Q", str(cuts), "Forty", "-Q", str(lets), "Zeta",
             "-Q", str(total), "Total", "-Q", str(beta), "Beta",
             "-Q", str(relay / "Relay"), "Relay", "-Q", str(relay / "BinaryCost"), "BinaryCost",
             "-Q", str(least / "Least"), "Least", "-Q", str(weave / "Weave"), "Weave",
             "-Q", str(chord / "Chord"), "Chord", "-Q", str(grove / "Grove"), "Grove",
             "-Q", str(canopy / "Canopy"), "Canopy"]
    for tag in SERIES:
        (folder / tag).mkdir()
        flags.extend(["-Q", tag, tag])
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
        shutil.copyfile(source(src), local / src)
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
    for key in ("namedmixed", "front", "bridge", "calls", "shared", "live_root", "depth", "peel", "slots", "forty", "zeta",
                "total", "beta", "relay", "least", "weave", "chord", "grove", "canopy", "fresh_directory"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    build(*(p.resolve() for p in vars(args).values()))
