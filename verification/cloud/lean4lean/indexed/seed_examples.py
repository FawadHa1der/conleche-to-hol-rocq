"""Check the generated finite examples independently of the generic theorems."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess

import layers
from pair import HERE, require


def run(cwd, *argv):
    result = subprocess.run(argv, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(result.returncode == 0, result.stdout[-1000:])
    return result.stdout


def probe(tree, folder):
    for var in ("ROCQPATH", "COQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"):
        require(not os.environ.get(var), var)
    base, pin = layers.pinned(tree, "linked")
    require(run(HERE, "rocq", "--version").decode().strip() == base["version"], "version")
    raw = run(HERE, "node", "seedcalls.mjs", "--emit")
    digest = sha256(raw).hexdigest()
    require(digest == "8142da49b6dd989f122a4062cf111c6de29d26a808bfb8fb7f4495a871f69c7b",
            "changed examples")
    names = re.findall(r"^Example (\w+) :", raw.decode(), re.M)
    require(len(names) == len(set(names)) == 179, "example inventory")
    folder.mkdir()
    (folder / "SeedCases.v").write_bytes(raw)
    (folder / "Queries.v").write_text("Require SeedCases.\n" + "".join(
        f"Print Assumptions SeedCases.{name}.\n" for name in names))
    flags = ["-Q", tree / "LeanPort", "LeanPort", "-Q", ".", ""]
    for source, count in [("SeedCases.v", 0), ("Queries.v", len(names))]:
        output = run(folder, "rocq", "compile", "-q", "-noglob", *flags, source)
        require(output == b"Closed under the global context\n" * count, output[-500:])
    log = run(folder, "rocq", "check", "-o", *flags, "SeedCases")
    (folder / "kernel.log").write_bytes(log)
    text = log.decode()
    require(text.count("Modules were successfully checked") == 1, "kernel completion")
    libraries = re.findall(r"^Checking library: (\S+)$", text, re.M)
    ports = [lib for lib in libraries if lib.startswith("LeanPort.")]
    require(ports and set(ports) <= base["objects"].keys(), "unrecognized dependency")
    require(not any(lib.startswith("Joint.") for lib in libraries), "unexpected Joint import")
    targets = re.findall(r"^  checking cst:SeedCases\.(\w+)$", text, re.M)
    require(all(targets.count(name) == 1 for name in names), "incomplete kernel replay")
    summary = text.split("CONTEXT SUMMARY")[-1].strip()
    for field in ("Axioms", "Constants/Inductives relying on type-in-type",
                  "Constants/Inductives relying on unsafe (co)fixpoints",
                  "Inductives whose positivity is assumed"):
        require("* " + field + ": <none>" in summary.splitlines(), field)
    print("Linked parent", pin)
    print("Generated", digest)
    print("Object", layers.check.sha(folder / "SeedCases.vo"))
    print(len(names), "closed examples,", len(ports), "LeanPort libraries,", len(libraries), "total")
    print("Kernel", sha256(log).hexdigest())
    print("\n".join(line.rstrip() for line in summary.splitlines()))
    print("full_port_complete=false proof_acceptance=false")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    probe(args.tree.resolve(), args.output.resolve())
