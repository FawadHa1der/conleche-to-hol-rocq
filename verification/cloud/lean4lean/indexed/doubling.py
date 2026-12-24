"""Replay the composition experiment over pinned LeanPort objects alone."""
import argparse
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

import layers
from pair import HERE, require
from review import verify_log

SOURCE = HERE / "doubling" / "Doubling.v"
FLAGS = ["-Q", "LeanPort", "LeanPort", "-Q", "Joint", "Joint"]
COMPILE = ["rocq", "compile", "-q", "-noglob", *FLAGS, "Joint/Doubling.v"]
KERNEL = ["rocq", "check", "-o", *FLAGS, "Joint.Doubling"]


def inspect(base, pin, obj, transcript, kernel):
    source = SOURCE.read_text()
    names = re.findall(r"^(?:Lemma|Theorem) (\w+)", source, re.M)
    require(names == re.findall(r"^Print Assumptions (\w+)\.$", source, re.M)
            and len(names) == len(set(names)) == 16, "assumption inventory")
    require(transcript == b"Closed under the global context\n" * len(names), "queries")
    text = kernel.decode()
    ports = re.findall(r"^Checking library: (LeanPort\.\S+)$", text, re.M)
    require(len(ports) == len(set(ports)) == 9, "LeanPort imports")
    queries = [f"Joint.Doubling.{n}" for n in names]
    libraries, summary = verify_log(text, ports + ["Joint.Doubling"], queries)
    require(layers.check.digest(obj), "object")
    return dict(parent=pin, version=base["version"], source=layers.check.sha(SOURCE),
                driver=layers.check.sha(Path(__file__)), reviewer=base["reviewer"],
                compile=COMPILE, check=KERNEL, compile_sha256=sha256(transcript).hexdigest(),
                object=obj, imports={k: base["objects"][k] for k in ports},
                kernel=sha256(kernel).hexdigest(), libraries=libraries, summary=summary,
                closed=queries, recursive_kernel_checked=True,
                proof_acceptance=False, full_port_complete=False)


def build(tree, path):
    for var in ("ROCQPATH", "COQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"):
        require(not os.environ.get(var), var)
    base, pin = layers.pinned(tree, "linked")
    path.mkdir()
    (path / "Joint").mkdir()
    (path / "LeanPort").mkdir()
    for key, digest in base["objects"].items():
        if key.startswith("LeanPort."):
            name = key.replace(".", "/") + ".vo"
            shutil.copyfile(tree / name, path / name)
            require(layers.check.sha(path / name) == digest, name)
    shutil.copyfile(SOURCE, path / "Joint/Doubling.v")
    require(layers.check.sha(path / "Joint/Doubling.v") == layers.check.sha(SOURCE), "source")

    def run(argv):
        proc = subprocess.run(argv, cwd=path, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(proc.returncode == 0, proc.stdout[-1000:])
        return proc.stdout

    require(run(["rocq", "--version"]).decode().strip() == base["version"], "version")
    transcript = run(COMPILE)
    kernel = run(KERNEL)
    data = inspect(base, pin, layers.check.sha(path / "Joint/Doubling.vo"), transcript, kernel)
    folder = path / "evidence"
    folder.mkdir()
    (folder / "compile.log.gz").write_bytes(gzip.compress(transcript, mtime=0))
    (folder / "kernel.log.gz").write_bytes(gzip.compress(kernel, mtime=0))
    (folder / "result.json").write_text(json.dumps(data, indent=2) + "\n")
    print(layers.check.sha(folder / "result.json"), data["object"], len(data["libraries"]))


def review(folder, base, pin, expected):
    require(layers.check.sha(folder / "result.json") == expected, "doubling digest")
    data = layers.check.load(folder)
    transcript = gzip.decompress((folder / "compile.log.gz").read_bytes())
    kernel = gzip.decompress((folder / "kernel.log.gz").read_bytes())
    require(data == inspect(base, pin, data["object"], transcript, kernel), "doubling replay")
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parent", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    build(args.parent.resolve(), args.output.resolve())
