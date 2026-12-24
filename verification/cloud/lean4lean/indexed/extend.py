"""Compile additional Joint modules over a reviewed indexed tree.

Keep the parent archive separate. Only new modules have compiler
logs in the extension. The kernel checks every target recursively.
"""
import argparse
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

import check
from pair import HERE, require, review


def specification(base, pin, modules):
    data = check.inputs(base, pin, modules)
    data["driver"] = check.sha(Path(__file__))
    data["parent_driver"] = base["driver"]
    require(base["driver"] == check.sha(HERE / "check.py"), "parent driver")
    return data


def record(root):
    return root / "evidence" if (root / "evidence").is_dir() else root


def verify(root, base, pin, modules, expected=None):
    folder = record(root)
    if expected is not None:
        require(check.sha(folder / "result.json") == expected, "extension pin")
    data = check.load(folder)
    spec = specification(base, pin, modules)
    objects = dict(base["objects"])
    for (tag, argv, _), row in zip(check.plan(spec), data["commands"], strict=True):
        require(row["argv"] == argv and row["exit_code"] == 0, tag)
        raw = gzip.decompress((folder / (tag + ".log.gz")).read_bytes())
        require(sha256(raw).hexdigest() == row["sha256"], tag)
        result = check.validate(tag, raw.decode(), spec)
        if tag.startswith("compile-"):
            require(check.digest(row["object"]), tag)
            objects[argv[-1][:-2].replace("/", ".")] = row["object"]
        elif tag == "kernel":
            libraries, summary = result
            spec.update(kernel=row["sha256"], libraries=libraries, summary=summary)
    spec.update(objects=objects, commands=data["commands"], recursive_kernel_checked=True,
                proof_acceptance=False, full_port_complete=False)
    require(data == spec and data["proof_acceptance"] is False
            and data["full_port_complete"] is False and data["recursive_kernel_checked"] is True,
            "extension inventory")
    require((folder / "check.log").read_text() == check.totals(data), "summary")
    if folder != root:
        check.check_tree(root, data)
    return data


def stage(parent, root, base, spec):
    for name, digest in spec["sources"].items():
        dest = root / name
        dest.parent.mkdir(exist_ok=True)
        if name in base["sources"]:
            shutil.copyfile(parent / name, dest)
            # Reuse immutable objects. None of these paths is a compilation
            # target. A different filesystem only affects disk consumption.
            obj = dest.with_suffix(".vo")
            src = (parent / name).with_suffix(".vo")
            try:
                os.link(src, obj)
            except OSError:
                shutil.copyfile(src, obj)
            require(check.sha(obj) == base["objects"][name[:-2].replace("/", ".")], name)
        else:
            shutil.copyfile(HERE / dest.name, dest)
        require(check.sha(dest) == digest, name)


def build(parent, root, base, pin, modules):
    for var in ("ROCQPATH", "COQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"):
        require(not os.environ.get(var), var)
    check.check_tree(parent, base)
    data = specification(base, pin, modules)
    root.mkdir()
    folder = root / "evidence"
    folder.mkdir()
    stage(parent, root, base, data)
    commands = []
    objects = dict(base["objects"])
    for tag, argv, timeout in check.plan(data):
        start = time.monotonic()
        proc = subprocess.run(argv, cwd=root, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=timeout)
        elapsed = round(time.monotonic() - start, 3)
        raw = proc.stdout
        (folder / (tag + ".log.gz")).write_bytes(gzip.compress(raw, mtime=0))
        require(proc.returncode == 0, (tag, raw[-2000:].decode(errors="replace")))
        result = check.validate(tag, raw.decode(), data)
        row = dict(argv=argv, exit_code=0, sha256=sha256(raw).hexdigest(), seconds=elapsed)
        if tag.startswith("compile-"):
            key = argv[-1][:-2].replace("/", ".")
            require(key not in base["objects"], "duplicate compilation target")
            row["object"] = objects[key] = check.sha(root / (argv[-1] + "o"))
        elif tag == "kernel":
            (root / "kernel.log").write_bytes(raw)
            libraries, summary = result
        commands.append(row)
        print(tag, elapsed, flush=True)
    check.check_tree(parent, base)
    require(check.sha(record(parent) / "result.json") == pin, "parent changed")
    require(data == specification(base, pin, modules), "inputs changed")
    data.update(objects=objects, commands=commands, libraries=libraries, summary=summary,
                kernel=commands[-1]["sha256"], recursive_kernel_checked=True,
                proof_acceptance=False, full_port_complete=False)
    check.check_tree(root, data)
    (folder / "result.json").write_text(json.dumps(data, indent=2) + "\n")
    (folder / "check.log").write_text(check.totals(data))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("build", "review"))
    parser.add_argument("parent", type=Path)
    parser.add_argument("root", type=Path)
    parser.add_argument("modules", nargs="+")
    parser.add_argument("--lean-root", type=Path)
    args = parser.parse_args()
    if args.action == "build" and not args.lean_root:
        parser.error("build requires --lean-root")
    parent, root = args.parent.resolve(), args.root.resolve()
    pin = check.sha(record(parent) / "result.json")
    base = review(parent, args.lean_root, pin)
    if args.action == "build":
        build(parent, root, base, pin, args.modules)
    else:
        print("Review only. No proof compilation.")
    print(check.totals(verify(root, base, pin, args.modules)), end="")


if __name__ == "__main__":
    main()
