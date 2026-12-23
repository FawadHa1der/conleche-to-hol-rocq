"""Compile Joint modules in argument order and recursively check all libraries."""
import argparse
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

from review import HERE, PIN, baseline, inputs, plan, require, sha, totals, validate


def check(base_dir, build, modules, lean_root):
    for var in ("ROCQPATH", "COQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"):
        require(not os.environ.get(var), var)
    build.mkdir()
    out = build / "evidence"
    out.mkdir()
    base_hash = sha(base_dir / "result.json")
    base = baseline(base_dir, lean_root)
    data = inputs(base, base_hash, modules)
    if base_hash != PIN:
        (out / "baseline").mkdir()
        for name in ("result.json", "kernel.log.gz"):
            shutil.copyfile(base_dir / name, out / "baseline" / name)
    hashes = {base_dir / "result.json": base_hash, base_dir / "kernel.log": base["kernel"]}
    require(sha(base_dir / "kernel.log") == base["kernel"], "baseline kernel")
    objects = base["objects"].copy()

    def copy(src, key, expected):
        require(not src.is_symlink() and sha(src) == expected, src)
        dest = build / key
        dest.parent.mkdir(exist_ok=True)
        require(not dest.exists(), dest)
        shutil.copyfile(src, dest)
        require(sha(dest) == expected, dest)
        hashes[src] = hashes[dest] = expected

    for key, digest in base["sources"].items():
        copy(base_dir / key, key, digest)
        target = key[:-2].replace("/", ".")
        copy(base_dir / (key + "o"), key + "o", objects[target])

    commands = []
    for tag, argv, timeout in plan(data):
        if tag.startswith("compile-"):
            key = argv[-1]
            copy(HERE / Path(key).name, key, data["sources"][key])
        log = build / (tag + ".log")
        start = time.monotonic()
        with log.open("xb") as f:
            proc = subprocess.run(argv, cwd=build, stdout=f, stderr=subprocess.STDOUT,
                                  timeout=timeout)
        elapsed = round(time.monotonic() - start, 3)
        raw = log.read_bytes()
        require(proc.returncode == 0, (tag, raw[-2000:].decode(errors="replace")))
        result = validate(tag, raw.decode(), data)
        commands.append(dict(argv=argv, exit_code=proc.returncode, sha256=sha(log), seconds=elapsed))
        (out / (tag + ".log.gz")).write_bytes(gzip.compress(raw, mtime=0))
        if tag.startswith("compile-"):
            vo = build / (argv[-1] + "o")
            hashes[vo] = objects["Joint." + vo.stem] = sha(vo)
        elif tag == "kernel":
            libraries, summary = result
        print(tag, elapsed, flush=True)

    for suffix in (".v", ".vo"):
        require(set(build.rglob("*" + suffix)) ==
                {p for p in hashes if p.parent.parent == build and p.suffix == suffix},
                "unexpected files " + suffix)
    for p, digest in hashes.items():
        require(sha(p) == digest, p)
    require(data == inputs(base, base_hash, modules), "inputs changed")
    data.update(commands=commands, libraries=libraries, summary=summary, objects=objects,
                kernel=commands[-1]["sha256"], recursive_kernel_checked=True,
                full_port_complete=False, proof_acceptance=False)
    (out / "result.json").write_text(json.dumps(data, indent=2) + "\n")
    (out / "check.log").write_text(totals(data))
    print(totals(data), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("preservation", type=Path)
    parser.add_argument("build", type=Path)
    parser.add_argument("modules", nargs="+", metavar="MODULE")
    parser.add_argument("--lean-root", type=Path)
    args = parser.parse_args()
    check(args.preservation.resolve(), args.build.resolve(), args.modules, args.lean_root)
