"""Replay the rank-one separation from sources in an unused directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BASE = HERE.parent / "dependent/spectrum/pins.json"
BASE_HASH = "e010ad2a248eb0bb2b80209bd556da42ae8a2fa341ec584e988bfac1cf0c9d8c"
FLAGS = ["-Q", "LeanPort", "LeanPort", "-Q", "Joint", "Joint"]


def require(ok, info):
    if not ok:
        raise RuntimeError(str(info))


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def verify_log(text, targets, closed):
    require(text.count("Modules were successfully checked") == 1, "kernel completion")
    libraries = re.findall(r"^Checking library: (\S+)$", text, re.M)
    actual = sorted(t for t in libraries if t.startswith(("Joint.", "LeanPort.")))
    require(actual == sorted(targets), "kernel library set")
    checked = re.findall(r"^  checking cst:(Joint\.\S+)$", text, re.M)
    for q in closed:
        require(checked.count(q) == 1, q)
    summary = text.split("CONTEXT SUMMARY")[-1].strip()
    for field in ("Axioms", "Constants/Inductives relying on type-in-type",
                  "Constants/Inductives relying on unsafe (co)fixpoints",
                  "Inductives whose positivity is assumed"):
        require("* " + field + ": <none>" in summary.splitlines(), field)
    return libraries, summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_root", type=Path)
    parser.add_argument("build", type=Path)
    args = parser.parse_args()
    build = args.build.resolve()
    build.mkdir()
    for var in ("ROCQPATH", "COQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"):
        require(not os.environ.get(var), var)
    require(sha(BASE) == BASE_HASH, BASE)
    base = json.loads(BASE.read_bytes())
    manifest = HERE / "inputs.json"
    extra = json.loads(manifest.read_bytes())
    files = base["files"] + extra
    queries = base["assumptions"].copy()
    originals = {p: sha(p) for p in (BASE, manifest, Path(__file__))}
    names = []
    for row in files:
        ns = row["namespace"]
        src = (args.lean_root if ns == "LeanPort" else ROOT) / row["path"]
        name = ns + "/" + src.name
        require(sha(src) == row["sha256"], src)
        dest = build / name
        dest.parent.mkdir(exist_ok=True)
        with dest.open("xb") as f:
            f.write(src.read_bytes())
        originals[src] = originals[dest] = row["sha256"]
        names.append(name)
        if row in extra:
            printed = re.findall(r"^Print Assumptions (\w+)\.$", src.read_text(), re.M)
            require(printed and printed == row["queries"], src)
            queries[src.stem] = printed
    require(set(queries) == {Path(n).stem for n in names if n.startswith("Joint/")}, "queries")
    closed = ["Joint." + mod + "." + q for mod, qs in queries.items() for q in qs]
    require(len(set(closed)) == len(closed), "duplicate query")
    records = []

    def run(tag, argv, timeout):
        start = time.monotonic()
        log = build / (tag + ".log")
        with log.open("xb") as out:
            proc = subprocess.run(["rocq", *argv], cwd=build, stdout=out,
                                  stderr=subprocess.STDOUT, timeout=timeout)
        text = log.read_text()
        require(proc.returncode == 0, (tag, text[-1600:]))
        records.append(dict(argv=argv, sha256=sha(log), seconds=round(time.monotonic()-start, 3)))
        print(tag, records[-1]["seconds"], flush=True)
        return text

    version = run("version", ["--version"], 60)
    order = run("dep", ["dep", *FLAGS, "-sort", *names], 120).split()
    require(sorted(order) == sorted(names), "dependency plan")
    objects = {}
    for name in order:
        src = Path(name)
        text = run(src.stem, ["compile", "-q", *FLAGS, name], 300)
        if name.startswith("Joint/"):
            lines = text.splitlines()
            require(lines.count("Closed under the global context") == len(queries[src.stem]), name)
            require("Axioms:" not in text, name)
        vo = build / src.with_suffix(".vo")
        objects[vo] = sha(vo)
    targets = [n[:-2].replace("/", ".") for n in order]
    text = run("kernel", ["check", "-o", *FLAGS, *targets], 3600)
    libraries, summary = verify_log(text, targets, closed)
    require(set(build.rglob("*.vo")) == set(objects), "object set")
    for p, expected in {**originals, **objects}.items():
        require(sha(p) == expected, p)
    result = dict(version=version.strip(), driver_sha256=sha(Path(__file__)),
                  inputs_sha256=sha(manifest), base_sha256=BASE_HASH,
                  libraries=libraries, targets=targets, closed=closed,
                  commands=records, summary=summary, recursive_kernel_checked=True,
                  full_port_complete=False, proof_acceptance=False)
    (build / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(len(targets), "project modules,", len(closed), "closed queries")
    print(summary)


if __name__ == "__main__":
    main()
