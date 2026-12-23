"""Check the comparison extension against a completed bounded/replay.py build."""
import gzip
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "bounded"))
from replay import BASE, BASE_HASH, FLAGS, require, sha, verify_log


def main(base, build):
    build.mkdir()
    src = HERE.parent / "bounded"
    record = json.loads((base / "result.json").read_bytes())
    require(sha(BASE) == BASE_HASH == record["base_sha256"], "spectrum inputs")
    require(sha(src / "replay.py") == record["driver_sha256"], "base driver")
    require(sha(src / "inputs.json") == record["inputs_sha256"], "base inputs")
    require(record["recursive_kernel_checked"] is True, "incomplete baseline")
    targets = []
    hashes = {}
    objects = {}
    queries = []
    baseline = json.loads(BASE.read_bytes())
    for row in baseline["files"] + json.loads((src / "inputs.json").read_bytes()):
        ns = row["namespace"]
        name = Path(row["path"]).stem
        target = ns + "." + name
        targets.append(target)
        if ns == "Joint":
            labels = row.get("queries") or baseline["assumptions"][name]
            queries.extend(target + "." + label for label in labels)
        original = base / ns / (name + ".v")
        require(sha(original) == row["sha256"], name)
        dest = build / ns
        dest.mkdir(exist_ok=True)
        for p in (original, original.with_suffix(".vo")):
            hashes[dest / p.name] = sha(p)
            shutil.copyfile(p, dest / p.name)
        objects[target] = hashes[dest / (name + ".vo")]
    require(sorted(targets) == sorted(record["targets"]), "base modules")
    require(sorted(queries) == sorted(record["closed"]), "base queries")
    require(subprocess.check_output(["rocq", "--version"], text=True).strip() ==
            record["version"], "prover version")
    for name in ("SelectorTheory", "Interpret", "Conservative", "SafeBeta", "Escape", "Preservation"):
        target = "Joint." + name
        p = HERE / (name + ".v")
        dest = build / "Joint" / p.name
        hashes[dest] = sha(p)
        shutil.copyfile(p, dest)
        text = subprocess.check_output(["rocq", "compile", "-q", *FLAGS, "Joint/" + p.name],
                                       cwd=build, text=True, stderr=subprocess.STDOUT, timeout=300)
        labels = re.findall(r"^Print Assumptions ([\w.]+)\.$", p.read_text(), re.M)
        require(labels and text.splitlines() == ["Closed under the global context"] * len(labels),
                (name, text))
        print(name, sha(p), len(labels), "queries closed", flush=True)
        queries.extend(target + "." + label for label in labels)
        targets.append(target)
        vo = dest.with_suffix(".vo")
        hashes[vo] = sha(vo)
        objects[target] = hashes[vo]
    with (build / "kernel.log").open("xb") as f:
        subprocess.run(["rocq", "check", "-o", *FLAGS, *targets], cwd=build, check=True,
                       stdout=f, stderr=subprocess.STDOUT, timeout=3600)
    libraries, summary = verify_log((build / "kernel.log").read_text(), targets, queries)
    for p, digest in hashes.items():
        require(sha(p) == digest, p)
    result = dict(version=record["version"], driver=sha(Path(__file__)),
                  base_record=sha(base / "result.json"), libraries=libraries, objects=objects,
                  sources={str(p.relative_to(build)): v for p, v in hashes.items() if p.suffix == ".v"},
                  closed=queries, kernel=sha(build / "kernel.log"), summary=summary,
                  recursive_kernel_checked=True, proof_acceptance=False, full_port_complete=False)
    (build / "kernel.log.gz").write_bytes(gzip.compress((build / "kernel.log").read_bytes(), mtime=0))
    (build / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(len(targets), "project libraries,", len(libraries), "including dependencies")
    print(len(queries), "named queries across both runs")
    print(summary)
    print("full_port_complete=false proof_acceptance=false")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: replay_preservation.py COMPLETED_BOUNDED_BUILD NEW_BUILD")
    main(*(Path(p).resolve() for p in sys.argv[1:]))
