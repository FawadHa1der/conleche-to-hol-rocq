"""Verify both extension archives, including the bounded baseline, offline."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BOUNDED = HERE.parent / "bounded"
EVIDENCE = HERE.parents[1] / "evidence"
sys.path.insert(0, str(BOUNDED))
from replay import BASE, require, sha, verify_log


def check_extension(name, driver, additions):
    folder = EVIDENCE / ("lean4lean-" + name + "-v1")
    record = json.loads((folder / "result.json").read_bytes())
    base_file = EVIDENCE / "lean4lean-bounded-v1/result.json"
    base = json.loads(base_file.read_bytes())
    require(record["base_record"] == sha(base_file), "base record")
    require(record["version"] == base["version"], "prover")
    require(record["driver"] == sha(HERE / driver), "driver")
    rows = json.loads(BASE.read_bytes())["files"] + json.loads((BOUNDED / "inputs.json").read_bytes())
    sources = {row["namespace"] + "/" + Path(row["path"]).name: row["sha256"] for row in rows}
    queries = list(base["closed"])
    lines = []
    for mod in additions:
        path = HERE / (mod + ".v")
        sources["Joint/" + path.name] = sha(path)
        labels = re.findall(r"^Print Assumptions ([\w.]+)\.$", path.read_text(), re.M)
        require(labels, mod)
        queries.extend("Joint." + mod + "." + q for q in labels)
        lines.append(f"{mod} {sha(path)} {len(labels)} queries closed")
    require(sources == record["sources"], "source digests")
    require(queries == record["closed"] and len(set(queries)) == len(queries), "query list")
    targets = [n[:-2].replace("/", ".") for n in sources]
    objects = record["objects"]
    require(sorted(targets) == sorted(objects) and
            all(re.fullmatch(r"[0-9a-f]{64}", d) for d in objects.values()), "object inventory")
    kernel = gzip.decompress((folder / "kernel.log.gz").read_bytes())
    require(sha256(kernel).hexdigest() == record["kernel"], "kernel log")
    libs, summary = verify_log(kernel.decode(), targets, queries)
    require(libs == record["libraries"] and summary == record["summary"], "kernel summary")
    require(record["recursive_kernel_checked"] is True and
            record["full_port_complete"] is False and record["proof_acceptance"] is False, "flags")
    lines += [f"{len(targets)} project libraries, {len(libs)} including dependencies",
              f"{len(queries)} named queries across both runs"]
    lines.extend(line.rstrip() for line in summary.splitlines())
    lines.append("full_port_complete=false proof_acceptance=false")
    require(lines == (folder / "check.log").read_text().splitlines(), "run summary")
    print(name, len(targets), "project libraries,", len(queries), "named queries")
    return objects


if __name__ == "__main__":
    subprocess.run([sys.executable, "-B", BOUNDED / "review.py", *sys.argv[1:]], check=True)
    first = ["SelectorTheory", "Interpret", "Conservative"]
    old = check_extension("comparison", "check.py", first)
    new = check_extension("preservation", "replay_preservation.py",
                          first + ["SafeBeta", "Escape", "Preservation"])
    require(old.items() <= new.items(), "common object digests")
    print("Archive integrity only. full_port_complete=false proof_acceptance=false")
