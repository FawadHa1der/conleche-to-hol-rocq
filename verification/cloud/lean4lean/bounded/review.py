"""Check the archived logs and their association with the source files, offline."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import zipfile

from replay import BASE, BASE_HASH, FLAGS, HERE, ROOT, require, sha, verify_log


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--lean-root", type=Path)
    args = ap.parse_args()
    folder = HERE.parents[1] / "evidence/lean4lean-bounded-v1"
    result = json.loads((folder / "result.json").read_bytes())
    manifest = HERE / "inputs.json"
    require(sha(manifest) == result["inputs_sha256"], "inputs")
    require(sha(HERE / "replay.py") == result["driver_sha256"], "driver")
    require(sha(BASE) == BASE_HASH == result["base_sha256"], "spectrum")
    base = json.loads(BASE.read_bytes())
    extra = json.loads(manifest.read_bytes())
    queries = base["assumptions"].copy()
    names = []
    for row in base["files"] + extra:
        ns = row["namespace"]
        path = Path(row["path"])
        names.append(ns + "/" + path.name)
        if row in extra:
            queries[path.stem] = row["queries"]
        root = args.lean_root if ns == "LeanPort" else ROOT
        if root:
            require(sha(root / path) == row["sha256"], path)
    closed = ["Joint." + mod + "." + q for mod, qs in queries.items() for q in qs]
    require(closed == result["closed"] and len(set(closed)) == len(closed), "queries")
    with zipfile.ZipFile(folder / "logs.zip") as logs:
        commands = iter(result["commands"])
        expected_files = []

        def read(tag, argv):
            entry = next(commands)
            filename = tag + ".log"
            expected_files.append(filename)
            data = logs.read(filename)
            require(entry["argv"] == argv and entry["sha256"] == sha256(data).hexdigest(), tag)
            return data.decode()

        require(read("version", ["--version"]).strip() == result["version"], "version")
        order = read("dep", ["dep", *FLAGS, "-sort", *names]).split()
        require(sorted(order) == sorted(names), "order")
        warnings = []
        for name in order:
            stem = Path(name).stem
            text = read(stem, ["compile", "-q", *FLAGS, name])
            if "Warning:" in text:
                warnings.append(stem)
            if name.startswith("Joint/"):
                require(text.splitlines().count("Closed under the global context") ==
                        len(queries[stem]) and "Axioms:" not in text, name)
        targets = [n[:-2].replace("/", ".") for n in order]
        require(result["targets"] == targets, "targets")
        log = read("kernel", ["check", "-o", *FLAGS, *targets])
        libraries, summary = verify_log(log, targets, closed)
        require(libraries == result["libraries"] and summary == result["summary"], "kernel summary")
        require(sorted(expected_files) == sorted(logs.namelist()), "logs")
        require(next(commands, None) is None, "extra command")
    require(result["recursive_kernel_checked"] is True and
            result["full_port_complete"] is False and result["proof_acceptance"] is False, "flags")
    print(result["version"])
    print(len(targets), "project libraries,", len(libraries), "including dependencies")
    print(len(closed), "named Joint queries closed in the archived run")
    print("Warnings in", ", ".join(warnings))
    print("External LeanPort sources", "checked" if args.lean_root else "not supplied")
    print(summary)
    print("Archive integrity only. full_port_complete=false proof_acceptance=false")


if __name__ == "__main__":
    main()
