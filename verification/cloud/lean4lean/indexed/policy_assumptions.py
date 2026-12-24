"""Re-query every theorem in the four new sets, including helper lemmas."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

import extend
import policy_pair
from pair import HERE, require


# Omit earlier modules recompiled in these sets. None of their named
# reports are counted as new results.
FIRST = {"policy": "PolicyCore", "ridge": "RidgeGate",
         "linked": "LinkedDelta", "signal": "HeightPair"}
COUNTS = {"policy": 69, "ridge": 128, "linked": 22, "signal": 36}


def probe(series, tree):
    manifest = extend.record(tree) / "result.json"
    require(extend.check.sha(manifest) in policy_pair.PINS[series], "record pin")
    data = json.loads(manifest.read_bytes())
    extend.check.check_tree(tree, data)
    require(data["modules"] == policy_pair.MODULES[series], "module list")
    modules = data["modules"][data["modules"].index(FIRST[series]):]
    names = []
    for module in modules:
        src = HERE / (module + ".v")
        require(extend.check.sha(src) == data["sources"]["Joint/" + src.name], module)
        names.extend(f"{module}.{name}" for name in re.findall(
            r"^(?:Theorem|Lemma|Corollary) ([\w']+)", src.read_text(), re.M))
    require(len(names) == len(set(names)) == COUNTS[series], "theorem inventory")
    printed = {query.removeprefix("Joint.") for query in data["closed"]}
    extra = sorted(set(names) - printed)
    source = "From Joint Require " + " ".join(modules) + ".\n"
    source += "".join(f"Print Assumptions {name}.\n" for name in names)
    with tempfile.TemporaryDirectory() as folder:
        (Path(folder) / "Audit.v").write_text(source)
        out = subprocess.run(
            ["rocq", "compile", "-q", "-noglob", "-Q", tree / "LeanPort", "LeanPort",
             "-Q", tree / "Joint", "Joint", "Audit.v"],
            cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(out.returncode == 0, out.stdout[-1000:])
    require(out.stdout == b"Closed under the global context\n" * len(names),
            ("assumptions", out.stdout[-500:]))
    print(series, len(names), "closed", "extra", extra)
    print("source", sha256(source.encode()).hexdigest(), "output", sha256(out.stdout).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("series", choices=FIRST)
    parser.add_argument("tree", type=Path)
    args = parser.parse_args()
    probe(args.series, args.tree.resolve())
