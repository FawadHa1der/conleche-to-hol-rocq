"""Full Count replay with the Rocq VM enabled for conversion in the finite searches."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from count import build as prices, pure
import bridge_pair
from link.build import SHA
from pair import require


def run(series, folder, trees, compiled=None):
    for var in ("ROCQPATH", "COQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"):
        require(not os.environ.get(var), var)
    flags = []
    row = {}
    if series == "pure":
        require(not trees, "pure has no external project libraries")
        suite = pure
        base = ()
    else:
        suite = prices
        tree, front, root = trees
        pin, *base = prices.parents(tree, front, root)
        row.update(parent=pin, bridge=bridge_pair.PIN)
        flags = ["-Q", str(tree / "LeanPort"), "LeanPort", "-Q", str(tree / "Joint"), "Joint",
                 "-Q", str(front), "Front", "-Q", str(root), "Bridge"]
    flags.extend(["-Q", ".", "Count"])
    folder.mkdir()
    sources, _ = suite.inputs()
    driver = SHA(HERE / "replay.py")
    logs = {}
    objects = {}

    def execute(key, *args):
        print(key, flush=True)
        log = folder / (key + ".log")
        with log.open("wb") as out:
            result = subprocess.run(args, cwd=folder, stdout=out, stderr=subprocess.STDOUT,
                                    timeout=3600)
        require(result.returncode == 0, log.read_bytes()[-1000:])
        logs[key] = log.read_text()

    execute("version", "rocq", "--version")
    if compiled:
        require((compiled / "version.log").read_text() == logs["version"], "compiler version")
    for name in suite.MODULES:
        src = name + ".v"
        shutil.copyfile((compiled or HERE) / src, folder / src)
        require(SHA(folder / src) == sources[src], src)
        if compiled:
            # Resume the original pair at the checker stage, keeping
            # both earlier raw logs and all compiled objects intact.
            for ext in (".vo", ".log"):
                shutil.copyfile(compiled / (name + ext), folder / (name + ext))
            logs[name] = (folder / (name + ".log")).read_text()
        else:
            execute(name, "rocq", "compile", "-q", "-noglob", *flags, src)
        objects[name] = SHA(folder / (name + ".vo"))
    execute("kernel", "rocq", "check", "-o", "-bytecode-compiler", "yes", *flags, *suite.TARGETS)
    evidence = suite.validate(logs, *base)
    require(driver == SHA(HERE / "replay.py") and sources == evidence["sources"], "inputs")
    if trees:
        require(prices.parents(*trees)[0] == pin, "parents")
    row.update(replay=driver, bytecode_compiler=True, objects=objects, logs=logs, evidence=evidence)
    (folder / "record.json").write_text(json.dumps(row, sort_keys=True))
    print("Recursive replay passed", len(evidence["libraries"]), "libraries")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("series", choices=("prices", "pure"))
    parser.add_argument("fresh_directory", type=Path)
    parser.add_argument("--trees", type=Path, nargs=3)
    parser.add_argument("--compiled", type=Path)
    args = parser.parse_args()
    run(args.series, args.fresh_directory.resolve(), [p.resolve() for p in args.trees or []],
        args.compiled.resolve() if args.compiled else None)
