"""Build or review an ordered list of Joint modules over the pinned admission replay."""
import argparse
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
REFERENCE = HERE.parents[1] / "evidence/lean4lean-admission-v1"
PIN = "dbc226e92f9786074dea5dd6f1e53eb083ae6615e3c9acb5db15b808329a7a46"
ADMISSION = HERE.parent / "admission/check.py"
SAFETY = HERE.parent / "safety/review.py"
sys.path.insert(0, str(SAFETY.parent))
from review import digest, plan, require, sha, totals, validate


def load(folder):
    return json.loads((folder / "result.json").read_bytes())


def baseline(folder, lean_root):
    require(sha(REFERENCE / "result.json") == PIN, "admission pin")
    expected = load(REFERENCE)
    require(sha(ADMISSION) == expected["driver"], "admission driver")
    # Use the frozen reviewer in a separate process so its imports cannot
    # resolve to this script, which has the same basename.
    cmd = [sys.executable, "-B", ADMISSION, "review", folder]
    if lean_root:
        cmd.extend(["--lean-root", lean_root])
    subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL)
    base = load(folder)
    # A fresh admission replay may have different paths, timings and
    # kernel log digests. All compiled inputs must still match exactly.
    for key in expected.keys() - {"commands", "base_record", "kernel"}:
        require(base[key] == expected[key], "admission " + key)
    return base


def inputs(base, parent, modules):
    sources = dict(base["sources"])
    queries = list(base["closed"])
    require(isinstance(modules, list) and modules, "missing modules")
    for mod in modules:
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", mod), mod)
        path = HERE / (mod + ".v")
        key = "Joint/" + path.name
        require(key not in sources and not path.is_symlink(), key)
        raw = path.read_bytes()
        sources[key] = sha256(raw).hexdigest()
        text = raw.decode()
        names = re.findall(r"^Print Assumptions ([\w.]+)\.$", text, re.M)
        require(names and len(names) == len(re.findall(r"\bPrint\s+Assumptions\b", text)),
                f"{mod}: expected one Print Assumptions per line")
        queries.extend(f"Joint.{mod}.{name}" for name in names)
    require(len(set(queries)) == len(queries), "duplicate query")
    return dict(driver=sha(Path(__file__)), reviewer=sha(SAFETY), admission_pin=PIN,
                base_record=parent, modules=modules, version=base["version"],
                sources=sources, closed=queries, targets=[s[:-2].replace("/", ".") for s in sources])


def check_tree(root, data):
    paths = dict(data["sources"])
    paths.update({name.replace(".", "/") + ".vo": h for name, h in data["objects"].items()})
    actual = {str(p.relative_to(root)) for p in root.rglob("*") if p.suffix in (".v", ".vo")}
    require(actual == paths.keys(), "unexpected or missing source or object")
    for name, expected in paths.items():
        p = root / name
        require(not p.is_symlink() and sha(p) == expected, p)
    require(sha(root / "kernel.log") == data["kernel"], "kernel log")


def build(args):
    for var in ("ROCQPATH", "COQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"):
        require(not os.environ.get(var), var)
    source = args.admission.resolve()
    folder = source / "evidence"
    parent = sha(folder / "result.json")
    base = baseline(folder, args.lean_root)
    check_tree(source, base)
    data = inputs(base, parent, args.modules)
    root = args.build.resolve()
    root.mkdir()
    out = root / "evidence"
    out.mkdir()
    if parent != PIN:
        shutil.copytree(folder, out / "baseline")
    objects = dict(base["objects"])
    for name, expected in data["sources"].items():
        src = source / name if name in base["sources"] else HERE / Path(name).name
        dest = root / name
        dest.parent.mkdir(exist_ok=True)
        shutil.copyfile(src, dest)
        require(sha(dest) == expected, name)
        if name in base["sources"]:
            obj = dest.with_suffix(".vo")
            shutil.copyfile(src.with_suffix(".vo"), obj)
            require(sha(obj) == objects[name[:-2].replace("/", ".")], obj)

    commands = []
    for tag, argv, timeout in plan(data):
        start = time.monotonic()
        proc = subprocess.run(argv, cwd=root, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=timeout)
        elapsed = round(time.monotonic() - start, 3)
        raw = proc.stdout
        (out / (tag + ".log.gz")).write_bytes(gzip.compress(raw, mtime=0))
        require(proc.returncode == 0, (tag, raw[-2000:].decode(errors="replace")))
        result = validate(tag, raw.decode(), data)
        row = dict(argv=argv, exit_code=0, sha256=sha256(raw).hexdigest(), seconds=elapsed)
        if tag.startswith("compile-"):
            row["object"] = objects[argv[-1][:-2].replace("/", ".")] = sha(root / (argv[-1] + "o"))
        elif tag == "kernel":
            (root / "kernel.log").write_bytes(raw)
            libraries, summary = result
        commands.append(row)
        print(tag, elapsed, flush=True)

    check_tree(source, base)
    require(sha(folder / "result.json") == parent, "admission changed")
    require(inputs(base, parent, args.modules) == data, "inputs changed")
    data.update(objects=objects, commands=commands, libraries=libraries, summary=summary,
                kernel=commands[-1]["sha256"], recursive_kernel_checked=True,
                proof_acceptance=False, full_port_complete=False)
    check_tree(root, data)
    (out / "result.json").write_text(json.dumps(data, indent=2) + "\n")
    (out / "check.log").write_text(totals(data))
    print(totals(data), end="")


def review(args):
    path = args.archive.resolve()
    folder = path / "evidence" if (path / "evidence").is_dir() else path
    data = load(folder)
    parent = REFERENCE if data["base_record"] == PIN else folder / "baseline"
    base = baseline(parent, args.lean_root)
    expected = inputs(base, sha(parent / "result.json"), data["modules"])
    for key, value in expected.items():
        require(data[key] == value, key)
    objects = dict(base["objects"])
    steps = list(plan(expected))
    require(len(data["commands"]) == len(steps), "command count")
    for (tag, argv, _), row in zip(steps, data["commands"]):
        require(row["argv"] == argv and row["exit_code"] == 0, tag)
        raw = gzip.decompress((folder / (tag + ".log.gz")).read_bytes())
        require(sha256(raw).hexdigest() == row["sha256"], tag)
        result = validate(tag, raw.decode(), expected)
        if tag.startswith("compile-"):
            require(digest(row["object"]), tag)
            objects[argv[-1][:-2].replace("/", ".")] = row["object"]
        elif tag == "kernel":
            require(row["sha256"] == data["kernel"], "kernel digest")
            require(result == (data["libraries"], data["summary"]), "kernel summary")
    require(objects == data["objects"], "object inventory")
    require(data["recursive_kernel_checked"] is True and data["proof_acceptance"] is False
            and data["full_port_complete"] is False, "flags")
    require((folder / "check.log").read_text() == totals(data), "summary")
    if path != folder:
        check_tree(path, data)
    print(totals(data), end="")
    print("Archive integrity only. No proofs recompiled.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(required=True)
    run = actions.add_parser("build")
    run.add_argument("admission", type=Path)
    run.add_argument("build", type=Path)
    run.add_argument("modules", nargs="+", metavar="MODULE")
    run.add_argument("--lean-root", type=Path, required=True)
    run.set_defaults(func=build)
    verify = actions.add_parser("review")
    verify.add_argument("archive", type=Path)
    verify.add_argument("--lean-root", type=Path)
    verify.set_defaults(func=review)
    args = parser.parse_args()
    args.func(args)
