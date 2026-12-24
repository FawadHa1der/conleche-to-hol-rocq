"""Check both indexed archives, optionally rebuilding against an arity tree."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE.parents[1] / "evidence"
PINS = {
    "indexed": "cd8ba1c335519f3c28ac5e3955003c03cc0b59b8148783c6863b18f6031a9ca6",
    "indexed-reproduction": "752ae621b63dce86b75eb23a33e8627b38536f24b0e3d4c37c9d484a21395f3f",
}


def require(test, message):
    if not test:
        raise ValueError(message)


def compare(a, b):
    for key in (a.keys() | b.keys()) - {"commands", "base_record", "kernel"}:
        require(a[key] == b[key], f"different {key}")
    for x, y in zip(a["commands"], b["commands"], strict=True):
        for key in x.keys() | y.keys():
            if key == "seconds" or (key == "sha256" and x["argv"][1] == "check"):
                continue
            require(x[key] == y[key], f"different {key} for {x['argv'][:3]}")


def review(path, lean_root, pin=None):
    folder = path / "evidence" if (path / "evidence").is_dir() else path
    raw = (folder / "result.json").read_bytes()
    if pin:
        require(sha256(raw).hexdigest() == pin, f"unrecognized record in {path}")
    extra = ["--lean-root", lean_root] if lean_root else []
    subprocess.run([sys.executable, "-B", HERE / "check.py", "review", path, *extra],
                   check=True, stdout=subprocess.DEVNULL)
    record = json.loads(raw)
    print(f"{path.name} has {len(record['objects'])} project objects, "
          f"{len(record['libraries'])} libraries and {len(record['closed'])} named queries")
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--build", nargs=2, type=Path, metavar=("ARITY_TREE", "FRESH_DIRECTORY"))
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    first, second = [review(EVIDENCE / f"lean4lean-{tag}-v1", args.lean_root, pin)
                     for tag, pin in PINS.items()]
    compare(first, second)
    for key in ("base_record", "kernel"):
        require(first[key] != second[key], f"identical {key}")
    require(set(first["modules"]) <= {p.stem for p in HERE.glob("*.v")},
            "missing archived module")
    print("Paired archives verified. Review alone does not execute Rocq.")
    if args.build:
        arity, out = args.build
        subprocess.run([sys.executable, "-B", HERE / "check.py", "build", arity, out,
                        *first["modules"], "--lean-root", args.lean_root], check=True)
        compare(first, review(out, args.lean_root))
        print("Recompiled objects and compiler logs match the reference.")


if __name__ == "__main__":
    main()
