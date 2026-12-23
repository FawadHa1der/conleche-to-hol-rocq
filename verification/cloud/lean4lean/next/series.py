"""Review the pinned graph/selector archives, or rebuild the last extension."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE.parents[1] / "evidence"
PINS = {
    "ranktwo": "14d5f2e53dca878a4eb2d10826670f175fbb7b02b47c5420276ac49be9d2212b",
    "sparse": "e27464973789644a071bec74b9c52098bd2d90ee4d738d0d2e8354c7fd12af6a",
    "marked": "2d2ba5c561810f6bf07c6a6bd1761f29d08e6dfca733b7239223640ab593c6fa",
    "promote": "f4f5cc7ece067b1735048f82690f60e8da2203da9f638110bdc1e07d2651e625",
    "promote-reproduction": "6a2396adf0e523001fea60fc3f8ec338c37a802c80fba6108f514671fd9b6570",
    "reopen": "fd95aa8b17d7698c3c816b4e6cb329cf9b795a7b617c077d66b3f5eaaeed932d",
    "arity": "e694626a02630e80807e8d2eee36dc8e007da7b09ec9d78476eced66bfe68010",
    "arity-reproduction": "27eca069db6c91a744ee6fa87c1d5fe64077a2b65614c0612f58125fef84cf6b",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def reproducible(first, second):
    # The archives include execution times and checker output with
    # absolute paths. The nested admission archives can differ likewise.
    for field in (set(first) | set(second)) - {"commands", "base_record", "kernel"}:
        require(first[field] == second[field], f"reproduction mismatch for {field}")
    for a, b in zip(first["commands"], second["commands"], strict=True):
        require(a["argv"] == b["argv"], "different commands")
        if a["argv"][1] == "compile":
            require(a["sha256"] == b["sha256"], "different compiler output")


def review(lean_root):
    extra = ["--lean-root", lean_root] if lean_root else []
    previous = None
    for name, pin in PINS.items():
        directory = EVIDENCE / f"lean4lean-{name}-v1"
        raw = (directory / "result.json").read_bytes()
        require(hashlib.sha256(raw).hexdigest() == pin, f"unexpected {name} manifest")
        subprocess.run([sys.executable, "-B", HERE / "check.py", "review", directory, *extra],
                       stdout=subprocess.DEVNULL, check=True)
        data = json.loads(raw)
        if name.endswith("-reproduction"):
            reproducible(previous, data)
            require(previous["kernel"] != data["kernel"], "identical kernel logs")
            require(previous["base_record"] != data["base_record"], "same admission record")
        else:
            if previous:
                for key in ("sources", "objects"):
                    require(previous[key].items() <= data[key].items(), f"{name}: {key}")
                for key in ("modules", "targets", "closed"):
                    require(previous[key] == data[key][:len(previous[key])], f"{name}: {key}")
            previous = data
        print(f"{name}: {len(data['objects'])} project objects, "
              f"{len(data['libraries'])} libraries, {len(data['closed'])} queries")
    print("Archived records verified. No proof compilation during review.")
    return previous


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--build", nargs=2, type=Path, metavar=("ADMISSION", "NEW_DIRECTORY"),
                        help="compile the latest module list and run recursive kernel replay")
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    latest = review(args.lean_root)
    if args.build:
        admission, build = args.build
        subprocess.run([sys.executable, "-B", HERE / "check.py", "build", admission, build,
                        *latest["modules"], "--lean-root", args.lean_root], check=True)
        subprocess.run([sys.executable, "-B", HERE / "check.py", "review", build,
                        "--lean-root", args.lean_root], stdout=subprocess.DEVNULL, check=True)
        reproducible(latest, json.loads((build / "evidence/result.json").read_bytes()))
        print("Recompiled project objects and query logs match the latest archive.")


if __name__ == "__main__":
    main()
