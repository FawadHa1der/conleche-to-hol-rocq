"""Check the archived FibreCheck run or repeat it in a new directory."""
import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT.parent / "evidence/lean4lean-fibrecheck-v1.json.xz"
PIN = "9b684828422663552144190d4752756957ce3fce4857e4c7555347911652dd68"


def require(ok, label):
    if not ok:
        raise ValueError(label)


def check_kernel(text, names, queries, count):
    libs = re.findall(r"^Checking library: (\S+)$", text, re.M)
    project = {l for l in libs if not l.startswith(("Stdlib.", "Corelib."))}
    require(len(libs) == len(set(libs)) == count and project == names, "dependency closure")
    require(text.count("Modules were successfully checked") == 1, "kernel completion")
    for key in ("Axioms", "Constants/Inductives relying on type-in-type",
                "Constants/Inductives relying on unsafe (co)fixpoints",
                "Inductives whose positivity is assumed"):
        require("* " + key + ": <none>" in text.split("CONTEXT SUMMARY")[-1], key)
    for q in queries:
        require(text.count("  checking cst:" + q + "\n") == 1, q)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--build", type=Path, help="new directory for Rocq 9.2")
    args = parser.parse_args()
    if args.build and not args.lean_root:
        parser.error("--build requires --lean-root")
    raw = ARCHIVE.read_bytes()
    require(sha256(raw).hexdigest() == PIN, "archive digest")
    data = json.loads(lzma.decompress(raw))
    names, queries, paths = set(), [], {}
    for dest, source, digest, _ in data["sources"]:
        names.add(dest[:-2].replace("/", "."))
        base = args.lean_root if dest.startswith("LeanPort/") else ROOT
        if base is None:
            continue
        path = paths[dest] = base / source
        require(sha256(path.read_bytes()).hexdigest() == digest, dest)
        if dest.startswith("FibreCheck/"):
            labels = re.findall(r"^Print Assumptions (\w+)\.$", path.read_text(), re.M)
            require(data["logs"][dest] == "Closed under the global context\n" * len(labels), dest)
            queries.extend(dest[:-2].replace("/", ".") + "." + q for q in labels)
    require(len(names) == 226 and len(set(queries)) == len(queries) == 31, "inventory")
    check_kernel(data["first"], names - {"Joint.PrefixMatchDelta", "FibreCheck.Counts"},
                 [q for q in queries if not q.startswith("FibreCheck.Counts.")], 391)
    check_kernel(data["final"], names, queries, 393)
    print("Archived transcripts verified. LeanPort sources",
          "matched." if args.lean_root else "omitted from local comparison.")
    if not args.build:
        return
    work = args.build
    work.mkdir()
    require(subprocess.check_output(["rocq", "--version"], text=True) == data["version"], "version")
    flags = []
    for tag in ("LeanPort", "Joint", "Grove", "Front", "Bridge", "FibreCheck"):
        (work / tag).mkdir()
        flags.extend(["-Q", tag, tag])
    for dest, path in paths.items():
        shutil.copyfile(path, work / dest)
        log = work / (dest + ".log")
        with log.open("w") as out:
            subprocess.run(["rocq", "compile", "-q", "-noglob", *flags, dest], cwd=work,
                           stdout=out, stderr=subprocess.STDOUT, check=True)
        if dest.startswith("FibreCheck/"):
            require(log.read_text() == data["logs"][dest], dest)
    targets = ["FibreCheck." + n for n in data["targets"]]
    with (work / "kernel.log").open("w") as out:
        subprocess.run(["rocq", "check", "-o", "-bytecode-compiler", "yes", *flags, *targets],
                       cwd=work, stdout=out, stderr=subprocess.STDOUT, check=True)
    check_kernel((work / "kernel.log").read_text(), names, queries, 393)
    print("Fresh recursive check passed.")


if __name__ == "__main__":
    main()
