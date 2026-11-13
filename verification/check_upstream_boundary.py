#!/usr/bin/env python3
"""Check the exact standalone/vendored source boundary at UPSTREAM.lock.json.

This is a source identity check, not a cross-language refinement theorem.
It reverses the three published compatibility patches in a temporary copy,
then compares every vendored source, pin, and native-operation prefix file.
The input repositories are only read.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
PATCHES = [
    "0001-withptreq-shim.patch",
    "0002-discc3-grind-finish.patch",
    "0003-knotc-vcgen-conj-split.patch",
]


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def sha(data):
    return hashlib.sha256(data).hexdigest()


def tracked(repo, prefix):
    paths = git(repo, "ls-tree", "-rz", "--name-only", "HEAD", "--", prefix)
    return [x.decode() for x in paths.split(b"\0") if x]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--con-leche", type=Path, default=ROOT.parent / "upstream-con-leche")
    parser.add_argument("--con-agua", type=Path, default=ROOT.parent / "upstream-con-agua")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    lock = json.loads((ROOT / "UPSTREAM.lock.json").read_text())
    for name, repo in [("con-leche", args.con_leche), ("con-agua", args.con_agua)]:
        actual = git(repo, "rev-parse", "HEAD").decode().strip()
        if actual != lock[name]["commit"]:
            raise SystemExit(f"{name}: HEAD differs from UPSTREAM.lock.json")
        # Copy from the pinned Git blobs below; dirty or untracked files are
        # deliberately not evidence for a pinned-revision identity claim.

    vendor_prefix = "vendor/con-leche/"
    vendored = {
        p.removeprefix(vendor_prefix): git(args.con_agua, "show", "HEAD:" + p)
        for p in tracked(args.con_agua, vendor_prefix)
    }
    selected = ["ConLeche", "ConLeche.lean", "pins", "scripts/natop_prefix.json"]
    paths = sorted({p for prefix in selected for p in tracked(args.con_leche, prefix)})
    standalone = {p: git(args.con_leche, "show", "HEAD:" + p) for p in paths}
    patch_prefix = "vendor/patches/con-leche/"
    patch_paths = tracked(args.con_agua, patch_prefix)
    if sorted(Path(p).name for p in patch_paths) != PATCHES:
        raise SystemExit("Unexpected vendored con-leche patch inventory")
    patches = {Path(p).name: git(args.con_agua, "show", "HEAD:" + p) for p in patch_paths}

    with tempfile.TemporaryDirectory(prefix="conleche-boundary-") as temp:
        copy = Path(temp)
        for p, data in vendored.items():
            target = copy / p
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        for name in reversed(PATCHES):
            subprocess.run(["git", "apply", "--reverse", "-p3", "--whitespace=nowarn"],
                           cwd=copy, input=patches[name], check=True)
        restored = {str(p.relative_to(copy)): p.read_bytes() for p in copy.rglob("*") if p.is_file()}
        if restored.keys() != standalone.keys():
            raise SystemExit("Restored source inventory differs: " + repr(sorted(restored.keys() ^ standalone.keys())))
        different = [p for p in standalone if standalone[p] != restored[p]]
        if different:
            raise SystemExit("Restored source bytes differ: " + repr(different))

    changed = sorted(p for p in standalone if p in vendored and standalone[p] != vendored[p])
    report = {
        "status": "passed",
        "scope": "Every vendored ConLeche source, pin and native-operation prefix is byte-identical to the pinned standalone tree after reversing the three published compatibility patches. This establishes the precise source revision boundary; it does not prove the ports' definition correspondence or the compiled pointer-equality/runtime and machine refinement obligations.",
        "standalone_commit": lock["con-leche"]["commit"],
        "con_agua_commit": lock["con-agua"]["commit"],
        "declared_vendor_base": lock["con-agua-vendor"]["con-leche"],
        "lock_sha256": sha((ROOT / "UPSTREAM.lock.json").read_bytes()),
        "checker_sha256": sha(Path(__file__).read_bytes()),
        "restored_file_count": len(standalone),
        "verbatim_file_count": sum(standalone[p] == vendored.get(p) for p in standalone),
        "changed_files": changed,
        "vendor_only_files": sorted(vendored.keys() - standalone.keys()),
        "patch_sha256": {p: sha(patches[p]) for p in PATCHES},
        "standalone_sha256": {p: sha(data) for p, data in sorted(standalone.items())},
        "vendored_sha256": {p: sha(data) for p, data in sorted(vendored.items())},
    }
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(f"PASS: {len(standalone)} exact restored files; {len(changed)} patched files; "
          f"{len(report['vendor_only_files'])} compatibility shim; all {len(PATCHES)} published patches reversed")


if __name__ == "__main__":
    main()
