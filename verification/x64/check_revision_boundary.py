#!/usr/bin/env python3
"""Check the exact ConAgua/standalone ConLeche source boundary.

This is reproducible source/provenance evidence, not a kernel theorem. Reverse
the three pinned vendor toolchain patches in a temporary copy, then compare
every byte of every vendored payload file against the standalone source.
Neither upstream checkout is modified, and no network fetch is performed.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
STANDALONE_REV = "e3fd221f1e43826653e210ff725fb2cc3e0d93f0"
AGUA_REV = "25e131275d8e9df910c725eb770326f10a25a04e"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_revision(path: Path, expected: str) -> None:
    actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    if actual != expected:
        raise SystemExit(f"wrong revision for {path}: {actual}")
    subprocess.run(["git", "-C", str(path), "diff", "--quiet", "HEAD", "--"], check=True)


def payload(root: Path) -> dict[str, str]:
    paths = list((root / "ConLeche").rglob("*.lean"))
    paths += [root / "ConLeche.lean", root / "scripts/natop_prefix.json"]
    paths += [p for p in (root / "pins").rglob("*") if p.is_file()]
    return {p.relative_to(root).as_posix(): digest(p) for p in sorted(paths)}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--standalone", type=Path, default=ROOT.parent / "upstream-con-leche")
    ap.add_argument("--agua", type=Path, default=ROOT.parent / "upstream-con-agua")
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    check_revision(args.standalone, STANDALONE_REV)
    check_revision(args.agua, AGUA_REV)
    standalone = payload(args.standalone)
    vendor = args.agua / "vendor/con-leche"
    patched = payload(vendor)
    patches = sorted((args.agua / "vendor/patches/con-leche").glob("*.patch"))
    expected_patches = ["0001-withptreq-shim.patch", "0002-discc3-grind-finish.patch", "0003-knotc-vcgen-conj-split.patch"]
    if [p.name for p in patches] != expected_patches:
        raise SystemExit("vendor patch list differs from the locked boundary")
    with tempfile.TemporaryDirectory(prefix="conagua-revision-") as temporary:
        unpatched_root = Path(temporary) / "source"
        shutil.copytree(vendor, unpatched_root)
        for patch in reversed(patches):
            subprocess.run(["git", "apply", "--reverse", "-p3", str(patch.resolve())], cwd=unpatched_root, check=True)
        unpatched = payload(unpatched_root)
    if standalone != unpatched:
        differing = sorted(p for p in standalone.keys() | unpatched.keys() if standalone.get(p) != unpatched.get(p))
        raise SystemExit("unexplained payload drift: " + ", ".join(differing))
    changed = sorted(p for p in standalone.keys() & patched.keys() if standalone[p] != patched[p])
    report = {
        "evidence_kind": "source-byte comparison, not a kernel correspondence theorem",
        "standalone_revision": STANDALONE_REV,
        "conagua_revision": AGUA_REV,
        "vendored_base_revision": "0d2f467bbe576f21e42ea861d246abef718f1c13",
        "payload_files_after_reversing_patches": len(unpatched),
        "payload_byte_equal_after_reversing_exact_patches": True,
        "unchanged_payload_files": sum(standalone.get(p) == value for p, value in patched.items()),
        "changed_payload_files": changed,
        "vendor_only_payload_files": sorted(patched.keys() - standalone.keys()),
        "patches": [{"name": p.name, "sha256": digest(p)} for p in patches],
        "files": [{"path": p, "standalone_sha256": standalone.get(p), "vendor_sha256": patched.get(p)}
                  for p in sorted(standalone.keys() | patched.keys())],
    }
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "files"}, indent=2))


if __name__ == "__main__":
    main()
