#!/usr/bin/env python3
"""Install the two pinned Lean distributions and their bundled native compiler.

Downloads/extraction only: this does not build or accept project proofs. Use the
separate exclusive-job validation after the parent releases the proof slot.
"""
import argparse
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import shlex
import subprocess
import tarfile
import tempfile

PINS = [
    {
        "key": "conleche", "repository": "leanprover/lean4", "tag": "v4.35.0",
        "directory": "lean-4.35.0-linux", "size": 594481375,
        "sha256": "7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d",
        "lean_version": "4.35.0", "lean_commit": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
        "clang_version": "23.1.0", "clang_commit": "ea7d852a70e8bdfaf601d6626a760f9771b2c4b4",
    },
    {
        "key": "conagua", "repository": "leanprover/lean4-nightly", "tag": "nightly-2026-10-20",
        "directory": "lean-4.37.0-nightly-2026-10-20-linux", "size": 605767847,
        "sha256": "f599e811953bce1e0fdee5a11dd3dd4e07635ae8db484e898502470667b2db09",
        "lean_version": "4.37.0-nightly-2026-10-20", "lean_commit": "c260aee449e6bda694d253413ba713249803b4cb",
        "clang_version": "23.1.3", "clang_commit": "0d261d1ca552c95a8f007e061c787ac7132fbcbc",
    },
]


def sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def run(argv, log):
    with log.open("w") as out:
        subprocess.run(argv, stdout=out, stderr=subprocess.STDOUT, check=True)


def safe_destination(path):
    """Refuse symlinked cache/install parents instead of following them."""
    path = path.absolute()
    for parent in reversed(path.parents):
        if parent.is_symlink() or (parent.exists() and not parent.is_dir()):
            raise RuntimeError("Unsafe destination parent: " + str(parent))
    if path.is_symlink():
        raise RuntimeError("Symlinked destination: " + str(path))
    return path


def verify_extraction(archive, parent, top):
    """Bind every extracted file/link to the verified archive, including resumes."""
    inventory = {}
    expected_paths = set()
    decompressor = subprocess.Popen(["zstd", "-dc", str(archive)], stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=decompressor.stdout, mode="r|") as source:
            for member in source:
                relative = PurePosixPath(member.name)
                if relative.is_absolute() or ".." in relative.parts or relative.parts[0] != top:
                    raise RuntimeError("Unsafe or unexpected archive member: " + member.name)
                if str(relative) in expected_paths:
                    raise RuntimeError("Duplicate archive member: " + member.name)
                expected_paths.add(str(relative))
                target = parent / member.name
                for ancestor in target.parents:
                    if ancestor == parent:
                        break
                    if ancestor.is_symlink():
                        raise RuntimeError("Symlinked archive-member parent: " + member.name)
                target.parent.resolve().relative_to(parent.resolve())
                if member.isdir():
                    if not target.is_dir() or target.is_symlink():
                        raise RuntimeError("Missing/non-directory archive member: " + member.name)
                elif member.issym():
                    if not target.is_symlink() or os.readlink(target) != member.linkname:
                        raise RuntimeError("Symlink differs from archive: " + member.name)
                    target.resolve().relative_to(parent / top)
                    inventory[member.name] = {"symlink": member.linkname}
                elif member.isfile():
                    if target.is_symlink() or not target.is_file() or target.stat().st_size != member.size:
                        raise RuntimeError("Missing/different archive file: " + member.name)
                    expected = hashlib.file_digest(source.extractfile(member), "sha256").hexdigest()
                    if sha(target) != expected:
                        raise RuntimeError("Extracted bytes differ from archive: " + member.name)
                    if member.mode & 0o100 and not os.access(target, os.X_OK):
                        raise RuntimeError("Missing executable permission: " + member.name)
                    inventory[member.name] = {"sha256": expected, "size": member.size}
                else:
                    raise RuntimeError("Unsupported archive member type: " + member.name)
        if decompressor.wait() != 0:
            raise RuntimeError("Archive decompression failed")
        actual_paths = {top} | {str(p.relative_to(parent)) for p in (parent / top).rglob("*")}
        if actual_paths != expected_paths:
            raise RuntimeError("Unexpected or missing paths in extracted distribution")
    finally:
        if decompressor.poll() is None:
            decompressor.terminate()
            decompressor.wait()
        decompressor.stdout.close()
    return inventory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof-root", type=Path,
                        default=Path(__file__).resolve().parents[3] / ".proof-native")
    args = parser.parse_args()
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError("Pinned distributions require Linux x86_64")
    for name, value in os.environ.items():
        if value and (name.startswith("LD_") or name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT")):
            raise RuntimeError("Unexpected runtime/library override: " + name)
    root = safe_destination(args.proof_root.absolute() / "native-tools")
    downloads, distributions = root / "downloads", root / "lean"
    for directory in (downloads, distributions, root / "bin"):
        safe_destination(directory)
    downloads.mkdir(parents=True, exist_ok=True)
    distributions.mkdir(exist_ok=True)
    lock = safe_destination(root / "install.lock").open("a")
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    receipt_dir = Path(tempfile.mkdtemp(prefix="install-" + stamp + "-", dir=root))
    receipt = {"full_port_complete": False, "project_builds_run": False,
               "installer_sha256": sha(Path(__file__)), "pins": PINS, "distributions": {}}
    try:
        for pin in PINS:
            filename = pin["directory"] + ".tar.zst"
            archive = downloads / filename
            safe_destination(archive)
            if not archive.exists():
                partial = receipt_dir / (filename + ".partial")
                url = f'https://github.com/{pin["repository"]}/releases/download/{pin["tag"]}/{filename}'
                run(["curl", "--fail", "--location", "--retry", "3", url, "-o", str(partial)],
                    receipt_dir / (pin["key"] + "-download.log"))
                if partial.stat().st_size != pin["size"] or sha(partial) != pin["sha256"]:
                    raise RuntimeError("Downloaded distribution checksum/size mismatch")
                partial.rename(archive)
            if archive.stat().st_size != pin["size"] or sha(archive) != pin["sha256"]:
                raise RuntimeError("Cached distribution checksum/size mismatch")
            destination = distributions / pin["directory"]
            safe_destination(destination)
            if not destination.exists():
                stage = Path(tempfile.mkdtemp(prefix="extract-", dir=root))
                run(["tar", "--zstd", "--no-same-owner", "-xf", str(archive), "-C", str(stage)],
                    receipt_dir / (pin["key"] + "-extraction.log"))
                verify_extraction(archive, stage, pin["directory"])
                (stage / pin["directory"]).rename(destination)
                stage.rmdir()
            inventory = verify_extraction(archive, distributions, pin["directory"])
            inventory_path = receipt_dir / (pin["key"] + "-inventory.json")
            inventory_path.write_text(json.dumps(inventory, sort_keys=True, indent=2) + "\n")
            for tool in ("lean", "lake", "clang", "ld.lld", "llvm-ar"):
                run([str(destination / "bin" / tool), "--version"],
                    receipt_dir / (pin["key"] + "-" + tool + "-version.txt"))
                run(["ldd", str(destination / "bin" / tool)],
                    receipt_dir / (pin["key"] + "-" + tool + "-dynamic-libraries.txt"))
                if "not found" in (receipt_dir / (pin["key"] + "-" + tool + "-dynamic-libraries.txt")).read_text():
                    raise RuntimeError("Missing dynamic runtime library")
            lean_text = (receipt_dir / (pin["key"] + "-lean-version.txt")).read_text()
            clang_text = (receipt_dir / (pin["key"] + "-clang-version.txt")).read_text()
            if f'version {pin["lean_version"]},' not in lean_text or pin["lean_commit"] not in lean_text:
                raise RuntimeError("Wrong Lean runtime version")
            if f'clang version {pin["clang_version"]} ' not in clang_text or pin["clang_commit"] not in clang_text:
                raise RuntimeError("Wrong Clang runtime version")
            receipt["distributions"][pin["key"]] = {
                "path": str(destination), "archive_sha256": pin["sha256"],
                "inventory_sha256": sha(inventory_path), "inventory_entries": len(inventory),
            }
            print("Verified extraction and runtime metadata:", pin["key"], flush=True)
        wrappers = root / "bin"
        safe_destination(wrappers)
        wrappers.mkdir(exist_ok=True)
        clang = distributions / PINS[1]["directory"] / "bin/clang"
        wrapper = wrappers / "cc"
        safe_destination(wrapper)
        clang_headers = distributions / PINS[1]["directory"] / "include/clang"
        wrapper_text = ("#!/bin/sh\nexec " + shlex.quote(str(clang)) + " -isystem " +
                        shlex.quote(str(clang_headers)) + ' "$@"\n')
        if wrapper.exists():
            if not wrapper.is_file() or wrapper.read_text() != wrapper_text or not os.access(wrapper, os.X_OK):
                raise RuntimeError("Preserving conflicting/non-executable cc wrapper")
        else:
            with tempfile.NamedTemporaryFile(mode="w", prefix="cc-", dir=wrappers, delete=False) as temporary:
                temporary.write(wrapper_text)
                temporary.flush()
                os.fsync(temporary.fileno())
                os.fchmod(temporary.fileno(), 0o700)
            os.replace(temporary.name, wrapper)
        receipt["cc_wrapper_sha256"] = sha(wrapper)
        receipt["status"] = "installed; compilation/project validation still required"
    except BaseException as error:
        receipt["status"] = "failed"
        receipt["error"] = type(error).__name__ + ": " + str(error)
        raise
    finally:
        (receipt_dir / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print("Receipt:", receipt_dir, flush=True)


if __name__ == "__main__":
    main()
