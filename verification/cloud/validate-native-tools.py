#!/usr/bin/env python3
"""Actual Lean/#embed/upstream checker smoke; run only in the exclusive job slot.

This file is the worker command for linux_job.py, not a replacement for its
lock, process monitor, memory admission, timeout, and durable receipt.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

EXPECTED_DISTRIBUTIONS = {
    "conleche": ("lean-4.35.0-linux",
                  "7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d",
                  "52b1a337d30ca4123326a568732a6842c78d31b7eb3168a2478f285eb4d187dd", 17938),
    "conagua": ("lean-4.37.0-nightly-2026-10-20-linux",
                 "f599e811953bce1e0fdee5a11dd3dd4e07635ae8db484e898502470667b2db09",
                 "8d81329c35caa76d7fd13f7f4d0395617c22be8bb0b88d623e429594b40e36eb", 18290),
}


def sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def verify_installation(root, receipt_path, receipt_sha256):
    if sha(receipt_path) != receipt_sha256:
        raise RuntimeError("Installation receipt differs from reviewed hash")
    installed = json.loads(receipt_path.read_text())
    if installed.get("status") != "installed; compilation/project validation still required":
        raise RuntimeError("Installation receipt does not record successful verification")
    if set(installed.get("distributions", {})) != set(EXPECTED_DISTRIBUTIONS):
        raise RuntimeError("Installation receipt must contain both exact distributions")
    for parent in (root, root / "lean", root / "bin"):
        if parent.is_symlink() or not parent.is_dir():
            raise RuntimeError("Unsafe installation parent")
    for key, distribution in installed["distributions"].items():
        basename, archive_sha256, inventory_sha256, entries = EXPECTED_DISTRIBUTIONS[key]
        prefix = Path(distribution["path"])
        if prefix != root / "lean" / basename or prefix.is_symlink():
            raise RuntimeError("Unexpected installation prefix")
        if (distribution.get("archive_sha256") != archive_sha256 or
                distribution.get("inventory_sha256") != inventory_sha256 or
                distribution.get("inventory_entries") != entries):
            raise RuntimeError("Installation distribution identity/completeness mismatch")
        inventory_path = receipt_path.parent / (key + "-inventory.json")
        if sha(inventory_path) != distribution["inventory_sha256"]:
            raise RuntimeError("Installed inventory differs from reviewed hash")
        inventory = json.loads(inventory_path.read_text())
        if len(inventory) != entries:
            raise RuntimeError("Incomplete distribution inventory")
        actual = {str(path.relative_to(root / "lean")) for path in prefix.rglob("*")
                  if path.is_file() or path.is_symlink()}
        if actual != set(inventory):
            raise RuntimeError("Installed distribution has missing or unexpected files")
        for relative, item in inventory.items():
            path = root / "lean" / relative
            path.parent.resolve().relative_to(prefix)
            if "symlink" in item:
                if not path.is_symlink() or os.readlink(path) != item["symlink"]:
                    raise RuntimeError("Installed symlink differs")
                path.resolve().relative_to(prefix)
            elif path.is_symlink() or not path.is_file() or sha(path) != item["sha256"]:
                raise RuntimeError("Installed file differs: " + str(path))
    wrapper = root / "bin/cc"
    if wrapper.is_symlink() or sha(wrapper) != installed["cc_wrapper_sha256"]:
        raise RuntimeError("Installed compiler wrapper differs")
    return installed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof-root", type=Path, required=True)
    parser.add_argument("--upstream", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--installation-receipt", type=Path, required=True)
    parser.add_argument("--installation-receipt-sha256", required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(exist_ok=False, parents=True)
    root = args.proof_root.resolve() / "native-tools"
    upstream = args.upstream.resolve()
    if subprocess.check_output(["git", "-C", str(upstream), "rev-parse", "HEAD"], text=True).strip() != "25e131275d8e9df910c725eb770326f10a25a04e":
        raise RuntimeError("Unexpected con-agua revision")
    changed = subprocess.check_output(["git", "-C", str(upstream), "status", "--porcelain", "--untracked-files=no"], text=True)
    if changed:
        raise RuntimeError("Tracked upstream modifications require review")
    environment = dict(os.environ)
    build_overrides = {
        "MAKEFLAGS", "MAKEFILES", "MFLAGS", "GNUMAKEFLAGS", "CFLAGS", "CPPFLAGS",
        "LDFLAGS", "ASFLAGS", "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH",
        "OBJC_INCLUDE_PATH", "COMPILER_PATH", "LIBRARY_PATH", "GCC_EXEC_PREFIX",
        "CCC_OVERRIDE_OPTIONS", "CLANG_CONFIG_FILE_SYSTEM_DIR", "CLANG_CONFIG_FILE_USER_DIR",
    }
    for name, value in environment.items():
        if value and (name.startswith("LD_") or name in build_overrides or
                      name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT")):
            raise RuntimeError("Unexpected compiler/runtime override: " + name)
    installation_path = args.installation_receipt.absolute()
    installation = verify_installation(root, installation_path, args.installation_receipt_sha256)
    environment.update(LEAN_NUM_THREADS="1", LAKE_COLD="1", LAKE_ARTIFACT_CACHE="false",
                       LAKE_RESTORE_ARTIFACTS="false", CC=str(root / "bin/cc"))
    environment["PATH"] = str(root / "bin") + os.pathsep + environment["PATH"]
    commands = []

    def run(command, name, cwd=output):
        with (output / (name + ".log")).open("w") as log:
            process = subprocess.run(list(map(str, command)), cwd=cwd, env=environment,
                                     stdout=log, stderr=subprocess.STDOUT)
        commands.append({"argv": list(map(str, command)), "cwd": str(cwd),
                         "exit_code": process.returncode, "log": name + ".log"})
        if process.returncode:
            raise RuntimeError(f"{name} failed with status {process.returncode}")

    receipt = {"full_port_complete": False, "project_proof_acceptance": False,
               "upstream_revision": "25e131275d8e9df910c725eb770326f10a25a04e",
               "installation_receipt": str(installation_path),
               "installation_receipt_sha256": args.installation_receipt_sha256,
               "cc_wrapper_sha256": installation["cc_wrapper_sha256"],
               "worker_sha256": sha(Path(__file__)),
               "commands": commands, "scope": "toolchain smoke plus committed native checker make check"}
    try:
        lean_source = output / "ToolchainSmoke.lean"
        lean_source.write_text("import Lean\nexample (n : Nat) : n = n := rfl\n#eval (2 + 2 : Nat)\n")
        for key, directory in (("conleche", "lean-4.35.0-linux"),
                               ("conagua", "lean-4.37.0-nightly-2026-10-20-linux")):
            lean = root / "lean" / directory / "bin/lean"
            run([lean, "-o", output / (key + "-smoke.olean"), lean_source], key + "-lean-smoke")
            if (output / (key + "-lean-smoke.log")).read_text().strip() != "4":
                raise RuntimeError("Unexpected Lean smoke evaluation output")
        (output / "embed.bin").write_bytes(bytes([0, 127, 255]))
        (output / "embed.c").write_text(
            '#include <stddef.h>\nstatic const unsigned char bytes[] = {\n#embed "embed.bin"\n};\n'
            '_Static_assert(sizeof bytes == 3, "embed size");\n'
            'int main(void) { return bytes[0] != 0 || bytes[1] != 127 || bytes[2] != 255; }\n')
        run([root / "bin/cc", "--no-default-config", "-std=gnu23", "-Werror", "embed.c", "-o", "embed-check"], "embed-compile")
        run([output / "embed-check"], "embed-run")
        native = output / "upstream-checker"
        native.mkdir()
        paths = ["main.c", "checker.s", "pins.bin", "reasons.h", "Makefile"]
        receipt["source_sha256"] = {name: sha(upstream / name) for name in paths}
        for name in paths:
            shutil.copyfile(upstream / name, native / name)
            if sha(native / name) != receipt["source_sha256"][name]:
                raise RuntimeError("Native staging input hash mismatch")
        prelude = upstream / "vendor/con-leche/pins/leanprover-lean4-v4.35.0.prelude.ndjson"
        receipt["prelude_sha256"] = sha(prelude)
        compiler = "CC=" + str(root / "bin/cc") + " --no-default-config"
        run(["make", "-j1", compiler, "checker"], "checker-build", native)
        run(["make", "-j1", compiler, "PRELUDE=" + str(prelude), "check"], "checker-check", native)
        run(["readelf", "-h", native / "checker"], "checker-elf-header")
        receipt["checker_sha256"] = sha(native / "checker")
        for name in paths:
            if sha(upstream / name) != receipt["source_sha256"][name]:
                raise RuntimeError("Upstream source changed during validation")
        if sha(prelude) != receipt["prelude_sha256"]:
            raise RuntimeError("Prelude changed during validation")
        verify_installation(root, installation_path, args.installation_receipt_sha256)
        receipt["installation_checked_before_and_after"] = True
        receipt["status"] = "passed"
    except BaseException as error:
        receipt["status"] = "failed"
        receipt["error"] = type(error).__name__ + ": " + str(error)
        raise
    finally:
        (output / "validation.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
