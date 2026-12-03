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


def sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof-root", type=Path, required=True)
    parser.add_argument("--upstream", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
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
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LD_PRELOAD", "LD_LIBRARY_PATH"):
        if environment.get(name):
            raise RuntimeError("Unexpected compiler/runtime override: " + name)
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
        run([root / "bin/cc", "-std=gnu23", "-Werror", "embed.c", "-o", "embed-check"], "embed-compile")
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
        run(["make", "-j1", "CC=" + str(root / "bin/cc"), "checker"], "checker-build", native)
        run(["make", "-j1", "CC=" + str(root / "bin/cc"), "PRELUDE=" + str(prelude), "check"], "checker-check", native)
        run(["readelf", "-h", native / "checker"], "checker-elf-header")
        receipt["checker_sha256"] = sha(native / "checker")
        for name in paths:
            if sha(upstream / name) != receipt["source_sha256"][name]:
                raise RuntimeError("Upstream source changed during validation")
        if sha(prelude) != receipt["prelude_sha256"]:
            raise RuntimeError("Prelude changed during validation")
        receipt["status"] = "passed"
    except BaseException as error:
        receipt["status"] = "failed"
        receipt["error"] = type(error).__name__ + ": " + str(error)
        raise
    finally:
        (output / "validation.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
