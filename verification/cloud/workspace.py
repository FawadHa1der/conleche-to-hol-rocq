#!/usr/bin/env python3
"""Inspect a new proof host; optionally clone the exact upstream source pins.

This does not install toolchains, launch proofs, or change acceptance records.
Existing upstream checkouts must already be at the pinned commit. No reset,
clean, credential transfer, VM provisioning, or live-process migration occurs.
"""
import argparse
import json
import platform
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def git(directory, *args):
    return subprocess.check_output(
        ["git", "-C", str(directory), *args], text=True
    ).strip()


def inspect_checkout(directory, expected):
    if not directory.exists():
        return {"path": str(directory), "state": "missing"}
    if directory.is_symlink() or not (directory / ".git").exists():
        raise RuntimeError(f"Not an ordinary Git checkout: {directory}")
    actual = git(directory, "rev-parse", "HEAD")
    if actual != expected:
        raise RuntimeError(
            f"Preserving {directory}: HEAD is {actual}, expected {expected}. "
            "Use a separate clean workspace."
        )
    dirty = git(directory, "status", "--porcelain", "--untracked-files=no")
    if dirty:
        raise RuntimeError(f"Preserving modified upstream checkout: {directory}")
    return {"path": str(directory), "state": "exact_pin", "commit": actual}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path, default=ROOT.parent)
    parser.add_argument(
        "--clone-upstreams", action="store_true",
        help="Clone missing pinned upstreams and initialize their submodules.",
    )
    args = parser.parse_args()
    workspace = args.workspace.expanduser().resolve()
    if not workspace.is_dir():
        raise RuntimeError("Create the workspace directory before running this tool.")
    lock = json.loads((ROOT / "UPSTREAM.lock.json").read_text())
    upstreams = {}
    # Validate every existing checkout before starting any requested clone.
    for name in ("con-leche", "con-agua"):
        directory = workspace / ("upstream-" + name)
        upstreams[name] = inspect_checkout(directory, lock[name]["commit"])
    if args.clone_upstreams:
        for name in ("con-leche", "con-agua"):
            directory = workspace / ("upstream-" + name)
            if upstreams[name]["state"] == "missing":
                subprocess.run([
                    "git", "clone", "--filter=blob:none", "--no-checkout",
                    lock[name]["url"], str(directory),
                ], check=True)
                subprocess.run([
                    "git", "-C", str(directory), "checkout", "--detach",
                    lock[name]["commit"],
                ], check=True)
            subprocess.run([
                "git", "-C", str(directory), "submodule", "update",
                "--init", "--recursive",
            ], check=True)
            upstreams[name] = inspect_checkout(directory, lock[name]["commit"])
    memory = None
    meminfo = Path("/proc/meminfo")
    if meminfo.exists():
        fields = dict(line.split(":", 1) for line in meminfo.read_text().splitlines())
        memory = {
            key: int(fields[key].strip().split()[0])
            for key in ("MemTotal", "MemAvailable") if key in fields
        }
    handoff = json.loads((ROOT / "verification/CLOUD_HANDOFF.json").read_text())
    print(json.dumps({
        "operation": "source checkout and host inventory only; no proof acceptance",
        "repository": str(ROOT),
        "repository_commit": git(ROOT, "rev-parse", "HEAD"),
        "platform": platform.platform(),
        "upstreams": upstreams,
        "linux_memory_kib": memory,
        "workspace_disk_free_bytes": shutil.disk_usage(workspace).free,
        "tools": {name: shutil.which(name) for name in (
            "git", "python3", "opam", "ocamlc", "ocamlfind", "camlp5r", "coqc", "coqchk"
        )},
        "required_toolchain": handoff["known_toolchain"],
        "next_steps": handoff["resume_steps"],
        "full_port_complete": False,
    }, indent=2))


if __name__ == "__main__":
    main()
