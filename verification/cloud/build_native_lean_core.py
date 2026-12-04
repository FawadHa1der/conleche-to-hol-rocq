#!/usr/bin/env python3
"""One fresh, pinned upstream Lean default build under the reviewed Linux runner.

This worker never launches its own memory runner and never accepts port proofs.
Invoke it only as linux_job.py's direct child, one phase at a time. Existing
build/cache outputs are refused, not deleted or silently reused.
"""
import argparse
import datetime
import gzip
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import shlex
import signal
import stat
import subprocess
import sys
import tomllib

RUNNER_SHA = "d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6"
INSTALL_RECEIPT_SHA = "c91f3b5a0dc29c4ad13dd0a5e86bcd9ff006d0faacffdd4a0a48e70dee6db009"
INSTALL_DIRECTORY = "install-20261203T230454Z-ud4m4adg"
PROFILES = {
    "conleche": {
        "project": "con-leche", "commit": "e3fd221f1e43826653e210ff725fb2cc3e0d93f0",
        "origin": "https://github.com/leanprover/con-leche.git", "source_count": 1585,
        "source_sha": "f088528b30af5e866ad998f6f78a4257b84cae267aa738c2b17aa9bf3a647c36",
        "directory": "lean-4.35.0-linux", "toolchain": "leanprover/lean4:v4.35.0",
        "archive_sha": "7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d",
        "tool_inventory_sha": "52b1a337d30ca4123326a568732a6842c78d31b7eb3168a2478f285eb4d187dd",
        "tool_count": 17938,
        "targets": ["ConLecheBase", "ConLecheModel", "ConLecheCaps", "ConLecheComplete", "con-leche"],
    },
    "conagua": {
        "project": "con-agua", "commit": "25e131275d8e9df910c725eb770326f10a25a04e",
        "origin": "https://github.com/leanprover/con-agua.git", "source_count": 2458,
        "source_sha": "fdcb61b9a5433c409e8b70871ca791206855c9e514c558bd93ec33aae3e38e1b",
        "directory": "lean-4.37.0-nightly-2026-10-20-linux", "toolchain": "leanprover/lean4:nightly-2026-10-20",
        "archive_sha": "f599e811953bce1e0fdee5a11dd3dd4e07635ae8db484e898502470667b2db09",
        "tool_inventory_sha": "8d81329c35caa76d7fd13f7f4d0395617c22be8bb0b88d623e429594b40e36eb",
        "tool_count": 18290,
        "targets": ["ConAgua", "ConAguaAsm", "ConLeche", "ConRonArena", "ConRonBridge"],
    },
}
KRAKEN = {
    "commit": "ba12834902fd19e837c97d0e5ea585d41348ee7e", "origin": "https://github.com/sgraf812/kraken",
    "source_sha": "0d235d72f627ee4a6913f2b8f7c7cc501fe44e09b3c25a95ed8ed4ca95db96cb", "source_count": 212,
}
OVERRIDES = {
    "MAKEFLAGS", "MAKEFILES", "MFLAGS", "GNUMAKEFLAGS", "CFLAGS", "CPPFLAGS", "LDFLAGS", "ASFLAGS",
    "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "OBJC_INCLUDE_PATH", "COMPILER_PATH", "LIBRARY_PATH",
    "GCC_EXEC_PREFIX", "CCC_OVERRIDE_OPTIONS", "CC", "CXX", "AR", "RANLIB",
    "CON_LECHE_TESTS", "CA_PINS", "CON_RON", "LEAN4EXPORT_URL", "LEAN4EXPORT_DIR", "PINDUMP_BINARY",
    "PINDUMP_INSTALL", "OUT_DIR", "CLANG_CONFIG_FILE_SYSTEM_DIR", "CLANG_CONFIG_FILE_USER_DIR",
    "CLANG_NO_DEFAULT_CONFIG", "PYTHONPATH", "PYTHONHOME", "BASH_ENV", "ENV",
}


def sha(path):
    with Path(path).open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def safe_path(path):
    path = Path(path).absolute()
    for item in [*reversed(path.parents), path]:
        if item.is_symlink():
            raise RuntimeError("Symlinked path requires review: " + str(item))
    return path


def relative_name(value):
    name = PurePosixPath(value)
    if name.is_absolute() or not name.parts or any(part in (".", "..") for part in name.parts) or str(name) != value:
        raise RuntimeError("Invalid relative inventory path")
    return name


def load_json_bytes(path, expected_sha, compressed=False):
    raw = Path(path).read_bytes()
    if compressed:
        raw = gzip.decompress(raw)
    if hashlib.sha256(raw).hexdigest() != expected_sha:
        raise RuntimeError("Evidence bytes differ: " + str(path))
    return json.loads(raw)


def json_write(path, value):
    temporary = Path(str(path) + ".temporary")
    with temporary.open("x") as out:
        json.dump(value, out, indent=2, sort_keys=True)
        out.write("\n")
        out.flush()
        os.fsync(out.fileno())
    temporary.replace(path)


def reject_overrides(environment):
    for name, value in environment.items():
        if value and (name in OVERRIDES or name.startswith(("LD_", "LEAN_", "LAKE_", "ELAN_", "GIT_CONFIG"))):
            raise RuntimeError("Ambient build/workflow override requires review: " + name)


def file_inventory(root, excluded=()):
    """No symlinked outputs or hidden content through ignored directories."""
    root = safe_path(root)
    result = {}
    if not root.exists():
        return result
    excluded = set(excluded)
    for directory, dirs, names in os.walk(root, followlinks=False):
        base = Path(directory)
        dirs[:] = [name for name in dirs if str((base / name).relative_to(root)) not in excluded]
        for name in dirs:
            if (base / name).is_symlink():
                raise RuntimeError("Symlinked source/output directory")
        for name in names:
            path = base / name
            relative = str(path.relative_to(root))
            if relative in excluded:
                continue
            value = path.lstat()
            if not stat.S_ISREG(value.st_mode):
                raise RuntimeError("Non-regular source/output file: " + str(path))
            digest = sha(path)
            after = path.lstat()
            before_signature = (value.st_dev, value.st_ino, value.st_mode, value.st_size, value.st_mtime_ns, value.st_ctime_ns)
            after_signature = (after.st_dev, after.st_ino, after.st_mode, after.st_size, after.st_mtime_ns, after.st_ctime_ns)
            if before_signature != after_signature:
                raise RuntimeError("File changed during inventory: " + str(path))
            result[relative] = {"sha256": digest, "bytes": value.st_size, "stat": list(before_signature)}
    return result


def git(project, *arguments):
    environment = {"PATH": "/usr/bin:/bin", "HOME": "/nonexistent", "LC_ALL": "C.UTF-8", "GIT_CONFIG_NOSYSTEM": "1"}
    return subprocess.check_output(["/usr/bin/git", "--no-optional-locks", "-c", "core.fsmonitor=false",
                                    "-c", "core.hooksPath=/dev/null", "-C", str(project), *arguments], env=environment)


def verify_source(project, inventory, profile, allow_work_roots=True):
    project = safe_path(project)
    if len(inventory) != profile["source_count"]:
        raise RuntimeError("Incomplete source inventory")
    for relative in inventory:
        relative_name(relative)
    if git(project, "rev-parse", "HEAD").decode().strip() != profile["commit"]:
        raise RuntimeError("Source revision differs")
    if git(project, "remote", "get-url", "origin").decode().strip() != profile["origin"]:
        raise RuntimeError("Source origin differs")
    if git(project, "status", "--porcelain", "--untracked-files=no"):
        raise RuntimeError("Tracked source modifications require review")
    if set(git(project, "ls-files", "-z").decode().rstrip("\0").split("\0")) != set(inventory):
        raise RuntimeError("Tracked source inventory differs")
    exclusions = (".git", ".lake", "_tmp") if allow_work_roots else (".git", ".lake")
    for excluded in exclusions:
        safe_path(project / excluded)
    actual = file_inventory(project, exclusions)
    if {name: value["sha256"] for name, value in actual.items()} != inventory:
        raise RuntimeError("Source bytes or untracked/ignored source files differ")
    metadata = {name: value["stat"] for name, value in actual.items()}
    return {"commit": profile["commit"], "files": len(actual), "exact_source_inventory": True,
            "metadata_sha256": hashlib.sha256(json.dumps(metadata, sort_keys=True).encode()).hexdigest()}


def verify_distribution(native, phase, profile, inventory, installation):
    prefix = safe_path(native / "lean" / profile["directory"])
    item = installation.get("distributions", {}).get(phase)
    if item != {"path": str(prefix), "archive_sha256": profile["archive_sha"],
                "inventory_sha256": profile["tool_inventory_sha"], "inventory_entries": profile["tool_count"]}:
        raise RuntimeError("Distribution identity or completeness differs")
    if len(inventory) != profile["tool_count"]:
        raise RuntimeError("Incomplete selected tool inventory")
    actual = {str(path.relative_to(native / "lean")) for path in prefix.rglob("*") if path.is_file() or path.is_symlink()}
    if actual != set(inventory):
        raise RuntimeError("Missing or unexpected selected distribution files")
    for relative, item in inventory.items():
        relative_name(relative)
        path = native / "lean" / relative
        path.parent.resolve().relative_to(prefix)
        if "symlink" in item:
            if not path.is_symlink() or os.readlink(path) != item["symlink"]:
                raise RuntimeError("Distribution symlink differs")
            path.resolve().relative_to(prefix)
        elif path.is_symlink() or not path.is_file() or sha(path) != item["sha256"]:
            raise RuntimeError("Distribution file differs: " + relative)
    return {"prefix": str(prefix), "files": len(inventory), "inventory_sha256": profile["tool_inventory_sha"]}


def require_fresh(project, phase):
    lake = safe_path(project / ".lake")
    safe_path(project / "_tmp")
    if phase == "conleche":
        if lake.exists():
            raise RuntimeError("Fresh con-leche .lake directory required")
    else:
        if not lake.is_dir() or sorted(path.name for path in lake.iterdir()) != ["packages"]:
            raise RuntimeError("Only staged package sources may exist before con-agua build")
        packages = safe_path(lake / "packages")
        if sorted(path.name for path in packages.iterdir()) != ["Kraken"]:
            raise RuntimeError("Unexpected or missing dependency package")
        if safe_path(packages / "Kraken/.lake").exists():
            raise RuntimeError("Fresh Kraken .lake directory required")
    for name in ("lake-cache-v2", "lake-stage"):
        if safe_path(project / "_tmp" / name).exists():
            raise RuntimeError("Existing shared Lake cache/stage requires a new attempt")


def expected_targets(config, sources, targets):
    if config.get("defaultTargets") != targets:
        raise RuntimeError("Pinned default targets differ")
    libraries = {item["name"]: item for item in config.get("lean_lib", [])}
    executables = {item["name"]: item for item in config.get("lean_exe", [])}
    modules, binaries = set(), []
    for target in targets:
        if target in libraries:
            library = libraries[target]
            directory = library.get("srcDir", ".")
            prefix = "" if directory == "." else directory.rstrip("/") + "/"
            candidates = {name[len(prefix):-5].replace("/", ".") for name in sources
                          if name.startswith(prefix) and name.endswith(".lean")}
            globs = library.get("globs", library.get("roots", [target]))
            for glob in globs:
                if glob.endswith((".*", ".+")):
                    base = glob[:-2]
                    matched = {name for name in candidates if name.startswith(base + ".") or (glob.endswith(".*") and name == base)}
                else:
                    matched = {glob} if glob in candidates else set()
                if not matched:
                    raise RuntimeError("Default target glob has no source: " + glob)
                modules.update(matched)
        elif target in executables:
            item = executables[target]
            module = item.get("root", target)
            source = (item.get("srcDir", ".").rstrip("./") + "/" + module.replace(".", "/") + ".lean").lstrip("/")
            if source not in sources:
                raise RuntimeError("Executable root source is missing")
            modules.add(module)
            binaries.append("bin/" + target)
        else:
            raise RuntimeError("Unknown default target")
    return {"modules": sorted(modules), "required_files": sorted(["lib/lean/" + name.replace(".", "/") + suffix
            for name in modules for suffix in (".olean", ".ilean", ".trace")] +
            ["ir/" + name.replace(".", "/") + ".c" for name in modules] + binaries)}


def inspect_outputs(project, expected, phase):
    artifact_roots = {"project": project / ".lake/build"}
    if phase == "conagua":
        artifact_roots["Kraken"] = project / ".lake/packages/Kraken/.lake/build"
    inventories = {name: file_inventory(path) for name, path in artifact_roots.items()}
    missing = [name for name in expected["required_files"] if name not in inventories["project"] or inventories["project"][name]["bytes"] == 0]
    warnings = []
    expected_traces = {"lib/lean/" + name.replace(".", "/") + ".trace" for name in expected.get("modules", [])}
    for owner, root in artifact_roots.items():
        for name in inventories[owner]:
            if name.endswith(".trace"):
                trace = json.loads((root / name).read_text())
                if (not isinstance(trace, dict) or trace.get("schemaVersion") != "2025-09-10" or
                        not isinstance(trace.get("depHash"), str) or not re.fullmatch(r"[0-9a-f]{16}", trace["depHash"]) or
                        not isinstance(trace.get("inputs"), list) or "outputs" not in trace or not isinstance(trace.get("log"), list) or
                        not isinstance(trace.get("synthetic"), bool)):
                    raise RuntimeError("Missing or malformed fresh-build trace schema")
                if trace.get("synthetic", False):
                    raise RuntimeError("Fresh build unexpectedly contains restored/synthetic trace")
                if owner == "project" and name in expected_traces:
                    outputs = trace["outputs"]
                    if (not isinstance(outputs, dict) or not isinstance(outputs.get("m"), bool) or
                            not isinstance(outputs.get("o"), list) or not outputs["o"] or "i" not in outputs):
                        raise RuntimeError("Expected module trace lacks Lean artifact descriptions")
                    if outputs["m"]:
                        module = name[:-len(".trace")]
                        for suffix in (".olean.server", ".olean.private", ".ir.sig", ".ir"):
                            artifact = module + suffix
                            if artifact not in inventories[owner] or inventories[owner][artifact]["bytes"] == 0:
                                missing.append(artifact)
                for entry in trace.get("log", []):
                    if entry.get("level") in ("warning", "error"):
                        warnings.append({"package": owner, "trace": name, **entry})
    if phase == "conagua":
        cache = project / "_tmp/lake-cache-v2"
        if cache.exists() and any(path.name != "logs" for path in cache.iterdir()):
            raise RuntimeError("Unexpected artifact-cache outputs or maps after cold build")
        inventories["warning_log_store"] = file_inventory(cache)
        packages = project / ".lake/packages"
        if sorted(path.name for path in packages.iterdir()) != ["Kraken"]:
            raise RuntimeError("Dependency package set changed")
        empty_packages = safe_path(packages / "Kraken/.lake/packages")
    else:
        empty_packages = safe_path(project / ".lake/packages")
    if empty_packages.exists() and any(empty_packages.iterdir()):
        raise RuntimeError("A package with an empty pinned manifest acquired dependencies")
    return {"files": inventories, "missing_expected_files": missing, "warnings_and_errors": warnings}


def parent_runner_contract(repository, output, required_inputs):
    """A worker cannot launch unguarded or borrow another job's held lock."""
    parent = os.getppid()
    argv = (Path("/proc") / str(parent) / "cmdline").read_bytes().split(b"\0")
    argv = [os.fsdecode(value) for value in argv if value]
    position = 1
    while position < len(argv) and argv[position] in ("-I", "-B"):
        position += 1
    if position >= len(argv) or sha(Path(argv[position])) != RUNNER_SHA:
        raise RuntimeError("Direct parent must be the reviewed Linux job runner")
    if "--" not in argv[position + 1:]:
        raise RuntimeError("Explicit runner command separator required")
    arguments = argv[position + 1:argv.index("--", position + 1)]
    singletons = {"--cwd", "--evidence", "--timeout", "--rss-gib", "--reserve-gib", "--lock"}
    repeated = {"--input", "--output"}
    parsed = {}
    index = 0
    while index < len(arguments):
        name = arguments[index]
        if name not in singletons | repeated:
            raise RuntimeError("Only canonical full runner option names are permitted: " + name)
        if index + 1 >= len(arguments) or arguments[index + 1].startswith("--"):
            raise RuntimeError("Runner option requires a separate value: " + name)
        if name in singletons and name in parsed:
            raise RuntimeError("Duplicate runner singleton option: " + name)
        parsed.setdefault(name, []).append(arguments[index + 1])
        index += 2
    def option(name, default=None):
        return parsed[name][0] if name in parsed else default
    reserve = float(option("--reserve-gib", "2"))
    rss, timeout = float(option("--rss-gib", "nan")), float(option("--timeout", "nan"))
    if not all(math.isfinite(value) and value > 0 for value in (reserve, rss, timeout)) or reserve < 7:
        raise RuntimeError("Reviewed runner needs positive caps and at least7GiB reserve")
    lock = repository.parent / ".proof-linux/proof.lock"
    if Path(option("--lock", str(lock))).absolute() != lock:
        raise RuntimeError("Wrong shared proof lock")
    info = safe_path(lock).stat()
    expected_key = (os.major(info.st_dev), os.minor(info.st_dev), info.st_ino)
    owned = False
    for line in Path("/proc/locks").read_text().splitlines():
        fields = line.split()
        if len(fields) >= 6 and fields[1:4] == ["FLOCK", "ADVISORY", "WRITE"] and fields[4] == str(parent):
            major, minor, inode = fields[5].split(":")
            owned |= (int(major, 16), int(minor, 16), int(inode)) == expected_key
    if not owned:
        raise RuntimeError("Direct parent does not own the shared proof lock")
    required_outputs = {str(output / "phase.json"), str(output / "artifacts.json")}
    declared = set(parsed.get("--output", []))
    if not required_outputs.issubset(declared):
        raise RuntimeError("Runner must hash both worker receipt and artifact inventory")
    required_inputs = [*required_inputs, Path(argv[position]), Path(sys.executable)]
    inputs = {str(Path(value).resolve()) for value in parsed.get("--input", [])}
    if not {str(path.resolve()) for path in required_inputs}.issubset(inputs):
        raise RuntimeError("Runner must bind worker, source inventories and selected tool evidence")
    return {"parent_pid": parent, "runner_sha256": RUNNER_SHA, "reserve_gib": reserve, "rss_gib": rss, "timeout_seconds": timeout}


def compiler_wrapper(prefix, wrapper):
    wrapper.write_text("#!/bin/sh\nexec " + shlex.quote(str(prefix / "bin/clang")) + " --no-default-config -isystem " + shlex.quote(str(prefix / "include/clang")) + ' "$@"\n')
    wrapper.chmod(0o700)
    return sha(wrapper)


def build_environment(prefix, output, wrapper):
    return {"PATH": os.pathsep.join(map(str, [output / "bin", prefix / "bin", Path(sys.executable).parent, Path("/usr/bin"), Path("/bin")])),
            "HOME": str(output / "home"), "TMPDIR": str(output / "tmp"), "XDG_CACHE_HOME": str(output / "cache"),
            "XDG_CONFIG_HOME": str(output / "config"), "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
            "LEAN_NUM_THREADS": "1", "LAKE_COLD": "1", "LAKE_ARTIFACT_CACHE": "false", "LAKE_RESTORE_ARTIFACTS": "false",
            "LAKE_CACHE_DIR": str(output / "cache/lake"), "CLANG_NO_DEFAULT_CONFIG": "1", "CC": str(wrapper),
            "GIT_CONFIG_NOSYSTEM": "1", "PYTHONDONTWRITEBYTECODE": "1"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase", choices=PROFILES, required=True)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--proof-root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repository, proof, output = map(safe_path, (args.repository, args.proof_root, args.output))
    output.relative_to(proof / "native-core-attempts")
    output.mkdir(parents=True, exist_ok=False)
    record = {"schema": 1, "phase": args.phase, "full_port_complete": False, "proof_acceptance": False,
              "worker_sha256": sha(Path(__file__)), "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "scope": "Fresh pinned upstream default-target build only; no port correspondence acceptance",
              "status": "preflight", "commands": []}
    json_write(output / "phase.json", record)
    profile = PROFILES[args.phase]
    project = proof / "native-builds/v1" / profile["project"]
    native = proof / "native-tools"
    prefix = native / "lean" / profile["directory"]
    started, checked = False, False
    artifact = {"status": "not_started", "files": {}}
    try:
        source_evidence = repository / "verification/cloud/evidence/native-staging-v1"
        tool_evidence = repository / "verification/cloud/evidence/native-toolchain-v1" / INSTALL_DIRECTORY
        required_inputs = [Path(__file__), source_evidence / (profile["project"] + "-source-inventory.json"),
                           tool_evidence / "receipt.json", tool_evidence / (args.phase + "-inventory.json.gz")]
        if args.phase == "conagua":
            required_inputs.append(source_evidence / "kraken-source-inventory.json")
        record["runner"] = parent_runner_contract(repository, output, required_inputs)
        reject_overrides(os.environ)
        source = load_json_bytes(source_evidence / (profile["project"] + "-source-inventory.json"), profile["source_sha"])
        installation = load_json_bytes(tool_evidence / "receipt.json", INSTALL_RECEIPT_SHA)
        tools = load_json_bytes(tool_evidence / (args.phase + "-inventory.json.gz"), profile["tool_inventory_sha"], compressed=True)
        kraken = load_json_bytes(source_evidence / "kraken-source-inventory.json", KRAKEN["source_sha"]) if args.phase == "conagua" else None
        def sources_check():
            result = {"project": verify_source(project, source, profile)}
            if kraken is not None:
                result["Kraken"] = verify_source(project / ".lake/packages/Kraken", kraken, KRAKEN, False)
            if (project / "lean-toolchain").read_text().strip() != profile["toolchain"]:
                raise RuntimeError("Project toolchain differs")
            return result
        record["source_before"] = sources_check()
        require_fresh(project, args.phase)
        manifest = json.loads((project / "lake-manifest.json").read_text())
        if args.phase == "conleche" and manifest.get("packages") != []:
            raise RuntimeError("Unexpected con-leche dependency")
        if args.phase == "conagua":
            packages = manifest.get("packages", [])
            if len(packages) != 1 or packages[0].get("name") != "Kraken" or packages[0].get("rev") != KRAKEN["commit"] or packages[0].get("url") != KRAKEN["origin"]:
                raise RuntimeError("Con-agua package manifest differs")
            if json.loads((project / ".lake/packages/Kraken/lake-manifest.json").read_text()).get("packages") != []:
                raise RuntimeError("Unexpected Kraken transitive dependency")
        config = tomllib.loads((project / "lakefile.toml").read_text())
        expected = expected_targets(config, source, profile["targets"])
        record["expected_targets"] = profile["targets"]
        record["expected_artifacts"] = expected
        record["tool_before"] = verify_distribution(native, args.phase, profile, tools, installation)
        for name in ("home", "tmp", "cache", "config", "bin"):
            (output / name).mkdir()
        wrapper = output / "bin/cc"
        record["compiler_wrapper_sha256"] = compiler_wrapper(prefix, wrapper)
        environment = build_environment(prefix, output, wrapper)
        record["environment"] = environment
        record["lean_cc_unset_reason"] = "Lake's pinned InstallPath.lean says LEAN_CC overrides can break leanc; bundled compiler and libraries are fully bound, CLANG_NO_DEFAULT_CONFIG disables config."
        base_command = [str(prefix / "bin/lake")] if args.phase == "conleche" else [sys.executable, "-I", "-B", str(project / "scripts/lake")]
        record["status"] = "building"
        json_write(output / "phase.json", record)
        started = True
        for name, flags in (("build", ["--no-cache", "--rehash", "--verbose"]), ("freshness", ["--no-cache", "--no-build", "--rehash"])):
            command = base_command + flags + ["build", *profile["targets"]]
            with (output / (name + ".log")).open("x") as log:
                result = subprocess.run(command, cwd=project, env=environment, stdin=subprocess.DEVNULL,
                                        stdout=log, stderr=subprocess.STDOUT)
            record["commands"].append({"argv": command, "cwd": str(project), "exit_code": result.returncode,
                                       "log": name + ".log", "log_sha256": sha(output / (name + ".log"))})
            json_write(output / "phase.json", record)
            if result.returncode:
                raise RuntimeError(name + " command failed with exit " + str(result.returncode))
        artifact = inspect_outputs(project, expected, args.phase)
        if artifact["missing_expected_files"]:
            raise RuntimeError("Expected default-target outputs are missing")
        if any("sorry" in str(entry.get("message", "")).lower() and "declaration uses" in str(entry.get("message", "")).lower() for entry in artifact["warnings_and_errors"]):
            raise RuntimeError("Compiler reported an admitted declaration")
        record["warning_review_required"] = bool(artifact["warnings_and_errors"])
        record["source_after"] = sources_check()
        if record["source_after"] != record["source_before"]:
            raise RuntimeError("Source metadata changed during build, including possible edit/revert")
        record["tool_after"] = verify_distribution(native, args.phase, profile, tools, installation)
        if sha(wrapper) != record["compiler_wrapper_sha256"]:
            raise RuntimeError("Phase compiler wrapper changed")
        checked = True
        record["status"] = "default_build_passed_not_port_accepted"
    except BaseException as error:
        record["status"] = "failed"
        record["error"] = type(error).__name__ + ": " + str(error)
        raise
    finally:
        if started and not checked:
            for name, operation in (("source_after", sources_check), ("tool_after", lambda: verify_distribution(native, args.phase, profile, tools, installation))):
                try:
                    record[name] = operation()
                except BaseException as error:
                    record[name + "_error"] = type(error).__name__ + ": " + str(error)
            if artifact.get("status") == "not_started":
                try:
                    artifact = inspect_outputs(project, expected, args.phase)
                except BaseException as error:
                    artifact = {"status": "partial_inventory_failed", "error": type(error).__name__ + ": " + str(error)}
                    for owner, root in (("project", project / ".lake/build"), ("Kraken", project / ".lake/packages/Kraken/.lake/build")):
                        try:
                            artifact.setdefault("files", {})[owner] = file_inventory(root)
                        except BaseException as failure:
                            artifact[owner + "_inventory_error"] = type(failure).__name__ + ": " + str(failure)
        json_write(output / "artifacts.json", artifact)
        record["artifact_inventory_sha256"] = sha(output / "artifacts.json")
        record["finished_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        json_write(output / "phase.json", record)


if __name__ == "__main__":
    main()
