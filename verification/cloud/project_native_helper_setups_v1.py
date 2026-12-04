"""Source-only projection of frozen helper closures; no actual setup validation.

Run only through the separately frozen retained-buffer launcher. All project
reads are inventory-pinned .lean/configuration sources. After retention, real
operations and every artifact/trace/actual-check interface are blocked.
"""
import sys
sys.dont_write_bytecode = True
import collections
import contextlib
import copy
import dataclasses
import fcntl
import functools
import hashlib
import io
import json
import math
import os
from pathlib import Path
import re
import socket
import subprocess
import tomllib
import types
from unittest.mock import patch


BASE = Path("/workspace/conleche-to-hol-rocq/verification/cloud")
SOURCE_BASE = Path("/workspace/.proof-native/native-builds/v1")
CONTROL_PINS = {
    "native_helper_artifact_contract_v2.py": "18bfac8d55c5d6bcacc35a387d743f16f82f7c84addf5a4995002d4fee081133",
    "native_helper_context_resolution_v1.py": "9cff444b94d77333f00a90c98e2c7f4a0358ce8679a6367f3a9150b63f1f485e",
    "native_helper_semantics_core_v2.py": "072ce3a995bcf0052df53a2e155a6cee70242ce0609eb04084cec14a1f1b108b",
    "native_helper_setup_trace_semantics_v3.py": "323b319f03907060fdc0c64ab4026d25c8ec7bd0265d30b8cacc58c2bb7160d4",
    "native-helper-build-transition-source-plan-v1.json": "e793785913b20e63a24bfc11f158649bc6ffbbf7f59b9753d9a90b023bf635d6",
    "evidence/native-helper-context-source-v1/calculation-reviewed-candidate.json": "ee2db94c2c47dc082fe310ce6167a8f180deebe3a11a6a058134bcdd4f63cf74",
    "native-helper-setup-trace-root-source-review-v3.json": "7e13458649e6b29172564d72830739341339208ab4bd88bb680fe49da6765e0b",
    "native-helper-setup-trace-independent-source-review-v3.json": "9733107aff0b2914a002f50dc0fc0b2143e38de72e6e6eb48bced0f5f815570e",
}
PACKAGE_SPECS = (
    ("conleche", "con-leche", "con-leche", "f088528b30af5e866ad998f6f78a4257b84cae267aa738c2b17aa9bf3a647c36"),
    ("conagua", "con-agua", "con-agua", "fdcb61b9a5433c409e8b70871ca791206855c9e514c558bd93ec33aae3e38e1b"),
    ("kraken", "con-agua/.lake/packages/Kraken", "kraken", "0d235d72f627ee4a6913f2b8f7c7cc501fe44e09b3c25a95ed8ed4ca95db96cb"),
)
WORKSPACES = (
    ("4.35.0", ("conleche",), "S1", "S2", 560,
     {"conleche": "/HYPOTHETICAL/con-leche"}),
    ("4.37.0-nightly-2026-10-20", ("conagua", "kraken"), "S3", "S4", 442,
     {"conagua": "/HYPOTHETICAL/con-agua", "kraken": "/HYPOTHETICAL/con-agua/.lake/packages/Kraken"}),
)
REAL_OPERATIONS = (
    "builtins.open", "io.open", "os.open", "os.stat", "os.lstat", "os.scandir",
    "os.listdir", "os.walk", "os.readlink", "os.access", "os.chdir", "os.mkdir",
    "os.makedirs", "os.remove", "os.unlink", "os.rmdir", "os.rename", "os.replace",
    "os.chmod", "os.chown", "os.utime", "os.link", "os.symlink",
    "subprocess.Popen", "subprocess.run", "subprocess.call", "subprocess.check_call",
    "subprocess.check_output", "os.system", "os.fork", "os.forkpty", "os.posix_spawn",
    "os.posix_spawnp", "os.kill", "os.killpg", "os.waitpid", "os.execv", "os.execve",
    "fcntl.flock", "fcntl.lockf", "socket.socket", "socket.create_connection",
)


class ProjectionError(ValueError):
    pass


def require(value, message):
    if not value:
        raise ProjectionError(message)


def digest(raw):
    require(type(raw) is bytes, "owned byte buffer required")
    return hashlib.sha256(raw).hexdigest()


def checked(raw, expected, label):
    require(digest(raw) == expected, "pinned source bytes changed: " + label)
    return raw


def relative(path):
    require(type(path) is str and not path.startswith("/") and "\\" not in path,
            "source-relative path required")
    require(all(x not in {"", ".", ".."} for x in path.split("/")), "unsafe source-relative path")
    require(all(ord(c) >= 32 and ord(c) != 127 for c in path), "unsafe source path characters")
    return path


def failure(error):
    # Avoid traceback/linecache helpers: they may reopen source after guards.
    frames, tb = [], error.__traceback__
    while tb is not None:
        frames.append({"file": tb.tb_frame.f_code.co_filename,
                       "function": tb.tb_frame.f_code.co_name, "line": tb.tb_lineno})
        tb = tb.tb_next
    return {"type": type(error).__name__, "message": str(error), "frames": frames}


def retain_inputs(executed_source, anchors):
    require(type(executed_source) is bytes and executed_source,
            "pinned retained-buffer launcher required")
    controls, packages = {}, {}

    def read(path, expected, role):
        raw = path.read_bytes()
        anchors.append({"path": str(path), "sha256": digest(raw), "expected_sha256": expected,
                        "bytes": len(raw), "role": role})
        return checked(raw, expected, str(path))

    for rel, sha in CONTROL_PINS.items():
        controls[rel] = read(BASE / relative(rel), sha, "frozen control/source")
    for key, rootrel, label, invsha in PACKAGE_SPECS:
        invpath = BASE / "evidence/native-staging-v1" / (label + "-source-inventory.json")
        invraw = read(invpath, invsha, "pinned source inventory")
        inventory = json.loads(invraw)
        require(type(inventory) is dict and all(type(v) is str and re.fullmatch(r"[0-9a-f]{64}", v)
                                               for v in inventory.values()), "inventory digest map")
        for rel in inventory:
            relative(rel)
        selected = sorted(p for p in inventory if p.endswith(".lean") or
                          p in {"lakefile.toml", "lake-manifest.json", "lean-toolchain"})
        require({"lakefile.toml", "lake-manifest.json", "lean-toolchain"} <= set(selected),
                "complete pinned package configuration required")
        buffers = {rel: read(SOURCE_BASE / rootrel / rel, inventory[rel], "retained project source/config")
                   for rel in selected}
        packages[key] = {"root": "STAGED/" + rootrel, "inventory": inventory,
                         "config": buffers["lakefile.toml"],
                         "sources": {p: b for p, b in buffers.items() if p.endswith(".lean")},
                         "retained_config": {p: buffers[p] for p in ("lake-manifest.json", "lean-toolchain")}}
    return controls, packages


def load_module(name, raw):
    module = types.ModuleType(name)
    module.__file__ = str(BASE / (name + ".py"))
    sys.modules[name] = module
    exec(compile(raw, module.__file__, "exec"), module.__dict__)
    return module


def context_rows(rows):
    output = {}
    for row in rows:
        key = tuple(row["key"])
        require(key not in output, "duplicate source context key")
        output[key] = {field: row[field] for field in ("key", "context", "source", "sha256")}
    return output


def project(controls, packages, forbidden_calls):
    def forbidden(label):
        def reject(*args, **kwargs):
            forbidden_calls.append(label)
            raise ProjectionError("prohibited source-projection operation: " + label)
        return reject

    results = []
    with contextlib.ExitStack() as guard:
        for name in REAL_OPERATIONS:
            guard.enter_context(patch(name, side_effect=forbidden(name)))
        catalog = load_module("native_helper_artifact_contract_v2", controls["native_helper_artifact_contract_v2.py"])
        load_module("native_helper_context_resolution_v1", controls["native_helper_context_resolution_v1.py"])
        load_module("native_helper_semantics_core_v2", controls["native_helper_semantics_core_v2.py"])
        semantics = load_module("native_helper_setup_trace_semantics_v3", controls["native_helper_setup_trace_semantics_v3.py"])
        guard.enter_context(patch.object(catalog, "artifact_registry", side_effect=forbidden("artifact_registry")))
        guard.enter_context(patch.object(semantics, "ToolFacts", side_effect=forbidden("ToolFacts")))
        for method in ("derive_trace", "derive_outputs", "check_trace", "check_setup", "_bytes", "_lean", "_platform"):
            guard.enter_context(patch.object(semantics.Semantics, method, side_effect=forbidden(method)))
        plan = json.loads(controls["native-helper-build-transition-source-plan-v1.json"])
        contexts = json.loads(controls["evidence/native-helper-context-source-v1/calculation-reviewed-candidate.json"])
        for version, keys, build, fresh, expected_count, roots in WORKSPACES:
            row = {"version": version, "phase_pair": [build, fresh], "hypothetical_roots": dict(roots),
                   "expected_context_count": expected_count, "projected_setups": [], "failures": []}
            results.append(row)
            try:
                inputs = {k: {field: copy.deepcopy(packages[k][field]) for field in ("root", "inventory", "config", "sources")}
                          for k in keys}
                source_catalog = catalog.Catalog(version, inputs, [])
                template, = [p for p in plan["phase_templates"] if p["state"] == build]
                rootpkg = template["project"]
                targets = []
                for name in template["target_names"]:
                    kind = ("executable" if (rootpkg, name) in source_catalog.executables else
                            "library" if (rootpkg, catalog.dotted(name)) in source_catalog.libraries else "module")
                    targets.append((rootpkg, kind, name))
                expected, = [w for w in contexts["workspaces"] if w["version"] == version]
                require([list(t) for t in targets] == expected["fixed_targets"], "literal target order/context pin mismatch")
                model = semantics.Semantics(version, inputs, targets, dict(roots),
                                            artifact_bytes=None, tool_facts=None, capabilities=None)
                require(model._tool_facts is None and model._capabilities is None and not model._artifact_bytes,
                        "actual/fixture artifact or capability facts must be absent")
                actual_rows = context_rows(model._resolution["module_contexts"])
                expected_rows = context_rows(expected["module_contexts"])
                require(len(expected_rows) == expected_count and actual_rows == expected_rows,
                        "exact source/context/hash closure mismatch")
                row.update(fixed_targets=[list(t) for t in targets], exact_source_context_closure_equal=True,
                           context_count=len(actual_rows), nonlocal_import_names=model._resolution["nonlocal_import_names"],
                           nonlocal_import_resolution_claimed=False)
                for key in sorted(model.modules):
                    module = model.modules[key]
                    entry = {"key": [key[0], ".".join(key[1])], "context": list(module.context),
                             "source": module.source, "sha256": digest(module.raw)}
                    try:
                        setup = model.derive_setup(key)
                        entry.update(setup=setup, source_display_path=model.source_path(key),
                                     setup_canonical_json_sha256=digest(json.dumps(setup, sort_keys=True,
                                         separators=(",", ":"), ensure_ascii=False).encode()))
                        row["projected_setups"].append(entry)
                    except Exception as error:
                        row["failures"].append({"source": entry, "error": failure(error)})
                projected = {(r["key"][0], r["key"][1]) for r in row["projected_setups"]}
                require(len(row["projected_setups"]) == expected_count and projected == set(expected_rows),
                        "not every selected source was projected exactly once")
                row["source_projection_complete"] = not row["failures"]
            except Exception as error:
                row["failures"].append({"error": failure(error)})
                row["source_projection_complete"] = False
    return results


def run(executed_source):
    report = {"schema": "native_helper_setup_source_projection_v1", "source_projection_only": True,
              "actual_roots": None, "actual_tool_facts": None, "actual_capabilities": None,
              "actual_artifact_bytes": None, "actual_registry": None,
              "actual_setup_trace_validation": False, "actual_jobs_audits_locks": False,
              "runtime_acceptance": False, "proof_acceptance": False, "full_port_complete": False,
              "workspaces": [], "failures": [], "forbidden_calls": [], "retained_inputs": [],
              "source_projection_complete": False}
    try:
        report["executed_projection_source_sha256"] = digest(executed_source)
        controls, packages = retain_inputs(executed_source, report["retained_inputs"])
        report["retained_lean_source_counts"] = {k: len(p["sources"]) for k, p in packages.items()}
        report["workspaces"] = project(controls, packages, report["forbidden_calls"])
        report["source_projection_complete"] = (not report["forbidden_calls"] and
            len(report["workspaces"]) == 2 and all(w["source_projection_complete"] for w in report["workspaces"]))
    except Exception as error:
        report["failures"].append(failure(error))
    return report
