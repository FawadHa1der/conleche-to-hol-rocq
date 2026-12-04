"""Guarded pure fixtures; synthetic Conagua summaries are never actual audits."""
import sys
sys.dont_write_bytecode = True
import ast
import copy
import hashlib
import json
from pathlib import Path, PurePosixPath
import types
import unittest
from unittest.mock import patch
import subprocess
import fcntl
import io
import os

BASE = Path(__file__).resolve().parent


def load(name, expected=None):
    path = BASE / (name + ".py"); raw = path.read_bytes()
    if expected and hashlib.sha256(raw).hexdigest() != expected:
        raise RuntimeError("source pin changed")
    m = types.ModuleType(name); m.__file__ = str(path); sys.modules[name] = m
    exec(compile(raw, str(path), "exec"), m.__dict__)
    return m


P = load("native_followon_protocol_v1", "f6ae07ce209123cdcf7daf26965cd8810f33b6d4694a730616f7d65e9b20f73c")
B = load("native_helper_staging_plan_builder_v1")
CONLECHE = (BASE / "evidence/native-conleche-actual-review-v2/actual-audit.json").read_bytes()
if hashlib.sha256(CONLECHE).hexdigest() != B.CONLECHE_AUDIT["sha256"]:
    raise RuntimeError("saved standalone audit bytes changed")
contract = (BASE / "native_helper_stage_contract_v1.py").read_bytes()
if hashlib.sha256(contract).hexdigest() != "84559942a3000d2c50d71c43147222d889b50e62601bfd291e2a104b894d7575":
    raise RuntimeError("frozen contract changed")
core = (BASE / "build_native_lean_core.py").read_bytes()
if hashlib.sha256(core).hexdigest() != "f858d008d70dd93310332ecf31040f1ac9b18c3e8d22e1cbef8e898c65c4af88":
    raise RuntimeError("frozen profile source changed")
anchor_raw = (BASE / "native-helper-staging-plan-builder-source-anchors-v1.json").read_bytes()
if hashlib.sha256(anchor_raw).hexdigest() != "cd6eac81904b00db441315dc27a9189d8bb390f6cf495dee1eec6adabd9e264c":
    raise RuntimeError("saved source anchor bytes changed")
source_anchors = json.loads(anchor_raw)


def literals(raw, names):
    return {target.id: ast.literal_eval(node.value) for node in ast.parse(raw).body if isinstance(node, ast.Assign)
            for target in node.targets if isinstance(target, ast.Name) and target.id in names}


contract_data = literals(contract, {"FROZEN", "NEW_FILES", "TARGETS"})
core_data = literals(core, {"PROFILES", "KRAKEN", "INSTALL_DIRECTORY", "INSTALL_RECEIPT_SHA"})


class FakePath(PurePosixPath):
    # The one runtime validator path-resolution operation is modeled only for
    # this pure schema fixture; it performs no filesystem lookup.
    def resolve(self):
        return self


fnames = {"stage_policy", "descriptor", "metadata_inputs", "validate_plan", "worker_argv", "inputs", "outputs", "runner_argv"}
nodes = [node for node in ast.parse(contract).body if isinstance(node, ast.FunctionDef) and node.name in fnames]
if len(nodes) != len(fnames):
    raise RuntimeError("contract function set differs")
SCHEMA = {"require": B.require, "Path": FakePath, "sys": types.SimpleNamespace(executable=B.PYTHON["path"]),
          "r": types.SimpleNamespace(absolute=lambda x: FakePath(B.absolute(x)),
                                     protocol=types.SimpleNamespace(digest=P.digest), LOCK=FakePath(B.LOCK)),
          "ROOT": FakePath(B.ROOT), "CLOUD": FakePath(B.CLOUD), "PLANS": FakePath(B.PLANS),
          "RUNS": FakePath(B.RUNS), "JOBS": FakePath(B.JOBS), "TARGETS": copy.deepcopy(B.TARGETS),
          "GIT": FakePath("/usr/bin/git"), "re": __import__("re"),
          "FROZEN": contract_data["FROZEN"], "NEW_FILES": contract_data["NEW_FILES"],
          "SOURCE": FakePath(B.CLOUD + "/evidence/native-staging-v1"),
          "TOOLS": FakePath(B.CLOUD + "/evidence/native-toolchain-v1/" + core_data["INSTALL_DIRECTORY"]),
          "core": types.SimpleNamespace(INSTALL_RECEIPT_SHA=core_data["INSTALL_RECEIPT_SHA"]),
          "profile": lambda name: core_data["KRAKEN"] if name == "Kraken" else core_data["PROFILES"][name],
          "sha": lambda path: source_anchors["metadata_inputs"][str(path)],
          "origins": lambda: {name: FakePath(path) for name, path in B.ORIGINS.items()}}
exec(compile(ast.Module(body=nodes, type_ignores=[]), "frozen-contract-pure-schema", "exec"), SCHEMA)


def fixture():
    # This deliberately fabricated value exercises only the pure shape gate.
    # It is never written as an actual report or used to run staging/audits.
    ca = json.loads(CONLECHE)
    ca.update(schema="native_conagua_completed_phase_audit_v1",
              review_script_sha256=P.AUDITOR_SHA["conagua"], exact_default_targets=P.TARGETS["conagua"],
              receipt=B.PROOF + "/native-core-jobs-v1/conagua/SYNTHETIC/receipt.json",
              receipt_sha256="a" * 64, phase_sha256="b" * 64, artifacts_sha256="c" * 64,
              kraken_sources_manifest_and_outputs_checked=True, cold_cache_layout_checked=True)
    raw = json.dumps(ca, sort_keys=True).encode()
    audits = {"conleche": {"descriptor": copy.deepcopy(B.CONLECHE_AUDIT), "raw": CONLECHE},
              "conagua": {"descriptor": {"path": B.CLOUD + "/evidence/SYNTHETIC-ONLY-conagua-audit.json",
                                           "sha256": hashlib.sha256(raw).hexdigest()}, "raw": raw}}
    controls = {name: copy.deepcopy(B.PYTHON) if name == "python" else {"path": path, "sha256": "d" * 64}
                for name, path in B.CONTROL_PATHS.items()}
    configs = {name: {"path": path + "/.git/config", "sha256": "e" * 64} for name, path in B.ORIGINS.items()}
    return controls, configs, audits


class PureTests(unittest.TestCase):
    def setUp(self):
        self.patches = []
        for target in ("builtins.open", "io.open", "os.open", "os.stat", "os.lstat", "os.scandir", "os.listdir",
                       "os.walk", "os.readlink", "os.mkdir", "os.makedirs", "os.unlink", "os.rename",
                       "subprocess.Popen", "subprocess.run", "subprocess.call", "subprocess.check_output",
                       "os.system", "os.fork", "os.posix_spawn", "os.kill", "os.waitpid", "fcntl.flock", "fcntl.lockf"):
            p = patch(target, side_effect=AssertionError("forbidden real operation: " + target))
            p.start(); self.patches.append(p)
        self.addCleanup(lambda: [p.stop() for p in reversed(self.patches)])

    def rejects(self, call):
        with self.assertRaises((ValueError, TypeError, KeyError)):
            call()

    def test_current_candidate_is_incomplete_and_nonlaunchable(self):
        c = B.candidate()
        self.assertIsNone(c["default_audits"]["conagua"])
        self.assertIsNone(c["default_terminals"]["conagua"])
        for key in ("stage_plan", "stage_plan_sha256", "runner_argv", "preflight_argv", "completed_stage_audit_argv",
                    "destination_absence_observed"):
            self.assertIsNone(c[key])
        self.assertIs(c["launchable"], False)
        self.assertEqual(c["policy_proposal"], SCHEMA["stage_policy"]())
        for name in ("git", "git_core", "shell"):
            self.assertIsNone(c["planned_controls"][name]["sha256"])

    def test_missing_conagua_and_system_bindings_fail_before_plan(self):
        controls, configs, audits = fixture()
        for missing in (None, {"conleche": audits["conleche"]}, {**audits, "conagua": None}):
            self.rejects(lambda missing=missing: B.assemble("test", controls, configs, missing))
        for name in ("git", "git_core", "shell"):
            altered = copy.deepcopy(controls); altered[name]["sha256"] = None
            self.rejects(lambda altered=altered: B.assemble("test", altered, configs, audits))
        self.rejects(lambda: B.assemble("test", controls, {}, audits))

    def test_complete_synthetic_plan_matches_frozen_schema_and_argv(self):
        bundle = B.assemble("synthetic-only", *fixture())
        plan = bundle["plan"]; path = bundle["plan_path"]; digest = bundle["plan_sha256"]
        self.assertEqual(hashlib.sha256(bundle["plan_bytes"]).hexdigest(), digest)
        self.assertEqual(json.loads(bundle["plan_bytes"]), plan)
        self.assertEqual(B.METADATA_INPUTS, SCHEMA["metadata_inputs"]())
        self.assertEqual(SCHEMA["validate_plan"](plan, path, digest), (FakePath(plan["run"]), FakePath(plan["evidence"])))
        self.assertEqual(bundle["runner_argv"], SCHEMA["runner_argv"](plan, path, digest))
        self.assertEqual(len(plan["inputs"]), 27)
        self.assertEqual(bundle["runner_argv"].count("--input"), 28)
        self.assertEqual(bundle["runner_argv"].count("--output"), 2)
        for flag in ("launchable", "execution_authorization", "resource_caps_approved", "actual_prerequisites_replayed",
                     "helper_builds_started", "proof_acceptance", "full_port_complete"):
            self.assertIs(bundle[flag], False)

    def test_changed_summary_bytes_or_digest_rejected(self):
        for phase in ("conleche", "conagua"):
            controls, configs, audits = fixture(); audits[phase]["raw"] += b" "
            self.rejects(lambda: B.assemble("test", controls, configs, audits))

    def test_wrong_phase_schema_warnings_or_missing_freshness_rejected(self):
        for edit in ({"schema": "source_review_only"}, {"warnings": ["warning"]},
                     {"fresh_traces_and_no_build_rehash_command_checked": 1},
                     {"kraken_sources_manifest_and_outputs_checked": False}):
            controls, configs, audits = fixture(); raw = json.loads(audits["conagua"]["raw"]); raw.update(edit)
            raw = json.dumps(raw).encode(); audits["conagua"]["raw"] = raw
            audits["conagua"]["descriptor"]["sha256"] = hashlib.sha256(raw).hexdigest()
            self.rejects(lambda: B.assemble("test", controls, configs, audits))

    def test_control_paths_origin_paths_and_run_escape_rejected(self):
        for run_id in ("../bad", "A", "bad/child", "", "a" * 97):
            self.rejects(lambda run_id=run_id: B.candidate(run_id))
        controls, configs, audits = fixture(); controls["git"]["path"] = "/tmp/git"
        self.rejects(lambda: B.assemble("test", controls, configs, audits))
        controls, configs, audits = fixture(); configs["Kraken"]["path"] += "/../config"
        self.rejects(lambda: B.assemble("test", controls, configs, audits))

    def test_completed_receipt_canonical_phase_gate(self):
        controls, configs, audits = fixture(); a = json.loads(audits["conagua"]["raw"])
        for path in (B.PROOF + "/native-core-jobs-v1/conagua/receipt.json",
                     B.PROOF + "/native-core-jobs-v1/conleche/fake/receipt.json",
                     B.PROOF + "/native-core-jobs-v1/conagua/fake/other.json"):
            a["receipt"] = path; raw = json.dumps(a).encode()
            audits["conagua"]["raw"] = raw; audits["conagua"]["descriptor"]["sha256"] = hashlib.sha256(raw).hexdigest()
            self.rejects(lambda: B.assemble("test", controls, configs, audits))

    def test_v2_external_anchor_and_legacy_input_are_distinct(self):
        bundle = B.assemble("synthetic-only", *fixture())
        self.assertEqual(bundle["completed_stage_auditor"], B.AUDITOR_V2)
        self.assertNotIn(B.AUDITOR_V2["path"], bundle["plan"]["inputs"])
        self.assertEqual(bundle["plan"]["inputs"][B.CLOUD + "/review_native_helper_stage_v1.py"],
                         "a9595dd05fd76c43429ec9d9e8bafb5293abf4bcfa17b708e97a319b3be9bd22")
        self.assertIsNone(bundle["completed_stage_audit_argv"])

    def test_input_and_output_values_are_owned(self):
        controls, configs, audits = fixture(); bundle = B.assemble("synthetic-only", controls, configs, audits)
        before = bundle["plan_bytes"]
        controls.clear(); configs.clear(); audits.clear()
        self.assertEqual(bundle["plan_bytes"], before)
        bundle["plan"]["targets"]["conleche"].append("mutated")
        self.assertEqual(B.assemble("synthetic-only", *fixture())["plan_bytes"], before)
        self.assertNotIn("mutated", B.candidate()["targets"]["conleche"])


if __name__ == "__main__":
    unittest.main()
