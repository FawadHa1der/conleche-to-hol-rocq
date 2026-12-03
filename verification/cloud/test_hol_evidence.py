#!/usr/bin/env python3
"""Synthetic evidence-integrity tests; no process/proof execution is asserted."""
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hol_evidence
from linux_job import sha
from rebuild_hol_foundation import verify_core_result, verify_core_recipe
from bootstrap_hol import bootstrap_recipe


class EvidenceTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.exe = self.root / "fixture-executable"
        self.exe.write_text("not executed")
        self.source = self.root / "source.ml"
        self.source.write_text("source")
        self.output = self.root / "output.cmo"
        self.output.write_text("synthetic artifact")
        self.attempt = self.root / "attempt"
        self.attempt.mkdir()
        self.receipt = {"command": [str(self.exe)], "cwd": str(self.root),
                        "executable": {"path": str(self.exe), "sha256": sha(self.exe)},
                        "inputs": {str(self.source): sha(self.source)}, "expected_outputs": [str(self.output)],
                        "outputs": {str(self.output): sha(self.output)}, "runner_sha256": "runnerfixture",
                        "policy": {}, "status": "command_passed_not_proof_accepted", "exit_code": 0, "failure": None}
        (self.attempt / "request.json").write_text(json.dumps(self.receipt))
        for file in ("admission.json", "samples.jsonl", "final-memory.json"):
            (self.attempt / file).write_text("{}")
        (self.attempt / "command.log").write_text("fixture log")
        self.receipt["evidence_files"] = {p.name: sha(p) for p in self.attempt.iterdir()}
        self.refresh()

    def refresh(self):
        (self.attempt / "receipt.json").write_text(json.dumps(self.receipt))
        self.entry = hol_evidence.command_record("fixture", self.attempt, self.receipt)

    def test_complete_structural_evidence_fixture(self):
        self.assertEqual(hol_evidence.verify_command(self.entry, "runnerfixture")["exit_code"], 0)

    def test_missing_receipt(self):
        (self.attempt / "receipt.json").unlink()
        with self.assertRaises(FileNotFoundError):
            hol_evidence.verify_command(self.entry, "runnerfixture")

    def test_receipt_modified_after_pin(self):
        (self.attempt / "receipt.json").write_text("{}")
        with self.assertRaises(ValueError):
            hol_evidence.verify_command(self.entry, "runnerfixture")

    def test_forged_success_status(self):
        self.receipt["exit_code"] = 1
        self.refresh()
        with self.assertRaises(ValueError):
            hol_evidence.verify_command(self.entry, "runnerfixture")
        (self.root / "bootstrap-result.json").write_text(json.dumps({"status": "fresh_HOL_core_bootstrap_and_axiom_audit_passed", "commands": []}))
        with self.assertRaises(ValueError):
            verify_core_result(self.root)

    def test_missing_or_altered_evidence(self):
        (self.attempt / "command.log").write_text("changed")
        with self.assertRaises(ValueError):
            hol_evidence.verify_command(self.entry, "runnerfixture")

    def test_changed_artifact(self):
        self.output.write_text("changed")
        with self.assertRaises(ValueError):
            hol_evidence.verify_command(self.entry, "runnerfixture")

    def test_request_mismatch_despite_rehashed_receipt(self):
        self.receipt["command"] += ["unexpected argument"]
        self.refresh()
        with self.assertRaises(ValueError):
            hol_evidence.verify_command(self.entry, "runnerfixture")

    def test_wrong_runner(self):
        with self.assertRaises(ValueError):
            hol_evidence.verify_command(self.entry, "different-runner")

    def test_missing_declared_output(self):
        self.receipt["outputs"] = {}
        self.refresh()
        with self.assertRaises(ValueError):
            hol_evidence.verify_command(self.entry, "runnerfixture")

    def test_malformed_registries(self):
        for row in ("REG\t0\t62\t-1", "REG\t0\tff\t0", "REG\t0\tzz\t0", "REG\t0\t6\t0", "REG\t0\t62\t0\textra"):
            with self.subTest(row=row), self.assertRaises(ValueError):
                hol_evidence.registry_rows([row], "REG", True)
        with self.assertRaises(ValueError):
            hol_evidence.registry_rows(["REG\t0\t62\t0", "REG\t1\t62\t0"], "REG", True)
        with self.assertRaises(ValueError):
            hol_evidence.registry_rows(["REG\t0\t62\tff"], "REG", False)

    def test_unrelated_command_cannot_be_relabelled_as_core_compile(self):
        prefix = self.root / "toolchain"
        dirs = {n: prefix / "lib" / n for n in ("camlp5", "zarith", "camlp-streams")}
        stdlib = prefix / "lib/ocaml"
        rows = bootstrap_recipe(prefix, stdlib, dirs, self.root)
        entries = [{"label": r["label"], "command": r["command"], "cwd": str(self.root),
                    "outputs": {p: "fixture" for p in r["outputs"]}} for r in rows]
        result = {"prefix": str(prefix), "stdlib": str(stdlib), "package_dirs": {n: str(p) for n,p in dirs.items()}, "commands": entries}
        verify_core_recipe(result, self.root, prefix)
        for index in (0, 3, 6, 8):
            changed = copy.deepcopy(result)
            changed["commands"][index]["command"] = ["/bin/true"]
            with self.assertRaises(ValueError):
                verify_core_recipe(changed, self.root, prefix)

    def test_missing_prior_or_source_input_refused(self):
        receipts = [{"inputs": {"source": "a"}, "outputs": {"object": "b"}},
                    {"inputs": {"source": "a", "object": "b"}, "outputs": {"kernel": "c"}}]
        final = {"source": "a", "object": "b", "kernel": "c"}
        hol_evidence.verify_input_chain(receipts, final)
        for index, name in ((0, "source"), (1, "object"), (1, "source")):
            changed = copy.deepcopy(receipts)
            changed[index]["inputs"].pop(name)
            with self.assertRaises(ValueError):
                hol_evidence.verify_input_chain(changed, final)


if __name__ == "__main__":
    unittest.main()
