#!/usr/bin/env python3
"""Read-only corroboration of actual relational11 receipts and raw term ledger."""
import ast
import datetime
import hashlib
import io
import json
from pathlib import Path
import sys
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / "verification/cloud"
HERE = Path(__file__).parent
OUT = HERE / "relational11-actual-review-v1.json"
LOG = HERE / "relational11-validator-tests-v1.log"
assert not OUT.exists() and not LOG.exists()
sys.path.insert(0, str(CLOUD))
import review_hol_relational11 as review
import linux_job

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

pins = {
    "review_hol_relational11.py": "344a48f742c27ba601bdfe03467e398f457d2f3ba60121c24bd26476aba6e2cb",
    "test_review_hol_relational11.py": "1f7828417081304f945519dd980975192f3d919bf7b7de43d1595bf707228280",
    "rebuild_hol_relational11.py": "85a1de974e88ac337a31e9e4852aac24c1243c7c3cf867e8c8c0468f51be9c9d",
    "review_hol_base64.py": "8518967a96afbc2a0fc71d8c4de66056b8e0cc89c3879db2babe4958ed3328a8",
    "linux_job.py": "d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6",
}
for name, digest in pins.items():
    assert sha(CLOUD / name) == digest, name
native = Path("/workspace/.proof-native")
paths = [native / name for name in ("hol-linux-core-build-v3", "opam/conleche-linux", "hol-linux-foundation-v1",
    "hol-linux-checker5-v1", "hol-linux-base32-v1", "hol-linux-base64-v1", "hol-linux-relational11-v1")]
build = paths[-1]
assert sha(build / "relational11-result.json") == "bb29b68faff2ea4d4ab87fa3ec37aeb3e0d080e4cc76490f3e3deb60d6edcc62"
assert sha(build / "relational11-ledger.json") == "fc7cad211f9370089fe071554d51b6f2aa27e8b21875b0de618421aa971a5762"
stream = io.StringIO()
with mock.patch.object(linux_job, "run", side_effect=AssertionError("proof launch forbidden")), \
    mock.patch.object(linux_job.fcntl, "flock", side_effect=AssertionError("proof lock forbidden")), \
    mock.patch.object(linux_job.subprocess, "Popen", side_effect=AssertionError("child process forbidden")):
    suite = unittest.TestSuite([
        unittest.defaultTestLoader.discover(str(CLOUD), pattern="test_hol_*.py"),
        unittest.defaultTestLoader.discover(str(CLOUD), pattern="test_review_hol_relational11.py"),
    ])
    outcome = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    assert outcome.wasSuccessful(), stream.getvalue()
    result, ledger, receipts = review.verify_relational11_result(*paths)
assert len(receipts) == 17 and len(ledger["exports"]) == 22
assert {k: len(v) for k, v in ledger["terms"].items()} == {"AXIOM": 3, "DEFINITION": 1242, "REWRITE": 34}
assert ledger["new_definitions_observed"] == 20

# Independently read the raw runtime text without importing its audit parser.
raw_path = Path(result["replay_attempt"]) / "command.log"
raw_lines = raw_path.read_text().splitlines()
pass_line = "CLOUD_RELATIONAL11_PASS exports=22 axioms=3 definitions=1242 rewrites=34 new_definitions=20"
assert raw_lines[-1] == pass_line and raw_lines.count(pass_line) == 1
assert raw_lines.count("[NATIVE RELATIONAL11 EXPORT AUDIT PASS] closed_exports=22 exactly_three_source_axioms=true") == 1
exports = [line[len("[NATIVE RELATIONAL11 EXPORT] "):].split() for line in raw_lines if line.startswith("[NATIVE RELATIONAL11 EXPORT] ")]
expected_path = ROOT / "verification/logs/hol-native-relational11-export-ledger-v1.json"
assert sha(expected_path) == review.relational.LEDGER_SHA
expected = json.loads(expected_path.read_text())
assert exports == [[row["name"], row["conclusion_hex"]] for row in expected]
closed = [line.split("\t")[1:] for line in raw_lines if line.startswith("CLOUD_RELATIONAL11_CLOSED\t")]
assert closed == [[row["name"], "0", "0"] for row in expected]

# Reuse only the frozen independent decoder class, not its report side effects.
decoder_path = HERE / "decode_foundation_expected.py"
assert sha(decoder_path) == "a030ee8d1d950fbad9b9fbd02ba3f8c1876ae2056ca003e63ad9c40fd84e72d1"
classes = [n for n in ast.parse(decoder_path.read_text()).body if isinstance(n, ast.ClassDef) and n.name == "Decoder"]
assert len(classes) == 1
namespace = {}
exec(compile(ast.Module(body=classes, type_ignores=[]), str(decoder_path), "exec"), namespace)
Decoder = namespace["Decoder"]
sys.setrecursionlimit(10000)

def rows(marker):
    return [line.split("\t")[1:] for line in raw_lines if line.startswith(marker + "\t")]

types = {}
for index, row in enumerate(rows("CLOUD_RELATIONAL11_TYPE")):
    assert len(row) == 3 and row[0] == str(index)
    name = bytes.fromhex(row[1]).decode("ascii")
    assert name not in types
    types[name] = int(row[2])
    assert types[name] >= 0
constants = {}
for index, row in enumerate(rows("CLOUD_RELATIONAL11_CONSTANT")):
    assert len(row) == 3 and row[0] == str(index)
    name = bytes.fromhex(row[1]).decode("ascii")
    assert name not in constants
    text = bytes.fromhex(row[2]).decode("ascii")
    parser = Decoder(text)
    constants[name] = parser.ty()
    assert parser.i == len(text)

def check_type(ty):
    if ty[0] == "var":
        return
    assert ty[0] == "con" and ty[1] in types and len(ty[2]) == types[ty[1]]
    for arg in ty[2]:
        check_type(arg)

def instance(schema, actual, subst=None):
    subst = {} if subst is None else subst
    if schema[0] == "var":
        if schema[1] in subst:
            assert subst[schema[1]] == actual
        else:
            subst[schema[1]] = actual
    else:
        assert actual[:2] == schema[:2] and len(actual[2]) == len(schema[2])
        for left, right in zip(schema[2], actual[2]):
            instance(left, right, subst)

for ty in constants.values():
    check_type(ty)

class RegisteredDecoder(Decoder):
    def ty(self):
        ty = super().ty()
        check_type(ty)
        return ty
    def term(self):
        position = self.i
        answer = super().term()
        if self.text[position] == "c":
            name_reader = Decoder(self.text[position + 1:])
            name = name_reader.atom()
            assert name in constants
            instance(constants[name], answer[0])
        return answer

def decoded_term(encoded, expected_free):
    text = bytes.fromhex(encoded).decode("ascii")
    parser = RegisteredDecoder(text)
    ty, free, _ = parser.term()
    assert parser.i == len(text) and ty == ("con", "bool", ()) and len(free) == expected_free

for name, encoded in exports:
    decoded_term(encoded, 0)
state = {kind: [] for kind in ("AXIOM", "DEFINITION", "REWRITE")}
for kind, index, hypotheses, free, encoded in rows("CLOUD_RELATIONAL11_TERM"):
    assert int(index) == len(state[kind]) and hypotheses == "0" and int(free) >= 0
    decoded_term(encoded, int(free))
    state[kind].append((free, encoded))
assert {k: len(v) for k, v in state.items()} == {"AXIOM": 3, "DEFINITION": 1242, "REWRITE": 34}
old_state = {kind: [] for kind in state}
for kind, index, hypotheses, free, encoded in rows("CLOUD_BASE64_TERM"):
    assert int(index) == len(old_state[kind]) and hypotheses == "0"
    old_state[kind].append((free, encoded))
assert state["AXIOM"] == old_state["AXIOM"] and state["REWRITE"] == old_state["REWRITE"]
assert state["DEFINITION"][20:] == old_state["DEFINITION"]
for suffix in ("TYPE", "CONSTANT"):
    assert {tuple(r[1:]) for r in rows("CLOUD_BASE64_" + suffix)} <= {tuple(r[1:]) for r in rows("CLOUD_RELATIONAL11_" + suffix)}

sample_count = 0
for entry, receipt in zip(result["commands"], receipts):
    attempt = Path(entry["attempt"])
    admission = json.loads((attempt / "admission.json").read_text())
    samples = [json.loads(line) for line in (attempt / "samples.jsonl").read_text().splitlines()]
    final = json.loads((attempt / "final-memory.json").read_text())
    assert admission["effective_headroom_bytes"] >= 8 * 1024 ** 3
    assert receipt["sampled_peak_group_rss_bytes"] == max([0] + [sum(p["rss_bytes"] for p in row["members"]) for row in samples])
    assert receipt["minimum_headroom_bytes"] == min([admission["effective_headroom_bytes"]] + [row["memory"]["effective_headroom_bytes"] for row in samples])
    for row in samples:
        sample_count += 1
        assert row["memory"]["effective_headroom_bytes"] >= 7 * 1024 ** 3
        assert sum(p["rss_bytes"] for p in row["members"]) <= 1024 ** 3
        assert all(p["pgrp"] == receipt["leader"]["pid"] for p in row["members"])
        assert row["elapsed_seconds"] <= receipt["policy"]["timeout_seconds"]
    assert [r["path"] for r in admission["cgroups"]] == [r["path"] for r in final["cgroups"]]
    for before, after in zip(admission["cgroups"], final["cgroups"]):
        for event in ("oom", "oom_kill"):
            assert after["events"].get(event, 0) == before["events"].get(event, 0)

for name, digest in pins.items():
    assert sha(CLOUD / name) == digest, name
with LOG.open("x") as stream_out:
    stream_out.write(stream.getvalue())
report = {
    "recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "status": "actual_relational11_receipt_source_raw_export_state_and_resource_audit_passed",
    "reviewer": "/root/hol_audit/relational_review", "review_script_sha256": sha(__file__), "reviewed_source_sha256": pins,
    "result_sha256": sha(build / "relational11-result.json"), "ledger_sha256": sha(build / "relational11-ledger.json"),
    "raw_runtime_log_sha256": sha(raw_path), "command_count": len(receipts), "input_inventory_entries": len(result["inputs"]),
    "exact_export_count": len(exports), "state_counts": {k: len(v) for k, v in state.items()},
    "new_definitions_observed": 20, "type_count": len(types), "constant_count": len(constants),
    "all_actual_export_and_state_terms_independently_decoded": True,
    "all_actual_term_applications_types_freevars_and_registered_symbol_instances_checked": True,
    "ordered_prior_axioms_rewrites_definition_tail_and_registries_preserved": True,
    "same_process_full_base64_and_prior_ledgers_verified": True,
    "full_source_object_executable_receipt_chain_verified": True,
    "receipt_sha256": [r["receipt_sha256"] for r in result["commands"]],
    "resource_samples_independently_checked": sample_count,
    "maximum_sampled_group_rss_bytes": max(r["sampled_peak_group_rss_bytes"] for r in receipts),
    "minimum_headroom_bytes": min(r["minimum_headroom_bytes"] for r in receipts),
    "runtime_elapsed_seconds": receipts[-1]["elapsed_seconds"],
    "synthetic_unittest_count": outcome.testsRun, "synthetic_log_sha256": sha(LOG),
    "compiler_or_HOL_invoked_by_reviewer": False, "proof_lock_acquired_by_reviewer": False,
    "historical_mathematical_compile_argv_recovered": False,
    "full_port_complete": False, "port_proof_acceptance": False,
    "scope": "Actual fresh 129-unit mathematical prefix verified. No historical registry446 identity, stage2, end-to-end correspondence or full-port completion claim.",
}
with OUT.open("x") as stream_out:
    json.dump(report, stream_out, indent=2)
    stream_out.write("\n")
print(json.dumps({k: report[k] for k in ("status", "command_count", "exact_export_count", "state_counts", "new_definitions_observed", "resource_samples_independently_checked", "synthetic_unittest_count")}))
