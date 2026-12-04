#!/usr/bin/env python3
"""Source-only table21 review; prior actual evidence is read without execution."""
import ast
import datetime
import hashlib
import io
import json
import math
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / "verification/cloud"
HERE = Path(__file__).parent
OUT = HERE / "table21-source-review-v1.json"
LOG = HERE / "table21-synthetic-tests-v1.log"
assert not OUT.exists() and not LOG.exists()
sys.path.insert(0, str(CLOUD))
import rebuild_hol_table21 as target
import linux_job

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

pins = {
    "rebuild_hol_table21.py": "ca43064f4187001f5493bbdfc4f1af6b9960b751d66e9f3168dc356863ddd7ae",
    "table21_prestate.ml": "d80a901ea5628406a3d49a89ab6808284b35c878ab14c6cf7091cc3d67a93f4f",
    "table21_ledger.ml": "66f1ae266c1d5aaef69e5e6882ba916b0e81fbb17c5c931f39394a775d3c6a37",
    "test_hol_table21.py": "5a0e8b280745916509b642af160b0f148a30e74db8d8e448a20cce354b1105b7",
    "table21-linux-plan-v1.json": "6a5f95877a8d55d120526dde0c14f917928f1f763edcead0e63512ac79cfcc77",
    "review_hol_relational11.py": "344a48f742c27ba601bdfe03467e398f457d2f3ba60121c24bd26476aba6e2cb",
    "test_review_hol_relational11.py": "1f7828417081304f945519dd980975192f3d919bf7b7de43d1595bf707228280",
    "linux_job.py": "d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6",
}
for name, digest in pins.items():
    assert sha(CLOUD / name) == digest, name
plan = json.loads((CLOUD / "table21-linux-plan-v1.json").read_text())
assert not plan["proof_acceptance"] and not plan["full_port_complete"]
for name, digest in {**plan["pinned_historical_inputs"], **plan["new_driver_and_helpers"]}.items():
    assert sha(ROOT / name) == digest
    if name in plan["pinned_historical_inputs"]:
        original = subprocess.check_output(["git", "show", "385e64f150e4ddb0a415c9cd060a5988fcdbda72:" + name], cwd=ROOT)
        assert hashlib.sha256(original).hexdigest() == digest
catalog, prior_units, units, sources, expected, provenance, scopes = target.source_contract(CLOUD)
selection = json.loads((ROOT / "verification/logs/hol-native-table21-selection-v1.json").read_text())
records = {row["unit"]: row for row in selection["records"]}
assert units == selection["topological_order"] and len(units) == len(set(units)) == 21
assert len(sources) == 24 and len(expected) == len({row["name"] for row in expected}) == 122
support_path = CLOUD / "hol-compile-support-manifest-v2.json"
assert sha(support_path) == "20542c3442f177dffd50d6d26b440af671664c600f824abe1e67cdb15ee79ff1"
support = json.loads(support_path.read_text())
support_rows = {row["unit"]: row for row in support["compile_support_sources"]}
available = set(catalog["load_order"][:118]) | set(prior_units) | {"Hol_loader", "Hol_fast"}
scope_checks, source_pins = [], {}
for position, unit in enumerate(units):
    source = ROOT / "hol-light" / (unit.lower() + ".ml")
    digest = sha(source)
    assert digest == records[unit]["source_sha256"]
    original = subprocess.check_output(["git", "show", "385e64f150e4ddb0a415c9cd060a5988fcdbda72:" + str(source.relative_to(ROOT))], cwd=ROOT)
    assert hashlib.sha256(original).hexdigest() == digest
    source_pins[str(source.relative_to(ROOT))] = digest
    assert set(re.findall(r"^open\s+([A-Z]\w*)", source.read_text(), re.M)) == set(records[unit]["source_open_dependencies"])
    assert set(records[unit]["source_open_dependencies"]) <= available
    assert {u for u in records[unit]["descriptor"]["required_initializers"] if not u.startswith("Stdlib")} <= available
    if position < 18:
        scope = support_rows[unit]["command_line_open_scope"]
        namespace = support["namespace_scopes"][scope["group"]]
        original_opens = namespace["base_opens"] + namespace["append_order"][:scope["prior_units_count"]]
        assert hashlib.sha256(json.dumps(original_opens, separators=(",", ":")).encode()).hexdigest() == support_rows[unit]["ordered_opens_json_sha256"]
        assert scopes[unit] == [name for name in original_opens if name in available]
        scope_checks.append({"unit": unit, "basis": "filtered_recovered_original_order", "original_open_count": len(original_opens),
            "fresh_open_count": len(scopes[unit]), "omitted_unavailable_interfaces": [name for name in original_opens if name not in available]})
    else:
        receipt = json.loads((ROOT / "verification/logs" / Path(records[unit]["original_receipt"]).name).read_text())
        if unit == "Source_table_field_laws":
            compilation = next(row for row in receipt["rebuilt"] if row["unit"] == unit)
        else:
            assert len(receipt["fresh_compilations"]) == 1
            compilation = receipt["fresh_compilations"][0]
        assert compilation["unit"] == unit and compilation["source_sha256"] == digest
        command = compilation["command"]
        recorded_opens = [command[index + 1] for index, arg in enumerate(command) if arg == "-open"]
        assert scopes[unit] == recorded_opens
        scope_checks.append({"unit": unit, "basis": "historical_compile_command_order", "fresh_opens": recorded_opens})
    assert set(scopes[unit]) <= available
    available.add(unit)
assert [row["unit"] for row in plan["source_units"]] == units
for row in plan["source_units"]:
    assert row["sha256"] == source_pins[row["source"]]
    assert row["fresh_compiler_opens"] == scopes[row["unit"]]
assert plan["namespace"]["historical_mathematical_argv_identity_claimed"] is False
assert plan["namespace"]["extra_support_sources_compiled"] == plan["namespace"]["extra_support_objects_linked"] == 0

auditor = ROOT / "verification/logs/hol-native-table21-export-audit-v1.ml"
bindings = re.findall(r'List\.map \(fun \(name,th\) -> \("([^"\n]+)\." \^ name,th\)\) (\w+)\.(\w+);', auditor.read_text())
assert [name for name, _, _ in bindings] == units
assert all(name == module for name, module, _ in bindings)
assert [row["name"] for row in expected] == [unit + "." + name for unit in units for name in records[unit]["exports"]]
for unit, _, array in bindings:
    assert array == records[unit]["export_array"]
    assert re.search(r"\blet\s+" + re.escape(array) + r"\b", (ROOT / "hol-light" / (unit.lower() + ".ml")).read_text())
decoder_path = HERE / "decode_foundation_expected.py"
assert sha(decoder_path) == "a030ee8d1d950fbad9b9fbd02ba3f8c1876ae2056ca003e63ad9c40fd84e72d1"
classes = [node for node in ast.parse(decoder_path.read_text()).body if isinstance(node, ast.ClassDef) and node.name == "Decoder"]
namespace = {}
exec(compile(ast.Module(body=classes, type_ignores=[]), str(decoder_path), "exec"), namespace)
sys.setrecursionlimit(10000)
for row in expected:
    assert row["hypotheses"] == []
    raw = bytes.fromhex(row["conclusion_hex"])
    assert hashlib.sha256(raw).hexdigest() == row["conclusion_sha256"]
    parser = namespace["Decoder"](raw.decode("ascii"))
    ty, free, _ = parser.term()
    assert parser.i == len(raw) and ty == ("con", "bool", ()) and not free

native = Path("/workspace/.proof-native")
prefix, core = native / "opam/conleche-linux", native / "hol-linux-core-build-v3"
foundation, checker = native / "hol-linux-foundation-v1", native / "hol-linux-checker5-v1"
base32, base64 = native / "hol-linux-base32-v1", native / "hol-linux-base64-v1"
prior, build = native / "hol-linux-relational11-v1", native / "hol-linux-table21-v1"
core_result = json.loads((core / "bootstrap-result.json").read_text())
recipe = target.table21_recipe(prefix, core, foundation, checker, base32, base64, prior, build, core_result, catalog, prior_units, units, scopes)
assert recipe == plan["recipe"] and len(recipe) == 27
assert [row["label"] for row in recipe] == ["compile_Table21_prestate", *["compile_" + unit for unit in units],
    "compile_Native_table21_export_audit", "compile_Table21_ledger", "link", "objinfo", "table21_replay"]
assert "-pp" not in recipe[0]["command"]
for unit, row in zip(units, recipe[1:22]):
    command = row["command"]
    assert [command[index + 1] for index, arg in enumerate(command) if arg == "-open"] == scopes[unit]
    assert "-pp" in command
assert "-pp" in recipe[22]["command"] and "-pp" in recipe[23]["command"]
old_recipe = target.relational.relational11_recipe(prefix, core, foundation, checker, base32, base64, prior, core_result, catalog, prior_units)
objects = [value for value in recipe[-3]["command"] if value.endswith(".cmo")]
assert objects == [value for value in old_recipe[-3]["command"] if value.endswith(".cmo")] + [str(build / "table21_prestate.cmo")] + [str(build / (unit.lower() + ".cmo")) for unit in units] + [str(build / "native_table21_export_audit.cmo"), str(build / "table21_ledger.cmo")]
assert [row["seconds"] for row in recipe] == [90] * 25 + [30, 480]
timing = plan["timing_rationale"]
times = {}
for row in timing["actual_timings"]:
    assert sha(row["receipt"]) == row["receipt_sha256"] and sha(row["result"]) == row["result_sha256"]
    receipt = json.loads(Path(row["receipt"]).read_text())
    assert receipt["status"] == "command_passed_not_proof_accepted" and receipt["exit_code"] == 0 and receipt["failure"] is None
    assert receipt["elapsed_seconds"] == row["elapsed_seconds"] and receipt["sampled_peak_group_rss_bytes"] == row["sampled_peak_group_rss_bytes"]
    times[row["stage"]] = row["elapsed_seconds"]
increment = max((times["base32"] - times["checker5"]) / 32, (times["base64"] - times["base32"]) / 64,
    (times["relational11"] - times["base64"]) / 11)
projection = times["relational11"] + 21 * increment
assert timing["maximum_observed_seconds_per_added_unit"] == increment
assert timing["estimated_cumulative_seconds_for_21_additional_units"] == projection
assert math.ceil(2 * projection / 60) * 60 == timing["double_estimate_rounded_up_to_minute_seconds"] == 480
assert plan["execution_contract"]["runtime_timeout_seconds"] == 480
assert plan["execution_contract"]["rss_cap_bytes"] == 1024 ** 3
assert plan["execution_contract"]["effective_memory_reserve_bytes"] == 7 * 1024 ** 3

gate_checks = []
with tempfile.TemporaryDirectory(prefix="hol-table21-source-review-") as temporary:
    temp = Path(temporary)
    args = ["table21"]
    for name in ("prefix", "core-build", "foundation-build", "checker5-build", "base32-build", "base64-build", "relational11-build"):
        path = temp / name
        path.mkdir()
        args += ["--" + name, str(path)]
    args += ["--build-dir", str(temp / "new"), "--evidence", str(temp / "evidence"), "--execute"]
    with mock.patch.object(sys, "argv", args), mock.patch.object(linux_job, "run", side_effect=AssertionError("proof launch forbidden")) as launch:
        try:
            target.main()
        except FileNotFoundError:
            gate_checks.append("missing_predecessor_result_refused_before_staging")
        else:
            raise AssertionError("missing predecessor admitted")
        launch.assert_not_called()
        assert not (temp / "new").exists() and not (temp / "evidence").exists()
    (temp / "relational11-build/relational11-result.json").write_text('{"status":"fake_success"}')
    with mock.patch.object(sys, "argv", args), mock.patch.object(linux_job, "run", side_effect=AssertionError("proof launch forbidden")) as launch:
        try:
            target.main()
        except ValueError as error:
            assert "predecessor identity" in str(error)
            gate_checks.append("wrong_predecessor_result_refused_before_staging")
        else:
            raise AssertionError("wrong predecessor admitted")
        launch.assert_not_called()
        assert not (temp / "new").exists() and not (temp / "evidence").exists()

stream = io.StringIO()
with mock.patch.object(linux_job, "run", side_effect=AssertionError("proof launch forbidden")), \
    mock.patch.object(linux_job.fcntl, "flock", side_effect=AssertionError("proof lock forbidden")), \
    mock.patch.object(linux_job.subprocess, "Popen", side_effect=AssertionError("child process forbidden")):
    suite = unittest.TestSuite([unittest.defaultTestLoader.loadTestsFromName("test_hol_table21"),
        unittest.defaultTestLoader.loadTestsFromName("test_review_hol_relational11")])
    outcome = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    assert outcome.wasSuccessful(), stream.getvalue()
    previous, actual_ledger, receipts = target.verify_predecessor(core, prefix, foundation, checker, base32, base64, prior)
assert len(receipts) == 17 and len(actual_ledger["exports"]) == 22
assert sha(prior / "relational11-result.json") == plan["relational11_result_sha256"]
assert sha(prior / "relational11-ledger.json") == plan["relational11_ledger_sha256"]
for name, digest in pins.items():
    assert sha(CLOUD / name) == digest, name
with LOG.open("x") as stream_out:
    stream_out.write(stream.getvalue())
report = {
    "recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "status": "table21_source_recipe_review_cleared_with_actual_relational11_predecessor_verified",
    "review_script_sha256": sha(__file__), "reviewed_source_sha256": pins,
    "historical_source_pins": source_pins, "all21_source_and7_metadata_pins_match_starting_commit": True,
    "historical_export_ledger_sha256": target.LEDGER_SHA, "historical_auditor_sha256": target.OLD_AUDITOR_SHA,
    "original_namespace_manifest_sha256": sha(support_path), "compiler_scope_checks": scope_checks,
    "historical_export_array_bindings": bindings, "expected122_encodings_typechecked_bool_and_closed": True,
    "source_count": 21, "export_count": 122, "prospective_command_count": 27,
    "runtime_object_order_checked": objects, "same_process_full_previous_ledger_equality_enforced": True,
    "source_runtime_dependency_closure_checked": True, "extra_support_objects_linked": 0,
    "historical_mathematical_argv_identity_claimed": False,
    "namespace_limitation": "First18 namespaces omit unavailable historical opens while preserving original relative order; full historical CMI closure/argv and object identity are not claimed. Compilation can reveal unresolved requirements and must fail/preserve evidence before a separately reviewed retry.",
    "timing_rationale_verified": timing, "runtime_timeout_seconds": 480,
    "synthetic_unittest_count": outcome.testsRun, "synthetic_log_sha256": sha(LOG), "extra_prelaunch_checks": gate_checks,
    "actual_relational11_predecessor": {"result_sha256": sha(prior / "relational11-result.json"),
        "ledger_sha256": sha(prior / "relational11-ledger.json"), "verified_commands": len(receipts),
        "exports": len(actual_ledger["exports"]), "state_counts": {kind: len(rows) for kind, rows in actual_ledger["terms"].items()}},
    "compiler_or_HOL_invoked_by_reviewer": False, "proof_lock_acquired_by_reviewer": False,
    "actual_table21_executed": False, "proof_acceptance": False, "full_port_complete": False,
    "scope": "Conditional source clearance for fresh table21 replay; prospective mathematical prefix150 only, not historical registry446 identity, stage2 or end-to-end completion.",
}
with OUT.open("x") as stream_out:
    json.dump(report, stream_out, indent=2)
    stream_out.write("\n")
print(json.dumps({key: report[key] for key in ("status", "source_count", "export_count", "prospective_command_count", "synthetic_unittest_count", "actual_table21_executed")}))
