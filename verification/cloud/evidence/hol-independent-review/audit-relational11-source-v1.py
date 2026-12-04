#!/usr/bin/env python3
"""Independent relational11 source/recipe review; no compiler or HOL launch."""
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
OUT = HERE / "relational11-source-review-v1.json"
LOG = HERE / "relational11-synthetic-tests-v1.log"
assert not OUT.exists() and not LOG.exists()
sys.path.insert(0, str(CLOUD))
import rebuild_hol_relational11 as target
import review_hol_base64 as review
import linux_job

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

pins = {
    "rebuild_hol_relational11.py": "85a1de974e88ac337a31e9e4852aac24c1243c7c3cf867e8c8c0468f51be9c9d",
    "review_hol_base64.py": "8518967a96afbc2a0fc71d8c4de66056b8e0cc89c3879db2babe4958ed3328a8",
    "relational11_prestate.ml": "d80a901ea5628406a3d49a89ab6808284b35c878ab14c6cf7091cc3d67a93f4f",
    "relational11_ledger.ml": "f0265c2594b63a7206e06968f8f50fccbf25ebcf02851ab2c294ed20cd5f070f",
    "test_hol_relational11.py": "9a43f836c3185f21a55d2256d8eb58409a20f74cfc293644c1147f214d281d17",
    "relational11-linux-plan-v1.json": "a491f239f32162dccfb16929e0fffdb4a74483de66f2ba9b7806da3c2f5dd595",
    "rebuild_hol_base64.py": "8385edc373f4660fb963c5ce99b30d49af89ef6162da0b05baa949316181434a",
    "linux_job.py": "d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6",
}
for name, digest in pins.items():
    assert sha(CLOUD / name) == digest, name
plan = json.loads((CLOUD / "relational11-linux-plan-v1.json").read_text())
assert not plan["full_port_complete"] and not plan["proof_acceptance"]
for name, digest in {**plan["pinned_historical_inputs"], **plan["new_driver_and_helpers"]}.items():
    assert sha(ROOT / name) == digest, name
    if name in plan["pinned_historical_inputs"]:
        original = subprocess.check_output(["git", "show", "385e64f150e4ddb0a415c9cd060a5988fcdbda72:" + name], cwd=ROOT)
        assert hashlib.sha256(original).hexdigest() == digest, name
selection = json.loads((ROOT / "verification/logs/hol-native-relational11-selection-v1.json").read_text())
catalog, units, sources, expected, provenance = target.source_contract(CLOUD)
assert units == selection["topological_order"]
assert len(units) == len(set(units)) == 11
assert len(expected) == len({row["name"] for row in expected}) == 22
assert len(sources) == 14
records = {r["unit"]: r for r in selection["records"]}
source_pins = {}
source_opens = {}
available = set(catalog["load_order"][:118]) | {"Hol_loader", "Hol_fast"}
for unit in units:
    source = ROOT / "hol-light" / (unit.lower() + ".ml")
    digest = sha(source)
    assert digest == records[unit]["source_sha256"]
    original = subprocess.check_output(["git", "show", "385e64f150e4ddb0a415c9cd060a5988fcdbda72:" + str(source.relative_to(ROOT))], cwd=ROOT)
    assert hashlib.sha256(original).hexdigest() == digest
    opens = re.findall(r"^open\s+([A-Z]\w*)", source.read_text(), re.M)
    assert set(opens) == set(records[unit]["source_open_dependencies"])
    assert set(opens) <= available
    assert {x for x in records[unit]["descriptor"]["required_initializers"] if not x.startswith("Stdlib")} <= available
    old_receipt = ROOT / "verification/logs" / Path(records[unit]["original_receipt"]).name
    old = json.loads(old_receipt.read_text())
    assert old["target_objects"][unit][".ml"] == digest
    source_pins[str(source.relative_to(ROOT))] = digest
    source_opens[unit] = opens
    available.add(unit)
assert plan["source_units"] == [{"unit": u, "source": "hol-light/" + u.lower() + ".ml", "sha256": records[u]["source_sha256"],
    "source_open_dependencies": records[u]["source_open_dependencies"],
    "historical_required_initializers": records[u]["descriptor"]["required_initializers"]} for u in units]
auditor = ROOT / "verification/logs/hol-native-relational11-export-audit-v1.ml"
bindings = re.findall(r'List\.map \(fun \(name,th\) -> \("([^"\n]+)\." \^ name,th\)\) (\w+)\.(\w+);', auditor.read_text())
assert [name for name, _, _ in bindings] == units
assert all(name == module for name, module, _ in bindings)
assert [r["name"].split(".", 1)[1] for r in expected] == selection["ordered_exports"]
assert [r["name"] for r in expected] == [unit + "." + name for unit in units for name in records[unit]["exports"]]
for unit, _, array in bindings:
    assert array == records[unit]["export_array"]
    assert re.search(r"\blet\s+" + re.escape(array) + r"\b", (ROOT / "hol-light" / (unit.lower() + ".ml")).read_text())
decoder_path = HERE / "decode_foundation_expected.py"
assert sha(decoder_path) == "a030ee8d1d950fbad9b9fbd02ba3f8c1876ae2056ca003e63ad9c40fd84e72d1"
decoder_ast = ast.parse(decoder_path.read_text())
classes = [n for n in decoder_ast.body if isinstance(n, ast.ClassDef) and n.name == "Decoder"]
assert len(classes) == 1
namespace = {}
exec(compile(ast.Module(body=classes, type_ignores=[]), str(decoder_path), "exec"), namespace)
sys.setrecursionlimit(10000)
for row in expected:
    assert row["hypotheses"] == []
    encoded = bytes.fromhex(row["conclusion_hex"])
    assert hashlib.sha256(encoded).hexdigest() == row["conclusion_sha256"]
    parser = namespace["Decoder"](encoded.decode("ascii"))
    ty, free, _ = parser.term()
    assert parser.i == len(encoded) and ty == ("con", "bool", ()) and not free

boundary_path = ROOT / plan["namespace"]["historical_interface_boundary"]
assert sha(boundary_path) == plan["namespace"]["historical_interface_boundary_sha256"]
boundary = json.loads(boundary_path.read_text())
import_counts = {row["unit"]: {k: len(v) for k, v in row["imports"].items()} for row in boundary["original_import_tables"]}
assert set(import_counts) == set(units)
assert min(v["cmo"] for v in import_counts.values()) == 1220
assert max(v["cmo"] for v in import_counts.values()) == 1230
assert plan["namespace"]["historical_mathematical_argv_recovered"] is False
assert plan["namespace"]["fresh_fixed_opens"] == ["Hol_loader", "Hol_fast"]
assert plan["historical_sequence"] == {"old_registry_before": 185, "old_registry_after": 199,
    "claims_fresh_registry_identity": False, "next_cohort_after_relational11": "table21",
    "fresh_project_prefix_before": 118, "fresh_project_prefix_if_passed": 129}

native = Path("/workspace/.proof-native")
prefix, core = native / "opam/conleche-linux", native / "hol-linux-core-build-v3"
foundation, checker = native / "hol-linux-foundation-v1", native / "hol-linux-checker5-v1"
base32, prior, build = native / "hol-linux-base32-v1", native / "hol-linux-base64-v1", native / "hol-linux-relational11-v1"
core_result = json.loads((core / "bootstrap-result.json").read_text())
recipe = target.relational11_recipe(prefix, core, foundation, checker, base32, prior, build, core_result, catalog, units)
assert recipe == plan["recipe"] and len(recipe) == 17
assert [r["label"] for r in recipe] == ["compile_Relational11_prestate", *["compile_" + u for u in units],
    "compile_Native_relational11_export_audit", "compile_Relational11_ledger", "link", "objinfo", "relational11_replay"]
assert "-pp" not in recipe[0]["command"]
for row in recipe[1:12]:
    argv = row["command"]
    assert [argv[i + 1] for i, x in enumerate(argv) if x == "-open"] == ["Hol_loader", "Hol_fast"]
    assert "-pp" in argv
assert "-pp" in recipe[12]["command"] and "-pp" in recipe[13]["command"]
old_recipe = target.base64.base64_recipe(prefix, core, foundation, checker, base32, prior, core_result,
    catalog["load_order"][:17], catalog["load_order"][22:54], catalog["load_order"][54:118])
old_objects = [s for s in old_recipe[-3]["command"] if s.endswith(".cmo")]
objects = [s for s in recipe[-3]["command"] if s.endswith(".cmo")]
assert objects == old_objects + [str(build / "relational11_prestate.cmo")] + [str(build / (u.lower() + ".cmo")) for u in units] + [str(build / "native_relational11_export_audit.cmo"), str(build / "relational11_ledger.cmo")]
assert [r["seconds"] for r in recipe] == [90] * 15 + [30, 480]
assert recipe[-1]["command"] == [str(prefix / "bin/ocamlrun"), str(build / "relational11.byte")]
timing = plan["timing_rationale"]
measurements = {}
for row in timing["actual_timings"]:
    assert sha(row["result"]) == row["result_sha256"]
    assert sha(row["receipt"]) == row["receipt_sha256"]
    receipt = json.loads(Path(row["receipt"]).read_text())
    assert receipt["status"] == "command_passed_not_proof_accepted" and receipt["exit_code"] == 0 and receipt["failure"] is None
    assert receipt["elapsed_seconds"] == row["elapsed_seconds"]
    assert receipt["sampled_peak_group_rss_bytes"] == row["sampled_peak_group_rss_bytes"]
    measurements[row["stage"]] = row["elapsed_seconds"]
increment = max((measurements["base32"] - measurements["checker5"]) / 32,
    (measurements["base64"] - measurements["base32"]) / 64)
projection = measurements["base64"] + 11 * increment
assert timing["maximum_observed_seconds_per_added_unit"] == increment
assert timing["estimated_cumulative_seconds_for_11_additional_units"] == projection
assert timing["double_estimate_rounded_up_to_minute_seconds"] == math.ceil(2 * projection / 60) * 60 == 420
assert timing["retained_predecessor_runtime_budget_seconds"] == 480
assert plan["execution_contract"]["rss_cap_bytes"] == 1024 ** 3
assert plan["execution_contract"]["effective_memory_reserve_bytes"] == 7 * 1024 ** 3

gate_checks = []
with tempfile.TemporaryDirectory(prefix="hol-relational11-review-") as temporary:
    temp = Path(temporary)
    for name in ("core", "prefix", "foundation", "checker", "base32", "base64"):
        (temp / name).mkdir()
    (temp / "core/bootstrap-result.json").write_text("{}\n")
    boundary_record = {"status": "fresh_base64_exact419_exports_and_state_extension_passed", "full_port_complete": False,
        "port_proof_acceptance": False, "historical_registry_identity_claimed": False, "core_build": str(temp / "core"),
        "foundation_build": str(temp / "foundation"), "checker5_build": str(temp / "checker"), "base32_build": str(temp / "base32"), "prefix": str(temp / "prefix")}
    for field, value in (("status", "not_passed"), ("full_port_complete", True), ("port_proof_acceptance", True),
        ("historical_registry_identity_claimed", True), ("core_build", "/wrong"), ("foundation_build", "/wrong"),
        ("checker5_build", "/wrong"), ("base32_build", "/wrong"), ("prefix", "/wrong")):
        changed = {**boundary_record, field: value}
        (temp / "base64/base64-result.json").write_text(json.dumps(changed))
        with mock.patch.object(review.base32_review, "verify_base32_result", return_value=({}, {}, [])):
            try:
                review.verify_base64_result(temp / "core", temp / "prefix", temp / "foundation", temp / "checker", temp / "base32", temp / "base64")
            except ValueError as error:
                assert str(error) == "invalid base64 acceptance boundary or predecessor linkage"
                gate_checks.append("rejected_base64_" + field)
            else:
                raise AssertionError("invalid base64 boundary accepted: " + field)
    args = ["relational11", "--prefix", str(temp / "prefix"), "--core-build", str(temp / "core"),
        "--foundation-build", str(temp / "foundation"), "--checker5-build", str(temp / "checker"),
        "--base32-build", str(temp / "base32"), "--base64-build", str(temp / "base64"),
        "--build-dir", str(temp / "new"), "--evidence", str(temp / "evidence"), "--execute"]
    with mock.patch.object(sys, "argv", args), mock.patch.object(linux_job, "run", side_effect=AssertionError("proof launch forbidden")) as launch:
        try:
            target.main()
        except ValueError as error:
            assert "predecessor identity" in str(error)
            gate_checks.append("wrong_actual_base64_identity_refused_before_staging")
        else:
            raise AssertionError("unaccepted base64 reached staging")
        launch.assert_not_called()
        assert not (temp / "new").exists() and not (temp / "evidence").exists()

stream = io.StringIO()
with mock.patch.object(linux_job, "run", side_effect=AssertionError("proof launch forbidden")), \
    mock.patch.object(linux_job.fcntl, "flock", side_effect=AssertionError("proof lock forbidden")), \
    mock.patch.object(linux_job.subprocess, "Popen", side_effect=AssertionError("child process forbidden")):
    suite = unittest.defaultTestLoader.discover(str(CLOUD), pattern="test_hol_*.py")
    outcome = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    assert outcome.wasSuccessful(), stream.getvalue()
    previous, actual_ledger, receipts = target.verify_predecessor(core, prefix, foundation, checker, base32, prior)
assert len(receipts) == 70 and len(actual_ledger["exports"]) == 419
assert {k: len(v) for k, v in actual_ledger["terms"].items()} == {"AXIOM": 3, "DEFINITION": 1222, "REWRITE": 34}
assert sha(prior / "base64-result.json") == target.BASE64_RESULT_SHA == plan["base64_result_sha256"]
assert sha(prior / "base64-ledger.json") == target.BASE64_LEDGER_SHA == plan["base64_ledger_sha256"]
for name, digest in pins.items():
    assert sha(CLOUD / name) == digest, name
with LOG.open("x") as output:
    output.write(stream.getvalue())
report = {
    "recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "status": "relational11_source_review_cleared_with_actual_base64_predecessor_corroborated_read_only",
    "review_script_sha256": sha(__file__), "reviewed_source_sha256": pins,
    "historical_source_pins": source_pins, "all_historical_source_and_metadata_pins_match_starting_commit": True,
    "historical_export_ledger_sha256": target.LEDGER_SHA, "historical_export_auditor_sha256": target.OLD_AUDITOR_SHA,
    "historical_export_array_bindings": bindings, "expected22_encodings_typechecked_boolean_term_closed": True,
    "exact_source_opens": source_opens, "source_and_runtime_dependencies_closed_in_selected_order": True,
    "historical_mathematical_compile_argv_recovered": False,
    "fresh_command_line_opens": ["Hol_loader", "Hol_fast"],
    "historical_interface_import_counts": import_counts,
    "historical_interface_boundary_sha256": sha(boundary_path),
    "namespace_scope": "Fresh reconstruction only. Historical interface imports do not determine original command-line opens. Generic verify.sh includes six selected older modules under cumulative frontend scope but omits the five later relational modules; no selected mathematical argv/helper was recovered from Git or checkpoints.",
    "source_count": 11, "exact_export_count": 22, "prospective_command_count": 17,
    "runtime_object_order_checked": objects, "replay_timeout_seconds": 480,
    "timeout_rationale_verified": timing,
    "synthetic_unittest_count": outcome.testsRun, "synthetic_log_sha256": sha(LOG),
    "additional_prelaunch_and_boundary_checks": gate_checks,
    "actual_base64_readonly_corroboration": {"result_sha256": sha(prior / "base64-result.json"),
        "ledger_sha256": sha(prior / "base64-ledger.json"), "commands_verified": len(receipts), "exact_exports": len(actual_ledger["exports"]),
        "state_terms": {k: len(v) for k, v in actual_ledger["terms"].items()}, "new_definitions_observed": actual_ledger["new_definitions_observed"],
        "prior_base32_checker5_foundation_ledgers_exactly_preserved": True,
        "receipt_sha256": [r["receipt_sha256"] for r in previous["commands"]]},
    "compiler_or_HOL_invoked_by_reviewer": False, "proof_lock_acquired_by_reviewer": False,
    "actual_relational11_executed": False, "proof_acceptance": False, "full_port_complete": False,
    "scope": "Conditional source clearance for a controlled fresh replay; no original CMO/CMI/argv identity, historical registry446 reconstruction, stage2 or full-port acceptance.",
}
with OUT.open("x") as output:
    json.dump(report, output, indent=2)
    output.write("\n")
print(json.dumps({k: report[k] for k in ("status", "source_count", "exact_export_count", "prospective_command_count", "synthetic_unittest_count", "actual_relational11_executed")}))
