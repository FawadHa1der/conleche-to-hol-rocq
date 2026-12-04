#!/usr/bin/env python3
"""Source-only bound recipe and measured budget; never runs proof tools."""
import hashlib
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / "verification/cloud"
sys.path.insert(0, str(CLOUD))
import rebuild_hol_static32 as bound

sha = lambda path: hashlib.sha256(Path(path).read_bytes()).hexdigest()
contract, units, sources, expected, provenance, scopes = bound.source_contract(CLOUD)
proof = Path("/workspace/.proof-native")
prefix = proof / "opam/conleche-linux"
core = proof / "hol-linux-core-build-v3"
names = ("hol-linux-foundation-v1", "hol-linux-checker5-v1", "hol-linux-base32-v1", "hol-linux-base64-v1",
         "hol-linux-relational11-v1", "hol-linux-table21-v1", "hol-linux-checked-parts56-v1", "hol-linux-checked-parts4-v1", "hol-linux-static32-v1")
paths = [proof / name for name in names]
foundation, checker, base32, base64, relational, table21, checked56, previous, build = paths
assert sha(previous / "checked_parts4-result.json") == bound.CHECKED_PARTS4_RESULT_SHA
assert sha(previous / "checked_parts4-ledger.json") == bound.CHECKED_PARTS4_LEDGER_SHA
assert sha(bound.predecessor_review_path()) == bound.PREDECESSOR_ACTUAL_REVIEW_SHA
core_result = json.loads((core / "bootstrap-result.json").read_text())
recipe = bound.static32_recipe(prefix, core, *paths, core_result, contract, units, scopes)
timings = []
for stage, path in (("checker5", checker), ("base32", base32), ("base64", base64),
                    ("relational11", relational), ("table21", table21), ("checked_parts56", checked56), ("checked_parts4", previous)):
    result_path = path / (stage + "-result.json")
    result = json.loads(result_path.read_text())
    entry = result["commands"][-1]
    receipt_path = Path(entry["attempt"]) / "receipt.json"
    assert sha(receipt_path) == entry["receipt_sha256"]
    receipt = json.loads(receipt_path.read_text())
    assert receipt["status"] == "command_passed_not_proof_accepted" and receipt["exit_code"] == 0
    timings.append({"stage": stage, "result": str(result_path), "result_sha256": sha(result_path),
                    "receipt": str(receipt_path), "receipt_sha256": sha(receipt_path),
                    "elapsed_seconds": receipt["elapsed_seconds"],
                    "sampled_peak_group_rss_bytes": receipt["sampled_peak_group_rss_bytes"]})
assert timings[-1]["receipt_sha256"] == bound.PREDECESSOR_RUNTIME_RECEIPT_SHA
rate = max((timings[i + 1]["elapsed_seconds"] - timings[i]["elapsed_seconds"]) / count
           for i, count in enumerate((32, 64, 11, 21, 56, 4)))
estimate = timings[-1]["elapsed_seconds"] + 32 * rate
budget = max(720, math.ceil(estimate * 2 / 60) * 60)
assert recipe[-1]["seconds"] == bound.RUNTIME_SECONDS == budget == 840
flags = (("prefix", prefix), ("core-build", core), ("foundation-build", foundation), ("checker5-build", checker),
         ("base32-build", base32), ("base64-build", base64), ("relational11-build", relational),
         ("table21-build", table21), ("checked-parts56-build", checked56), ("checked-parts4-build", previous), ("build-dir", build),
         ("evidence", proof / "hol-linux-static32-evidence-v1"))
argv = ["python3", "-I", "-B", "-c",
        "import runpy,sys; sys.path.insert(0," + repr(str(CLOUD)) + "); runpy.run_path(" + repr(str(CLOUD / "rebuild_hol_static32.py")) + ",run_name='__main__')"]
for flag, value in flags:
    argv += ["--" + flag, str(value)]
argv += ["--execute"]
files = [CLOUD / "rebuild_hol_static32.py", CLOUD / "test_hol_static32.py",
         CLOUD / "static32_prestate.ml", CLOUD / "static32_ledger.ml", CLOUD / "review_hol_checked_parts4.py",
         bound.predecessor_review_path(), *provenance, *sources.values()]
plan = {
    "status": "source_only_static32_recipe_not_executed_pending_independent_review_and_root_scheduling",
    "full_port_complete": False, "proof_acceptance": False, "compiler_or_HOL_executed": False,
    "actual_checked_parts4_result_sha256": bound.CHECKED_PARTS4_RESULT_SHA,
    "actual_checked_parts4_ledger_sha256": bound.CHECKED_PARTS4_LEDGER_SHA,
    "actual_checked_parts4_strict_review_sha256": bound.PREDECESSOR_ACTUAL_REVIEW_SHA,
    "actual_checked_parts4_runtime_receipt_sha256": bound.PREDECESSOR_RUNTIME_RECEIPT_SHA,
    "accepted_fresh_mathematical_predecessor_prefix": 210,
    "prospective_fresh_mathematical_prefix_if_all_checks_pass": 242,
    "historical_reference_registry_before": 289, "historical_reference_registry_after_with_three_controls": 324,
    "historical_registry_identity_claimed": False,
    "source_units": [{"unit": unit, "source": str(sources[unit.lower() + ".ml"].relative_to(ROOT)),
                      "sha256": sha(sources[unit.lower() + ".ml"]), "recorded_compiler_opens": scopes[unit]} for unit in units],
    "expected_export_count": 137, "expected_export_ledger_sha256": bound.LEDGER_SHA,
    "expected_export_names": [row["name"] for row in expected],
    "source_and_helper_pins": {str(path.relative_to(ROOT)): sha(path) for path in files},
    "command_count": 38, "compile_count": 35, "linked_new_mathematical_units": 32,
    "same_process_complete_prior_prefix_replay": True,
    "exact_prior_export_and_state_ledger_comparison": True,
    "historical_ordered_compiler_opens_recovered": False,
    "compiler_scope_reconstruction": "Original ordered frontend opens filtered to available prior210 or earlier selected units; original explicit source opens unchanged. No extra support objects or full historical argv identity.",
    "complete_historical_compile_argv_or_object_interface_identity_claimed": False,
    "extra_support_sources_compiled_or_objects_linked": 0,
    "new_exports_require_empty_hypotheses_and_term_free_variables": True,
    "old_axioms_rewrites_definition_tail_and_registry_entries_preserved": True,
    "new_definition_delta_measured_at_runtime": True,
    "resource_policy": {"rss_cap_bytes": 1024 ** 3, "reserve_bytes": 7 * 1024 ** 3,
                        "compile_link_seconds": 90, "metadata_seconds": 30, "runtime_seconds": 840},
    "timing_rationale": {"actual_timings": timings, "largest_measured_seconds_per_added_unit": rate,
                         "thirty_two_unit_cumulative_projection_seconds": estimate,
                         "doubled_projection_rounded_up_to_minute_seconds": budget,
                         "prior_runtime_cap_seconds": 720,
                         "reason": "Use actual339.6076second predecessor and worst measured cohort increment per unit, project32 additional units, double and round up to a minute. Set840seconds before execution; keep1GiB RSS and7GiB reserve. Costs vary by theorem; timeout remains failure, never permission for an unreviewed retry."},
    "launch_argv": argv, "recipe": recipe,
    "required_before_root_launch": [
        "Actual checked_parts4 strict and independent raw corroborations must remain anchored to the same predecessor.",
        "Independently review the static32 source, timing/identity additions, tests, and exact38-command plan.",
        "Freeze all reviewed hashes and use fresh build/evidence paths in the exclusive serial slot.",
    ],
}
output = CLOUD / "static32-linux-plan-v1.json"
with output.open("x") as stream:
    json.dump(plan, stream, indent=2)
    stream.write("\n")
print(json.dumps({"plan_sha256": sha(output), "driver_sha256": sha(CLOUD / "rebuild_hol_static32.py"),
                  "runtime_seconds": budget, "commands": len(recipe), "exports": len(expected)}))
