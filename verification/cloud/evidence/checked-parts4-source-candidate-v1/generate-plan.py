#!/usr/bin/env python3
"""Metadata-only candidate with unobserved predecessor anchors left null."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / "verification/cloud"
sys.path.insert(0, str(CLOUD))
import rebuild_hol_checked_parts4 as candidate

sha = lambda path: hashlib.sha256(Path(path).read_bytes()).hexdigest()
assert candidate.CHECKED_PARTS56_RESULT_SHA is None
assert candidate.CHECKED_PARTS56_LEDGER_SHA is None
assert candidate.RUNTIME_SECONDS is None
contract, units, sources, expected, provenance, scopes = candidate.source_contract(CLOUD)
proof = Path("/workspace/.proof-native")
prefix = proof / "opam/conleche-linux"
core = proof / "hol-linux-core-build-v3"
paths = [proof / name for name in ("hol-linux-foundation-v1", "hol-linux-checker5-v1", "hol-linux-base32-v1",
    "hol-linux-base64-v1", "hol-linux-relational11-v1", "hol-linux-table21-v1", "hol-linux-checked-parts56-v1", "hol-linux-checked-parts4-v1")]
core_result = json.loads((core / "bootstrap-result.json").read_text())
recipe = candidate.checked_parts4_recipe(prefix, core, *paths, core_result, contract, units, scopes)
assert len(recipe) == 10 and recipe[-1]["seconds"] is None
plan = {
    "status": "source_only_checked_parts4_candidate_launch_refused_pending_actual_predecessor_and_budget",
    "full_port_complete": False, "proof_acceptance": False, "compiler_or_HOL_executed": False,
    "checked_parts56_result_sha256": None, "checked_parts56_ledger_sha256": None,
    "runtime_timeout_seconds": None, "launch_argv": None,
    "future_predecessor_requires": "Frozen strict checked_parts56 validator, actual completed result/ledger hashes and full growing receipt/source/kernel-state chain.",
    "historical_reference_registry_before": 282,
    "historical_reference_registry_after_with_three_controls": 289,
    "prospective_fresh_mathematical_prefix_before": 206,
    "prospective_fresh_mathematical_prefix_after": 210,
    "prospective_counts_are_not_actual_acceptance": True,
    "source_units": [{"unit": unit, "source": str(sources[unit.lower() + ".ml"].relative_to(ROOT)),
                      "sha256": sha(sources[unit.lower() + ".ml"]), "recorded_compiler_opens": scopes[unit]} for unit in units],
    "expected_export_count": 9, "historical_export_ledger_sha256": candidate.LEDGER_SHA,
    "expected_export_names": [row["name"] for row in expected],
    "source_and_helper_pins": {str(path.relative_to(ROOT)): sha(path) for path in [
        CLOUD / "rebuild_hol_checked_parts4.py", CLOUD / "test_hol_checked_parts4.py",
        CLOUD / "checked_parts4_prestate.ml", CLOUD / "checked_parts4_ledger.ml",
        CLOUD / "review_hol_checked_parts56.py", *provenance, *sources.values()]},
    "scope": {
        "historical_ordered_compiler_opens_recovered": True,
        "complete_historical_compile_argv_identity_claimed": False,
        "historical_object_or_interface_byte_identity_claimed": False,
        "extra_support_units_compiled_or_linked": 0,
        "old_complete_prefix_replayed_in_same_process": True,
        "exact_prior_ledger_comparison_required": True,
        "new_definition_count_measured_not_guessed": True,
        "new_exports_require_empty_hypotheses_and_term_free_variables": True,
        "ordered_axioms_rewrites_and_prior_definition_tail_preserved": True,
        "old_type_and_constant_entries_preserved": True,
    },
    "command_count_if_bound_and_reviewed": 10,
    "compile_count": 7,
    "recipe_with_unset_runtime_budget_not_executable": recipe,
    "resource_policy": {"rss_cap_bytes": 1024 ** 3, "reserve_bytes": 7 * 1024 ** 3,
                        "compile_link_seconds": 90, "metadata_seconds": 30, "runtime_seconds": None},
    "required_before_launch": [
        "Observe the root's terminal checked_parts56 command receipt and independent full actual audit.",
        "Preserve this null-anchor candidate; create a separately reviewed binding change using actual result and ledger hashes.",
        "Use measured cumulative checked_parts56 timing to justify the next finite runtime cap before launch.",
        "Rerun pure tests and independently review the final bound source, recipe, plan and exact scope.",
        "Root alone schedules any real compiler or proof execution in the serial slot.",
    ],
}
output = CLOUD / "checked-parts4-linux-candidate-plan-v1.json"
with output.open("x") as stream:
    json.dump(plan, stream, indent=2)
    stream.write("\n")
print(json.dumps({"candidate_plan_sha256": sha(output), "sources": 4, "exports": 9,
                  "commands": 10, "runtime_budget": None, "launch_argv": None}))
