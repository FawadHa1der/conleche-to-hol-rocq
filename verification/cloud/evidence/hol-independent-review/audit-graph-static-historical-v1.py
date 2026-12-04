"""Read-only historical receipt classification; never launches a proof tool."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[4]
OUT = Path(__file__).with_name("graph-static-historical-review-v1.json")
PINS = {
    "hol-actual-fifth-law-audit-v1.json": "77453c9df5f2d0ff375fa5d9a9a7e7655862c40340a8d9992adec767aa67cf7b",
    "hol-actual-fifth-law-root-review-v1.json": "7da2f260d88fc9285f8c8432ccd8967f81f9b08258656a8a5f80ad85d5d81b39",
    "hol-fitted-actual-graph-induction-checkpoint.json": "356beab8b7c7aa5aba96d939d381cdeeae7037471ad473e9c9207fa891036dfe",
    "hol-actual-static-extraction-seals-v4.json": "99778cd172f4e8b0523a288fe146020c98d12657c91ef62631700bcec0db73f7",
    "hol-actual-static-inputs-root-review-v4.json": "6362afc65ff3ad923ae705a438dd7272ef4fc85123b6c99bc937970564292ac8",
    "hol-forward-exact-context-repair-v1.json": "a4e50a4a8af6b16e4f8adb7611ad2edff6a014d0843bb2f729dbc6c34ca5f887",
    "hol-forward-context-availability-review-v1.json": "a45c22793ec0b9ac554884a057050ef1a5ed0eddb9fec390e0059bd4858c70a6",
    "hol-native-actual-pass-static-inputs-restoration-plan-v1.json": "a9066292082f78a9d2a5fcc0e9e770bc0262096ed6d1f7841067ce7ff68a955b",
    "hol-forward-anyfuel-static-inputs-exact-source-v1.json": "0923d156eaedeba1588393cfa8a9e8371f82ba91a58012272474c17571a6e838",
    "hol-forward-anyfuel-static-inputs-exact-source-review-v1.json": "b8e7ba39fe98f03558aca3acd0d777a559c64e4b931c660ce5b97b0b371ce124",
    "hol-native-semantic-dependency-catalog-v1.json": "735049475f9aef24f9400f43f2d76754db678c2a698d06a4d3a6c472d1e9a36e",
    "hol-parser-actual-graph-kit-contract-review-20261202.json": "d0350a4a205b3dae94a41e1a0f0359173716e0998b2450c3d53de4515314706b",
}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read(path, expected=None):
    path = ROOT / path
    if expected is not None:
        assert digest(path) == expected, path
    return json.loads(path.read_text())

records = {n: read("verification/logs/" + n, h) for n, h in PINS.items()}

def historical_checkpoint(name, expected):
    c = read(name, expected)
    assert c["status"] == "passed" and c["exit_code"] == 0
    assert c["actual_child_exit_verified"] is True
    for field, hashfield in [("log", "kernel_log_sha256"),
                             ("source_snapshot", "source_snapshot_sha256"),
                             ("helper_source", "helper_source_sha256"),
                             ("bootstrap_checkpoint", "bootstrap_checkpoint_sha256"),
                             ("prerequisite_preflight", "prerequisite_preflight_sha256")]:
        assert digest(ROOT / c[field]) == c[hashfield], (name, field)
    text = (ROOT / c["log"]).read_text()
    assert "[FORWARD RELKIT PASS]" in text and "[FORWARD RELKIT READY]" in text
    assert not any(x in text for x in ["GUARD STOP", " FAIL]", "Exception", "Fatal error"])
    for theorem in c["theorems"]:
        assert len(re.findall(r"VERIFIED\] " + re.escape(theorem) + r"\n", text)) == 1
    return {k: c[k] for k in ["status", "exit_code", "actual_child_exit_verified",
        "log", "kernel_log_sha256", "source_snapshot", "source_snapshot_sha256",
        "helper_source", "helper_source_sha256", "bootstrap_checkpoint",
        "bootstrap_checkpoint_sha256", "prerequisite_preflight",
        "prerequisite_preflight_sha256", "theorems", "runner_registration"]} | {
        "checkpoint": name, "checkpoint_sha256": expected,
        "classification": "historical_target_runtime_receipt_and_export_markers_verified_not_fresh_linux_replay"}

generic_name = "hol-fitted-actual-graph-induction-checkpoint.json"
generic = historical_checkpoint("verification/logs/" + generic_name, PINS[generic_name])
assert generic["theorems"] == ["SOURCE_FITTED_ACTUAL_GRAPH_INDUCTION"]
fifth = records["hol-actual-fifth-law-audit-v1.json"]
assert any(x["checkpoint_sha256"] == PINS[generic_name] for x in fifth["sealed_components"])
assert records["hol-actual-fifth-law-root-review-v1.json"]["manifest_sha256"] == PINS["hol-actual-fifth-law-audit-v1.json"]
seals = records["hol-actual-static-extraction-seals-v4.json"]
assert records["hol-actual-static-inputs-root-review-v4.json"]["manifest_sha256"] == PINS["hol-actual-static-extraction-seals-v4.json"]
supporting = [historical_checkpoint(x["checkpoint"], x["checkpoint_sha256"]) for x in seals["components"]]

cat = records["hol-native-semantic-dependency-catalog-v1.json"]
assert "Source_fitted_actual_graph_induction" in cat["catalog"]
assert cat["fresh_excluded"] == ["Source_fitted_actual_pass_graph_induction"]
old = cat["catalog"]["Source_fitted_actual_pass_graph_induction"]
assert digest(ROOT / "hol-light/source_fitted_actual_pass_graph_induction.ml") == old["source_sha256"]
exact = records["hol-forward-exact-context-repair-v1.json"]
assert exact["status"] == "source_only_substantive_context_repair_uncompiled_unsealed"
for entry in exact["files"]:
    assert digest(ROOT / entry["repaired"].removeprefix("port/")) == entry["repaired_sha256"]
plan = records["hol-native-actual-pass-static-inputs-restoration-plan-v1.json"]
assert all(x["compiled"] is False and x["kernel_checked"] is False for x in plan["fresh_units"])
anyfuel = records["hol-forward-anyfuel-static-inputs-exact-source-v1.json"]
assert anyfuel["compiled"] is False and anyfuel["sealed"] is False

source_names = ["source_fitted_actual_graph_induction.ml",
    "source_fitted_actual_pass_graph_induction.ml",
    "source_fitted_actual_pass_graph_inputs_exact.ml",
    "source_fitted_actual_pass_graph_induction_from_inputs_exact.ml",
    "source_anyfuel_fitted_actual_pass_graph_inputs_exact.ml",
    "source_anyfuel_fitted_actual_pass_graph_induction_from_inputs_exact.ml"]
result = {
    "status": "read_only_historical_evidence_classification_passed",
    "review_script_sha256": digest(Path(__file__)),
    "input_pins": {"verification/logs/" + n: h for n, h in PINS.items()},
    "current_source_pins": {"hol-light/" + n: digest(ROOT / "hol-light" / n) for n in source_names},
    "generic_fifth_law": generic,
    "five_supporting_static_components": supporting,
    "old_full_actual_pass_endpoint": {
        "export": "SOURCE_ACTUAL_PASS_GRAPH_INDUCTION",
        "classification": "historical_syntax_compilation_only_excluded_from_runtime_baseline",
        "catalog_contains_generic_and_full_endpoint": True,
        "fresh_excluded": cat["fresh_excluded"],
        "recorded_object_sha256_not_rehashed_live": old["object_sha256"],
        "recorded_interface_sha256_not_rehashed_live": old["interface_sha256"],
    },
    "exact_fixed_core_exports": {
        "exports": ["SOURCE_ACTUAL_PASS_GRAPH_STATIC_INPUTS_EXACT", "SOURCE_ACTUAL_PASS_GRAPH_INDUCTION_FROM_INPUTS_EXACT"],
        "classification": "source_only_uncompiled_unsealed_no_matching_runtime_receipt_located",
        "exact_context_repair": exact["failure"],
    },
    "exact_anyfuel_exports": {
        "exports": ["SOURCE_ANYFUEL_ACTUAL_PASS_GRAPH_STATIC_INPUTS_EXACT", "SOURCE_ANYFUEL_ACTUAL_PASS_GRAPH_INDUCTION_FROM_INPUTS_EXACT"],
        "classification": "source_only_uncompiled_unsealed_no_matching_runtime_receipt_located",
        "source_review_status": records["hol-forward-anyfuel-static-inputs-exact-source-review-v1.json"]["status"],
    },
    "missing_obligations": [
        "Fresh full dependency replay with exact original sources, compile scopes, provenance and source/object/interface records.",
        "Execute exact prior-record transport, 100-premise actual-pass extraction and same-seven-witness fifth-law composition; observe actual local contexts and closed exports.",
        "Replay same-witness first-four-law and fifth-law GraphRecKit assembly with exact axiom/definition/rewrite/registry checks.",
        "Complete generated recursor/table installed-history, actual declaration fold, arbitrary-fuel and cached production correspondences.",
    ],
    "limitations": [
        "Checks source and historical receipt/log linkage only; does not re-execute a theorem or independently reconstruct all historical parent state.",
        "Historical helper used source closure guards and export markers; this review does not upgrade it to a fresh structural term ledger audit.",
        "No runtime receipt located is a bounded repository search result, supported by explicit uncompiled/unsealed records, not a claim about inaccessible old hosts.",
    ],
    "proof_tools_launched": False,
    "source_files_modified": False,
    "full_port_complete": False,
}
with OUT.open("x") as f:
    json.dump(result, f, indent=2)
    f.write("\n")
print(OUT.relative_to(ROOT), digest(OUT))
