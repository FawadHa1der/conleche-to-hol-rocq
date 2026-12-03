#!/usr/bin/env python3
"""Recover historical HOL project source/dependency metadata, never run proofs.

The output is deliberately not a runnable acceptance recipe: original process
controllers require a new Linux lifecycle and fresh interfaces must be built.
"""
import argparse
from collections import defaultdict
import graphlib
import hashlib
import json
from pathlib import Path


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, required=True)
    args = ap.parse_args()
    if args.output.exists():
        raise FileExistsError("preserve existing metadata; use a new output path")
    repo = Path(__file__).resolve().parents[2]
    logs = repo / "verification/logs"
    input_pins = {}
    descriptors = {}
    records = {}

    def load(name):
        path = logs / name
        input_pins[str(path.relative_to(repo))] = sha(path)
        obj = json.loads(path.read_text())
        def scan(x):
            if isinstance(x, dict):
                if isinstance(x.get("descriptor"), dict):
                    descriptor = x["descriptor"]
                    unit = descriptor.get("name")
                    if unit and "required_initializers" in descriptor:
                        values = descriptor["required_initializers"]
                        old = descriptors.get(unit)
                        if old is not None and old["required_initializers"] != values:
                            raise ValueError("conflicting selected runtime descriptors: " + unit)
                        descriptors[unit] = {"required_initializers": values, "catalog": name}
                for v in x.values():
                    scan(v)
            elif isinstance(x, list):
                for v in x:
                    scan(v)
        scan(obj)
        return obj

    def add(unit, digest, origin, source_hint=None):
        if unit in records and records[unit]["sha256"] != digest:
            raise ValueError("conflicting source snapshots: " + unit)
        records[unit] = {"unit": unit, "sha256": digest, "catalog": origin, "historical_source": source_hint}

    stage2_name = "hol-native-dynamic-restore-stage2-proof-proposal-v4.json"
    stage2 = load(stage2_name)
    stage2_units = stage2["load_units"]
    baseline = sorted(set(stage2["expected_baseline_units"]) - set(stage2_units))
    if len(baseline) != 446 or len(stage2["expected_baseline_units"]) != 481:
        raise ValueError("historical/prospective registry boundary mismatch")
    name = "hol-native-base774-feasibility-v1.json"
    for row in load(name)["rows"]:
        if row["unit"] in baseline:
            source = row["artifacts"]["ml"]
            add(row["unit"], source["sha256"], name, source["path"])
    for name in ("hol-native-relational11-selection-v1.json", "hol-native-table21-selection-v1.json", "hol-native-checked-parts4-selection-v1.json"):
        for row in load(name)["records"]:
            if row["unit"] in baseline:
                add(row["unit"], row["source_sha256"], name, row["source"])
    protocol = load("hol-native-promise-protocol-root-endpoint-review.json")
    source = protocol["accepted_source"]
    add("Source_actual_promise_protocol", source["sha256"], "hol-native-promise-protocol-root-endpoint-review.json", source["path"])
    load("hol-native-promise-protocol-actual-artifact-source14-controls12-v1.json")
    force = load("hol-native-promise-force-root-endpoint-review.json")
    force_plan = load("hol-native-promise-force-source3gib-build-proposal-v1.json")
    if input_pins["verification/logs/hol-native-promise-force-source3gib-build-proposal-v1.json"] != force["source_artifact_review"]["proposal_sha256"]:
        raise ValueError("accepted force source proposal not matched")
    add("Source_actual_promise_force", force_plan["source"]["sha256"], "hol-native-promise-force-source3gib-build-proposal-v1.json", force_plan["source"]["path"])
    cache = load("hol-native-promise-force-cache-root-endpoint-review.json")
    add("Source_actual_promise_force_cache", cache["source_artifact_review"]["exact_source_sha256"], "hol-native-promise-force-cache-root-endpoint-review.json")
    name = "hol-native-dynamic-restore-stage1-build-proposal-v4.json"
    for row in load(name)["new_sources"]:
        if row["unit"] == "Source_success_refinement":
            add(row["unit"], row["source_sha256"], name, row["source"])
    load("hol-native-dynamic-restore-stage1-compiled-review-v1.json")
    name = "hol-native-dynamic-restore-stage2-build-proposal-v8.json"
    stage2_build = load(name)
    for row in stage2_build["new_sources"]:
        if not row["unit"].startswith("Native_"):
            add(row["unit"], row["source_sha256"], name, row["source"])
    load("hol-native-dynamic-restore-stage2-compiled-review-v1.json")

    index = defaultdict(list)
    for directory in (repo / "hol-light", logs):
        for path in directory.rglob("*.ml"):
            index[sha(path)].append(str(path.relative_to(repo)))
    missing_sources = []
    missing_descriptors = []
    graph = {}
    for unit, row in records.items():
        matches = sorted(index[row["sha256"]], key=lambda p: (not p.startswith("hol-light/"), len(p), p))
        row["source"] = matches[0] if matches else None
        row["alternative_exact_source_copies"] = matches[1:]
        row["compiled_unit_filename"] = unit.lower() + ".ml"
        row["phase"] = "stage2_pending" if unit in stage2_units else "historical_baseline"
        if not matches:
            missing_sources.append(unit)
        row["historical_runtime_descriptor"] = descriptors.get(unit)
        if unit not in descriptors:
            missing_descriptors.append(unit)
        deps = descriptors.get(unit, {}).get("required_initializers", [])
        graph[unit] = sorted(set(deps) & records.keys())
    ordered = list(graphlib.TopologicalSorter(graph).static_order())
    standard = {u for u in baseline if u.startswith(("Stdlib", "Camlinternal", "Dynlink")) or u in
                {"Std_exit", "Big_int_Z", "Bignum", "Hol_fast", "Hol_loader", "Q", "Unix", "UnixLabels", "Z", "Zarith_version"}}
    controls = sorted(u for u in baseline if u.startswith("Native_"))
    uncovered = sorted(set(baseline) - set(records) - standard - set(controls))
    unresolved_runtime = sorted({d for row in records.values() for d in
                                row.get("historical_runtime_descriptor", {}).get("required_initializers", [])
                                if d not in set(records) | standard | set(controls)})
    manifest = {
        "status": "source_and_historical_runtime_metadata_only_not_compile_or_proof_ready",
        "full_port_complete": False, "compiler_executed": False, "HOL_executed": False,
        "historical_baseline_registry": baseline,
        "prospective_stage2_registry_not_accepted": stage2["expected_baseline_units"],
        "toolchain_and_core_units": sorted(standard), "historical_lifecycle_and_audit_units": controls,
        "historical_baseline_project_sources": sum(r["phase"] == "historical_baseline" for r in records.values()),
        "pending_stage2_project_sources": sum(r["phase"] == "stage2_pending" for r in records.values()),
        "sources": [records[u] for u in ordered], "historical_runtime_topological_order": ordered,
        "missing_source_bytes": missing_sources, "missing_runtime_descriptors": missing_descriptors,
        "uncovered_historical_registry_units": uncovered, "unresolved_runtime_dependencies": unresolved_runtime,
        "stage2_contract": {k: stage2[k] for k in ("expected_exports", "exact_export_quotations", "expected_declaration_names",
                            "exact_declaration_quotations", "expected_registration_witnesses", "expected_new_types", "expected_prestate")},
        "stage2_auditor_sources": [{"unit": row["unit"], "sha256": row["source_sha256"],
                                    "exact_local_copies": index[row["source_sha256"]]}
                                   for row in stage2_build["new_sources"] if row["unit"].startswith("Native_")],
        "required_remaining_actions": [
            "Fresh exact core bootstrap and independent source/receipt/kernel-ledger audit.",
            "Fresh17-module foundation replay and exact416 export audit via rebuild_hol_foundation.py.",
            "Materialize compiler namespace opens and actual fresh interface dependency closure; historical runtime descriptors are insufficient for compile ordering.",
            "Rebuild each successive project cohort from these exact bytes and audit every historical export/axiom/state ledger before claiming baseline correspondence.",
            "Replace process-specific Mac admission/server controls with separately reviewed Linux lifecycle controls and an explicit old/new registry correspondence; do not execute historical servers with their old paths/PIDs.",
            "Compile and run exact stage2 prestate/31proofsource/export audit against the freshly accepted baseline; measure generated definition delta and serialize all146 terms,37 declaration bindings,46 registration witnesses, axioms, definitions, ordered rewrites, types/constants and actual runtime dependencies.",
            "Independent endpoint review must bind commands/source/object hashes, actual kernel result and registry; prospective481 and full-port completion remain false until justified."
        ],
        "input_pins": input_pins,
    }
    with args.output.open("x") as stream:
        json.dump(manifest, stream, indent=2)
        stream.write("\n")
    print(json.dumps({k: manifest[k] for k in ("historical_baseline_project_sources", "pending_stage2_project_sources",
                                               "missing_source_bytes", "missing_runtime_descriptors", "uncovered_historical_registry_units",
                                               "unresolved_runtime_dependencies")}))


if __name__ == "__main__":
    main()
