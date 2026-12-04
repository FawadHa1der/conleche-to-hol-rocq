#!/usr/bin/env python3
"""Pure source/metadata continuation map; never compiles, loads or accepts HOL."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[4]
OUT = ROOT / "verification/cloud/hol-graphrec-exact-replay-map-v1.json"
PINS = {
    "verification/logs/hol-native-actual-pass-static-inputs-restoration-plan-v1.json": "a9066292082f78a9d2a5fcc0e9e770bc0262096ed6d1f7841067ce7ff68a955b",
    "verification/logs/hol-native-semantic-dependency-catalog-v1.json": "735049475f9aef24f9400f43f2d76754db678c2a698d06a4d3a6c472d1e9a36e",
    "verification/logs/hol-native-semantic-closure-v2.json": "5ddc4c2816efd2f048fa6819b6d4073e1b5595c49549d4cc7aec8ac78be045f9",
    "verification/cloud/hol-project-reconstruction-manifest-v1.json": "c56e1db0932ab95f0dc6f937d3f2a1284c9c5a53c7b3b6164b60c16917028ff0",
    "hol-light/source_fitted_actual_pass_graph_induction_from_inputs_exact.ml": "57faf7f8c1ccfb3ef1ec1e83adbc2a336327ad16ebade3764d9a35d806c2e24b",
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_pin(name):
    path = ROOT / name
    assert sha(path) == PINS[name], name
    return json.loads(path.read_text())


def generate():
    for name, digest in PINS.items():
        assert sha(ROOT / name) == digest, name
    prior = read_pin("verification/logs/hol-native-actual-pass-static-inputs-restoration-plan-v1.json")
    catalog = read_pin("verification/logs/hol-native-semantic-dependency-catalog-v1.json")["catalog"]
    closure = read_pin("verification/logs/hol-native-semantic-closure-v2.json")
    project = read_pin("verification/cloud/hol-project-reconstruction-manifest-v1.json")
    baseline = set(prior["baseline"]["historically_accepted_unit_names"])
    baseline_math = {x["unit"] for x in project["sources"] if x["phase"] == "historical_baseline"} & baseline
    assert len(baseline) == 441 and len(baseline_math) == 341
    fresh = {x["unit"]: x for x in prior["fresh_units"]}
    final = "Source_fitted_actual_pass_graph_induction_from_inputs_exact"
    fresh[final] = {
        "unit": final,
        "source": "hol-light/source_fitted_actual_pass_graph_induction_from_inputs_exact.ml",
        "source_sha256": PINS["hol-light/source_fitted_actual_pass_graph_induction_from_inputs_exact.ml"],
        "dependencies": {"additional_compile_opens": []},
    }
    targets = ["Source_fitted_actual_pass_graph_inputs_exact", final]
    seen, active, ordered, nodes = set(), set(), [], {}

    def visit(unit):
        if unit in baseline or unit in seen:
            return
        assert unit not in active, ("dependency cycle", unit)
        active.add(unit)
        if unit in fresh:
            item = fresh[unit]
            source = "hol-light/" + Path(item["source"]).name
            digest = item["source_sha256"]
            explicit = re.findall(r"^open (\w+);;", (ROOT / source).read_text(), re.M)
            extra = item["dependencies"]["additional_compile_opens"]
            deps = sorted(set(explicit + extra))
            node = {
                "unit": unit, "source": source, "source_sha256": digest,
                "kind": "existing_frozen_source_only_exact_variant",
                "explicit_source_opens_in_order": explicit,
                "recorded_additional_compile_opens": extra,
                "historical_required_initializers": None,
                "historical_relocation_get_compunits": None,
                "fresh_compilation_required_to_determine_actual_dependencies": True,
                "compiled_or_kernel_accepted_by_this_map": False,
            }
        else:
            assert unit in catalog and unit in closure["descriptors"], ("unknown node", unit)
            item, desc = catalog[unit], closure["descriptors"][unit]
            assert desc["name"] == unit
            source = "hol-light/" + Path(item["source"]).name
            digest = item["source_sha256"]
            explicit = re.findall(r"^open (\w+);;", (ROOT / source).read_text(), re.M)
            recorded_opens = closure["source_open_dependencies"][unit]
            assert set(explicit) == set(recorded_opens), ("changed source opens", unit)
            deps = sorted(set(desc["required_initializers"] + desc["relocation_get_compunits"] + recorded_opens))
            node = {
                "unit": unit, "source": source, "source_sha256": digest,
                "kind": "historical_descriptor_and_source_candidate_not_freshly_replayed",
                "historical_object_sha256": item["object_sha256"],
                "historical_interface_sha256": item.get("interface_sha256"),
                "historical_required_initializers": desc["required_initializers"],
                "historical_relocation_get_compunits": desc["relocation_get_compunits"],
                "explicit_source_opens_in_order": explicit,
                "catalog_origins": item["origins"],
                "full_compile_namespace_reconstructed": False,
                "historical_artifact_identity_or_fresh_proof_acceptance_claimed": False,
            }
        assert sha(ROOT / source) == digest, ("source hash", unit)
        node["conservative_dependencies"] = deps
        nodes[unit] = node
        for dep in deps:
            visit(dep)
        active.remove(unit)
        seen.add(unit)
        ordered.append(unit)

    for target in targets:
        visit(target)
    old = {x["unit"] for x in prior["historical_prerequisites"]}
    historical = seen - set(fresh)
    assert len(old) == 2002 and old <= historical
    assert len(historical) == 2154 and len(seen & set(fresh)) == 4
    order_index = {unit: i for i, unit in enumerate(ordered)}
    for unit, node in nodes.items():
        assert all(dep in baseline or order_index[dep] < order_index[unit] for dep in node["conservative_dependencies"])
    # Record the accepted current boundary by its separately audited table21
    # result; this metadata map does not re-run the actual receipt verifier.
    current_result = Path("/workspace/.proof-native/hol-linux-table21-v1/table21-result.json")
    assert sha(current_result) == "793bf1c9da007b8fcc544fd570b7783819912d982bd601e30b648c0b14d23016"
    current = json.loads(current_result.read_text())
    link = [x for x in current["commands"] if any(str(a).endswith("table21.byte") for a in x["command"]) and "-o" in x["command"]]
    assert len(link) == 1
    current_math = {Path(x).stem[0].upper() + Path(x).stem[1:] for x in link[0]["command"] if str(x).endswith(".cmo")} & baseline_math
    assert len(current_math) == 150
    result = {
        "status": "source_and_historical_dependency_map_only_not_executable_or_accepted",
        "full_port_complete": False, "proof_acceptance": False,
        "compiler_executed": False, "HOL_executed": False,
        "new_mathematical_source_authored": False,
        "targets": targets,
        "current_accepted_mathematical_prefix_at_preparation": 150,
        "current_table21_result_sha256": sha(current_result),
        "current_table21_strict_review_sha256": "2e436d2e57d9e1d798a9308109d328730dea3c86f5a270f400757424ddf86c16",
        "checked_parts56_or_later_acceptance_assumed": False,
        "historical_reference_baseline_registry_count": len(baseline),
        "historical_reference_baseline_mathematical_count": len(baseline_math),
        "historical_reference_baseline_units": sorted(baseline),
        "historical_reference_baseline_mathematical_units": sorted(baseline_math),
        "reference_baseline_mathematical_units_not_in_current150": sorted(baseline_math - current_math),
        "original_exact_extractor_historical_prerequisite_count": len(old),
        "combined_historical_prerequisite_count": len(historical),
        "additional_historical_units_for_fifth_law_composition": sorted(historical - old),
        "existing_source_only_exact_unit_count": len(seen & set(fresh)),
        "conservative_topological_order_not_launch_order": ordered,
        "units": [nodes[unit] for unit in ordered],
        "unknown_nodes": [],
        "input_pins": PINS,
        "runtime_budget": None,
        "runtime_budget_reason": "No fresh timing for these 2154 prerequisites; old 180-second warm-process cap is not a cumulative fresh replay budget.",
        "required_before_executable_recipe": [
            "Finish and audit the required current baseline; no historical registry number stands for a fresh proof result.",
            "Recover or explicitly reconstruct each selected compiler namespace and compile exact source bytes with new Linux provenance.",
            "Read actual required globals/imported interfaces from newly built objects; do not initialize unsupported units merely to satisfy compile opens.",
            "Create exact expected export ledgers and axiom/definition/rewrite/type/constant contracts for each bounded cohort.",
            "Review a measured cumulative timeout and serial resource policy for each real replay; preserve failed attempts.",
            "Execute exact extractor, then generic fifth-law prerequisite and exact same-witness composition with hyp/frees guards and independent raw-ledger audit.",
        ],
        "remaining_correspondence_obligations": [
            "Fitted-domain actual generated-type/caller-fit transport to upstream ordinary class carriers.",
            "Fresh root and node all-fields predecessor correspondence and same-constructor-spine/separated-frame induction.",
            "Concrete GraphRecKit assembly with all five laws on the same accepted-pass witnesses.",
            "Unrestricted inductive/declaration-fold integration and final correspondence audit.",
            "Arbitrary-fuel and cached production execution joins beyond source_core's fixed 2^62 fuel.",
        ],
    }
    return result


if __name__ == "__main__":
    data = generate()
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps({"status": data["status"], "historical_prerequisites": 2154,
                      "existing_source_only_units": 4, "output_sha256": sha(OUT)}))
