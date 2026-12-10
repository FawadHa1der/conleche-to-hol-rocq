"""Freeze a proposal from explicitly selected retained metadata/source only."""
from pathlib import Path, PurePosixPath
import hashlib
import json

ROOT = Path(__file__).absolute().parents[4]
BASE = "verification/cloud/evidence/native-explicit-e7-provider-correspondence-proposal-v1"
DOC = "verification/cloud/NATIVE_EXPLICIT_E7_PROVIDER_CORRESPONDENCE_PROPOSAL_V1.md"
FRONTIER = "verification/cloud/evidence/native-explicit-e7-source-design-v18/source-frontier.json"
REVIEW = "verification/cloud/native-explicit-e7-literal-source-closure-root-source-review-v1.json"
OLD_ANCHORS = "verification/cloud/evidence/native-explicit-e7-private-source-anchors-v1.json"
SOURCE = "verification/cloud/evidence/native-tool-observer-interface-v1/sources/conagua/"
PINS = {
    FRONTIER: "2b31ef124e68e70ea64cac14eee3a1901af5e82f79ee82504141bf3c37ebf1e5",
    REVIEW: "2311c7bbb9788ca1687a3fad168adf46015418b117687960dadb958bca6495c6",
    OLD_ANCHORS: "14f8479b6c1de8e41fbb32a28e6a1e42fd9fcf0d49d97faa216b2a542ddc1a35",
    SOURCE + "Lean/Util/Path.lean": "d882f4f9daaa9ee50c7627d9edcf12b2ce802836d2087ad5b94a4f47b2ad0d95",
    SOURCE + "Lean/Environment.lean": "e7b97a029388b84c3f69c58e8df9e30064415e34a863781e1843e8c6c15e0e8f",
    SOURCE + "Lean/Setup.lean": "eff05a30636e084ecf7c52e4019a1f5497d48b5b023b73f0e979abde91d419a5",
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def descriptor(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}


def read(name):
    p = PurePosixPath(name)
    check(not p.is_absolute() and str(p) == name and ".." not in p.parts, "unsafe path")
    check(p.parts[:2] == ("verification", "cloud"), "outside source scope")
    cursor = ROOT
    for part in p.parts:
        cursor = cursor / part
        check(not cursor.is_symlink(), "symlink")
    return cursor.read_bytes()


def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


def write(name, value):
    raw = encode(value)
    with (ROOT / name).open("xb") as stream:
        stream.write(raw)
    return descriptor(raw)


def main():
    supplied = {name: read(name) for name in PINS}
    pins = {name: descriptor(raw) for name, raw in supplied.items()}
    for name, row in pins.items():
        check(row["sha256"] == PINS[name], "input hash mismatch: " + name)
    frontier = json.loads(supplied[FRONTIER])
    root = json.loads(supplied[REVIEW])
    check(root["source_closure_review_passed"] is True, "root source acceptance missing")
    check(root["execution_authorization"] is False and root["full_port_complete"] is False, "scope mismatch")
    companions = frontier["companions"]
    nodes = frontier["nodes"]
    check(len(companions) == 2960 and len(nodes) == 2961, "source scope mismatch")
    check(len(frontier["edges"]) == 14263, "edge scope mismatch")
    check(len({r["module"] for r in companions}) == 2960, "duplicate module")
    check(frontier["explicit_ordered_imports"] and len(frontier["explicit_ordered_imports"]) == 11, "alias imports changed")
    for row in companions:
        n = nodes[row["module"]]
        check(row["actual_provider_root"] is None and row["actual_companion_bytes_or_hashes"] is None, "actual observation unexpectedly populated")
        check(row["source_sha256"] == n["source_sha256"], "source binding")
        check(row["required_ordered_olean_parts"] == ["olean", "olean.server", "olean.private"], "olean roles")
        check(row["required_ordered_ir_parts"] == ["ir.sig", "ir"], "IR roles")
        check(n["hasData"] is True and n["importAll"] is True and n["needsIR"] is True and n["irPhases"] == "all", "private flags")
    old = json.loads(supplied[OLD_ANCHORS])["anchors"]
    anchors = [{"origin": "frozen_E7_anchor", "source_requirement": a["source_requirement"], "path": str(Path(a["path"]).relative_to(ROOT)), "first_line": a["first_line"], "last_line": a["last_line"], "source_sha256": a["source_sha256"], "span_sha256": a["span_sha256"]} for a in old]
    spans = [
        ("Lean/Util/Path.lean", 46, 64, "structural path mapping and first package-root candidate"),
        ("Lean/Util/Path.lean", 121, 153, "search-path-bound cache and no missing-leaf fallback"),
        ("Lean/Setup.lean", 69, 109, "explicit artifact route and ordered companion arrays"),
        ("Lean/Environment.lean", 109, 112, "compiled ModuleData header fields"),
        ("Lean/Environment.lean", 2112, 2137, "ordered compacted part groups and dependency regions"),
        ("Lean/Environment.lean", 2201, 2227, "olean parts use env.header"),
        ("Lean/Environment.lean", 2233, 2259, "IR data header and initial default signature placeholder"),
    ]
    for suffix, first, last, purpose in spans:
        name = SOURCE + suffix
        lines = supplied[name].decode().splitlines(keepends=True)
        text = "".join(lines[first - 1:last])
        anchors.append({"origin": "additional_retained_source_span", "source_requirement": purpose, "path": name, "first_line": first, "last_line": last, "source_sha256": PINS[name], "span_sha256": hashlib.sha256(text.encode()).hexdigest(), "text": text})
    controls = {"source_design_only": True, "implementation_complete": False, "execution_authorization": False, "actual_artifact_access": False, "actual_provider_authenticated": False, "compiled_correspondence_complete": False, "proof_acceptance": False, "runtime_acceptance": False, "full_port_complete": False}
    proposal = {
        "schema": "native_explicit_e7_provider_correspondence_proposal_v1",
        "next_deliverable": "Pure E7ProviderPlanV1 schema/validator and fixtures; uninvoked supplier source design; independent source review before any actual observation.",
        "narrative": DOC,
        "source_frontier": {"path": FRONTIER, **pins[FRONTIER]},
        "literal_source_root_acceptance": {"path": REVIEW, **pins[REVIEW]},
        "finite_obligations": {"imported_modules": 2960, "external_alias_roots": 1, "ordered_source_edges": 14263, "ordered_olean_roles_per_module": ["olean", "olean.server", "olean.private"], "ordered_IR_roles_per_module": ["ir.sig", "ir"], "required_role_bindings": 14800, "all_actual_provider_fields_null": True},
        "proposed_initial_route": {"setup_override": "must be externally observed absent", "import_artifact_map": "must be externally observed empty", "root_import_level": "private", "ordered_search_path": "must be externally authenticated complete; current value null", "provider_selection": "first package-root directory or root olean, then construct leaf; no later-root retry on missing leaf", "unsupported_routes": "refuse until a separately versioned source review"},
        "source_correspondence_obligations": ["source SHA and structural module name", "all ordered import occurrences and flags", "private hasData/importAll/needsIR/all-phase fields", "meta least fixed point", "all same-selected-stem companions", "E3-E6 producer references"],
        "actual_supplier_observations": None,
        "actual_provider_roots": None,
        "actual_companion_paths_bytes_hashes_identities": None,
        "actual_compiled_ModuleData": None,
        "actual_parser_or_import_state": None,
        "actual_run_contract": None,
        "external_authentication": "A future concrete noncircular document and exact original collection boundary, not an arbitrary self-asserted digest. Pure supplied-byte consistency is insufficient.",
        "public_retained_API_for_future_parts_source_design": "Lean.readModuleDataParts; separate ordered olean and IR groups with prior compacted regions retained",
        "compiled_header_comparison": "All three olean ModuleData isModule and ordered imports; no invented IR signature header equality. Authenticated compiled graph and import state remain required.",
        "IR_signature_limitation": "Retained writeModule writes initial default ir.sig; required pair presence does not establish final IR production or source-header equality.",
        "outer_source_dependencies_remaining": ["exact actual supplier/compiler and its own dependency closure", "frontend and route-option authentication", "concrete finite provider-root/path admission", "file identity stability and complete role bytes", "ModuleData decoding and loader/environment bridge", "IR producer and native dependency authenticity", "unchanged alias eleven imports and seven bindings", "M2 external collection authentication", "semantic enumeration and recursive kernel audit"],
        "pure_adversarial_cases_required": ["earlier package root shadows later leaf", "missing or reordered candidate observations", "search-path/cache mutation", "unsupported setup/artifact-map route", "wrong source/frontier digest", "missing/cross-stem/private companions", "missing ir.sig despite loader-success claim", "reordered compacted parts", "duplicate/conflicting module records", "wrong isModule", "changed import flags/order/duplicate Init", "late-meta propagation error", "self-asserted run authentication"],
        **controls,
    }
    for name in (DOC, BASE + "/freeze_proposal.py"):
        pins[name] = descriptor(read(name))
    outputs = {}
    outputs[BASE + "/input-pins.json"] = write(BASE + "/input-pins.json", {"schema": "native_explicit_e7_provider_proposal_inputs_v1", "files": pins})
    outputs[BASE + "/source-anchors.json"] = write(BASE + "/source-anchors.json", {"schema": "native_explicit_e7_provider_proposal_source_anchors_v1", "anchors": anchors, **controls})
    outputs[BASE + "/proposal.json"] = write(BASE + "/proposal.json", proposal)
    outputs[DOC] = pins[DOC]
    outputs[BASE + "/freeze_proposal.py"] = pins[BASE + "/freeze_proposal.py"]
    manifest_name = BASE + "/manifest.json"
    manifest = write(manifest_name, {"schema": "native_explicit_e7_provider_proposal_manifest_v1", "files": outputs, "input_count": len(pins), "source_anchor_count": len(anchors), **controls})
    freeze_name = BASE + "/freeze.json"
    freeze = write(freeze_name, {"schema": "native_explicit_e7_provider_proposal_freeze_v1", "manifest": {"path": manifest_name, **manifest}, **controls})
    for name, row in pins.items():
        check(descriptor(read(name)) == row, "input changed")
    for name, row in outputs.items():
        check(descriptor(read(name)) == row, "output changed")
    print(json.dumps({"proposal": outputs[BASE + "/proposal.json"], "manifest": manifest, "freeze": freeze, "inputs": len(pins), "anchors": len(anchors), "imported_modules": 2960, "required_role_bindings": 14800, "actual_artifact_access": False, "full_port_complete": False}, sort_keys=True))


if __name__ == "__main__":
    main()
