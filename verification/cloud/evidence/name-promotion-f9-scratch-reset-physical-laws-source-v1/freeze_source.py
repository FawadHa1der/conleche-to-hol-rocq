"""Repository-source-only seal for the bounded F9 physical local laws."""
from pathlib import Path, PurePosixPath
import ast
import hashlib
import json
import re

ROOT = Path(__file__).absolute().parents[4]
BASE = "verification/cloud/evidence/name-promotion-f9-scratch-reset-physical-laws-source-v1"
DOC = "verification/cloud/NAME_PROMOTION_F9_SCRATCH_RESET_PHYSICAL_LAWS_SOURCE_V1.md"
REPORT = "verification/cloud/name-promotion-f9-scratch-reset-physical-laws-source-v1.json"
DESIGN = "verification/cloud/name-promotion-f9-scratch-reset-root-design-review-v1.json"
EXEC_ROOT = "verification/cloud/name-promotion-f9-scratch-reset-execution-root-source-review-v1.json"
EXEC_REPORT = "verification/cloud/name-promotion-f9-scratch-reset-execution-source-v1.json"
HELPER = "verification/cloud/rocq_dependencies.py"
TARGETS = ["AguaLArenaScratchReset" + suffix for suffix in ("SlotLaws", "NameFrame", "PoolLaws")]
GENERATED = {
    "AguaCheckerSourceData": "1a277005e04ca398437fa3caada056f75e3ec4e7b28ba939df5af27481c4b335",
    "AguaCheckerSourcePart040": "718e738513c726d4e6960f9c14d9a1034e0074b37a1b068a73cdf7555d44be8d",
    "AguaCheckerSourcePart041": "9d0b9861f395ab48ac7342f0a442c700a31249a1396a62524ab90a7136c36044",
    "AguaCheckerSourcePart042": "5e5d8b83f67e63e0eae90f65279ec35266a5abd2a0cce60ff6df6fd6b2e11226",
}
pins = {}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def descriptor(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}


def read(name, expected=None):
    p = PurePosixPath(name)
    check(str(p) == name and not p.is_absolute() and ".." not in p.parts, "unsafe relative path")
    check(p.parts[0] in ("rocq", "verification"), "outside repository source scope")
    cursor = ROOT
    for part in p.parts:
        cursor = cursor / part
        check(not cursor.is_symlink(), "symlink refused")
    raw = cursor.read_bytes()
    row = descriptor(raw)
    if expected is not None:
        check(row["sha256"] == expected, "source identity changed: " + name)
    if name in pins:
        check(pins[name] == row, "source changed during preparation: " + name)
    pins[name] = row
    return raw


def write(name, value):
    raw = (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()
    with (ROOT / name).open("xb") as stream:
        stream.write(raw)
    return descriptor(raw)


def main():
    design = json.loads(read(DESIGN, "66bd7bb6ceb74c3c06b1c74fe40dcb41ae312811372d299be6fa6d425e074574"))
    check(design["source_implementation_authorized"] is True and design["execution_authorization"] is False, "source scope")
    root = json.loads(read(EXEC_ROOT, "06c96503dd55a2074038cf4383115c43d846cf43a3c2fdef047e464979bdd237"))
    check(root["source_review_passed"] is True and root["proof_acceptance"] is False, "execution source boundary")
    execution = json.loads(read(EXEC_REPORT, "24615f572647f76988d55b4470eda46801357bcd49c306185bcb540a2a50dede"))
    for path, row in execution["source_files"].items():
        check(len(read(path, row["sha256"])) == row["bytes"], "accepted execution source length")
    raw_helper = read(HELPER, "e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c")
    functions = [n for n in ast.parse(raw_helper).body if isinstance(n, ast.FunctionDef) and n.name == "uncomment"]
    check(len(functions) == 1, "pure comment-stripper selection")
    namespace = {}
    exec(compile(ast.Module(body=functions, type_ignores=[]), "frozen-pure-comment-stripper", "exec"), namespace)
    uncomment = namespace["uncomment"]
    pattern = r'\bFrom\s+(ConLeche|Stdlib|Coq)\s+Require\s+(?:Import|Export)\s+([\w.\s]+?)\.(?=\s|$)'
    modules, order, active = {}, [], set()

    def visit(name):
        check(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name), "invalid module")
        if name in modules:
            check(name not in active, "source dependency cycle")
            return
        if name in GENERATED:
            path = "verification/cloud/evidence/name-promotion-control-f7-independent-source-v2/generated-source-snapshots/" + name + ".v"
            raw = read(path, GENERATED[name])
        else:
            path = "rocq/" + name + ".v"
            raw = read(path)
        text = uncomment(raw.decode())
        deps = []
        for match in re.finditer(pattern, text):
            if match[1] == "ConLeche":
                deps += match[2].split()
        check(all("." not in dep for dep in deps), "unsupported qualified local module")
        remaining = re.sub(pattern, "", text)
        check(not re.search(r'(?:^|\.(?=\s|$))\s*(?:From\s+\S+\s+)?(?:Require|Load)\s+', remaining), "unsupported import directive")
        deps = sorted(set(deps))
        modules[name] = {"path": path, **pins[path], "imports": deps}
        active.add(name)
        for dep in deps:
            visit(dep)
        active.remove(name)
        order.append(name)

    for name in TARGETS:
        visit(name)
    seen = set()
    for name in order:
        check(set(modules[name]["imports"]) <= seen, "non-topological source order")
        seen.add(name)
    check(seen == set(modules), "closure membership")
    rows = {}
    for name in TARGETS:
        path = "rocq/" + name + ".v"
        text = uncomment(read(path).decode())
        check(not re.search(r"\b(?:Axiom|Axioms|Admitted|admit|Parameter|Parameters|Abort)\b", text), "assumption or unfinished proof")
        stack = []
        for char in text:
            if char in "([{":
                stack.append(char)
            elif char in ")]}":
                check(stack and "([{".index(stack.pop()) == ")]}".index(char), "unbalanced source delimiters")
        check(not stack, "unclosed source delimiter")
        proofs = len(re.findall(r"\bProof\.", text))
        check(proofs == len(re.findall(r"\bQed\.", text)), "unfinished source proof script")
        rows[path] = {**pins[path], "proof_scripts": proofs, "declarations": re.findall(r"\b(?:Lemma|Theorem)\s+(\w+)", text)}
    draft_name = BASE + "/initial-drafts/manifest.json"
    drafts = json.loads(read(draft_name))
    authored = {draft_name: pins[draft_name]}
    for basename, row in drafts["files"].items():
        path = BASE + "/initial-drafts/" + basename
        check(len(read(path, row["sha256"])) == row["bytes"], "initial draft changed")
        authored[path] = pins[path]
    fixture_path = BASE + "/pure_fixtures.py"
    fixture_bytes = read(fixture_path)
    fixture_ns = {"__name__": "f9_supplied_transcription_only"}
    exec(compile(fixture_bytes, "f9-supplied-pure-fixtures", "exec"), fixture_ns)
    fixtures = fixture_ns["run_checks"]()
    check(fixtures["compiler_kernel_or_actual_execution"] is False, "fixture scope")
    for path in (DOC, BASE + "/freeze_source.py", fixture_path):
        read(path)
        authored[path] = pins[path]
    for path in rows:
        authored[path] = pins[path]
    controls = {"source_only": True, "compiler_kernel_or_coqdep_run": False,
                "original_artifact_or_generated_source_access": False,
                "execution_authorization": False, "proof_acceptance": False, "full_port_complete": False}
    authored[BASE + "/dependencies.json"] = write(BASE + "/dependencies.json", {
        "schema": "f9_physical_laws_source_closure_v1", "scope": "complete provisional source closure only; authoritative coqdep open",
        "module_count": len(modules), "edge_count": sum(len(r["imports"]) for r in modules.values()),
        "targets": TARGETS, "order": order, "modules": modules, **controls})
    authored[BASE + "/source-checks.json"] = write(BASE + "/source-checks.json", {
        "schema": "f9_physical_laws_source_checks_v1", "source_rows": rows,
        "all_seven_accepted_execution_modules_unchanged": True, "first_drafts_preserved": 3,
        "all_local_imports_closed_provisionally": True, "lexical_checks_are_not_Rocq_parsing": True,
        "new_layouts_for_other_sixteen_blocks": 0, "new_postcondition_callbacks": 0, **controls})
    authored[BASE + "/fixture-results.json"] = write(BASE + "/fixture-results.json", fixtures)
    authored[BASE + "/input-pins.json"] = write(BASE + "/input-pins.json", {"schema": "f9_physical_laws_source_inputs_v1", "files": pins, **controls})
    report = {"schema": "name_promotion_f9_scratch_reset_physical_laws_source_v1",
              "source_implementation_candidate": True, "independent_source_review_complete": False,
              "narrative": DOC, "source_files": rows, "new_modules": len(TARGETS),
              "new_proof_scripts": sum(row["proof_scripts"] for row in rows.values()),
              "provisional_source_modules": len(modules), "provisional_source_edges": sum(len(r["imports"]) for r in modules.values()),
              "retained_generated_snapshot_modules": sorted(set(modules) & set(GENERATED)),
              "pure_transcription_cases": fixtures["passed"], "all_seven_accepted_execution_modules_unchanged": True,
              "ordinary_initial_raw_slot_raised_base_source_implemented": True,
              "wrap_single_name_block_interval_source_implemented": True,
              "complete_nineteen_block_final_slot_composition_complete": False,
              "persistent_record_pool_count_and_physical_node_frame_source_implemented": True,
              "persistent_slice_frontier_arithmetic_source_implemented": True,
              "actual_top_step_PT0_access_source_implemented": True,
              "isolated_guarded_top_memory_frontiers_source_implemented": True,
              "outer_invocation_top_guard_composition_complete": False,
              "PoolOK_alone_PT0_counterexample_source_implemented": True,
              "counterexample_refutes_full_NameStores_successful_reset": False,
              "additional_initial_invariant_or_strengthened_bridge_proposed": False,
              "CoreModeOK_added_for_persistent_slice_arithmetic": False,
              "full_physical_NameStores_nDropScratch_complete": False,
              "full_twelve_clause_NWF_and_persistent_denotation_complete": False,
              "old_PoolSlKeep_scratch_MemoSound_or_PNContext_preserved": False,
              "finite_fuel_success_not_totality": True, "first_drafts_preserved": 3, "failed_compiler_attempts": 0,
              "closure": {"path": BASE + "/dependencies.json", **authored[BASE + "/dependencies.json"]},
              "pins": {"path": BASE + "/input-pins.json", **authored[BASE + "/input-pins.json"]}, **controls}
    authored[REPORT] = write(REPORT, report)
    manifest = {"schema": "f9_physical_laws_source_manifest_v1", "files": authored, **controls}
    manifest_row = write(BASE + "/manifest.json", manifest)
    for path, row in authored.items():
        check(descriptor((ROOT / path).read_bytes()) == row, "post-write source identity")
    freeze = {"schema": "f9_physical_laws_source_freeze_v1", "manifest": {"path": BASE + "/manifest.json", **manifest_row},
              "files_rechecked": len(authored), "input_pins": len(pins), "source_modules": len(modules),
              "source_edges": sum(len(r["imports"]) for r in modules.values()), "pure_cases": fixtures["passed"], **controls}
    freeze_row = write(BASE + "/freeze.json", freeze)
    print(json.dumps({"report": authored[REPORT], "manifest": manifest_row, "freeze": freeze_row,
                      "source_modules": len(modules), "source_edges": freeze["source_edges"], "pure_cases": fixtures["passed"],
                      "input_pins": len(pins), "authored_members": len(authored), **controls}, sort_keys=True))


if __name__ == "__main__":
    main()
