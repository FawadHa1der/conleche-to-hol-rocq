"""Seal additive F9 final logical-slot source; no compiler/artifact access."""
from pathlib import Path, PurePosixPath
import ast
import hashlib
import json
import re

ROOT = Path(__file__).absolute().parents[4]
BASE = "verification/cloud/evidence/name-promotion-f9-scratch-reset-physical-slots-source-v1"
PRIOR = "verification/cloud/evidence/name-promotion-f9-scratch-reset-physical-laws-source-v1"
PRIOR_MANIFEST = "7668f7b7a705a32a57ed79026a0b0d83d075d70da31302db7ba333463f014387"
DOC = "verification/cloud/NAME_PROMOTION_F9_SCRATCH_RESET_PHYSICAL_SLOTS_SOURCE_V1.md"
REPORT = "verification/cloud/name-promotion-f9-scratch-reset-physical-slots-source-v1.json"
TARGETS = ["AguaLArenaScratchResetSelectedArray", "AguaLArenaScratchResetLogicalSlots"]
pins = {}
controls = {"source_only": True, "compiler_kernel_or_coqdep_run": False,
            "original_artifact_or_generated_source_access": False, "execution_authorization": False,
            "proof_acceptance": False, "full_port_complete": False}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def descriptor(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}


def read(name, sha=None):
    rel = PurePosixPath(name)
    check(str(rel) == name and not rel.is_absolute() and ".." not in rel.parts, "unsafe path")
    check(rel.parts[0] in ("verification", "rocq"), "outside repository source scope")
    path = ROOT
    for part in rel.parts:
        path = path / part
        check(not path.is_symlink(), "symlink refused")
    raw = path.read_bytes()
    row = descriptor(raw)
    check(sha is None or row["sha256"] == sha, "source identity: " + name)
    check(name not in pins or pins[name] == row, "changed source: " + name)
    pins[name] = row
    return raw


def write(name, value):
    raw = (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()
    with (ROOT / name).open("xb") as stream:
        stream.write(raw)
    return descriptor(raw)


def main():
    prior = json.loads(read(PRIOR + "/manifest.json", PRIOR_MANIFEST))
    for path, row in prior["files"].items():
        check(len(read(path, row["sha256"])) == row["bytes"], "prior member length")
    prior_pins = json.loads(read(PRIOR + "/input-pins.json"))
    for path, row in prior_pins["files"].items():
        check(len(read(path, row["sha256"])) == row["bytes"], "prior input length")
    helper = read("verification/cloud/rocq_dependencies.py", "e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c")
    pure = [n for n in ast.parse(helper).body if isinstance(n, ast.FunctionDef) and n.name == "uncomment"]
    check(len(pure) == 1, "pure comment-stripper selection")
    ns = {}
    exec(compile(ast.Module(body=pure, type_ignores=[]), "frozen-pure-comment-stripper", "exec"), ns)
    uncomment = ns["uncomment"]
    pattern = r'\bFrom\s+(ConLeche|Stdlib|Coq)\s+Require\s+(?:Import|Export)\s+([\w.\s]+?)\.(?=\s|$)'
    modules, order, active = {}, [], set()

    def visit(name):
        check(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name), "invalid local module")
        if name in modules:
            check(name not in active, "source cycle")
            return
        path = "rocq/" + name + ".v"
        text = uncomment(read(path).decode())
        dependencies = []
        for match in re.finditer(pattern, text):
            if match[1] == "ConLeche":
                dependencies += match[2].split()
        check(all("." not in dep for dep in dependencies), "qualified local module")
        remaining = re.sub(pattern, "", text)
        check(not re.search(r'(?:^|\.(?=\s|$))\s*(?:From\s+\S+\s+)?(?:Require|Load)\s+', remaining), "unsupported directive")
        dependencies = sorted(set(dependencies))
        modules[name] = {"path": path, **pins[path], "imports": dependencies}
        active.add(name)
        for dep in dependencies:
            visit(dep)
        active.remove(name)
        order.append(name)

    for name in TARGETS:
        visit(name)
    seen = set()
    for name in order:
        check(set(modules[name]["imports"]) <= seen, "source topological order")
        seen.add(name)
    check(seen == set(modules), "source closure membership")
    rows, authored = {}, {}
    for name in TARGETS:
        path = "rocq/" + name + ".v"
        text = uncomment(read(path).decode())
        check(not re.search(r"\b(?:Axiom|Axioms|Admitted|admit|Parameter|Parameters|Abort)\b", text), "assumption/unfinished proof")
        stack = []
        for char in text:
            if char in "([{":
                stack.append(char)
            elif char in ")]}":
                check(stack and "([{".index(stack.pop()) == ")]}".index(char), "unbalanced source delimiter")
        check(not stack, "unclosed delimiter")
        proofs = len(re.findall(r"\bProof\.", text))
        check(proofs == len(re.findall(r"\bQed\.", text)), "unfinished source proof")
        rows[path] = {**pins[path], "proof_scripts": proofs, "declarations": re.findall(r"\b(?:Theorem|Lemma)\s+(\w+)", text)}
        authored[path] = pins[path]
    selected_draft = BASE + "/initial-drafts/manifest.json"
    logical_draft = BASE + "/initial-drafts/logical-manifest.json"
    draft = json.loads(read(selected_draft))
    for basename, row in draft["files"].items():
        path = BASE + "/initial-drafts/" + basename
        check(len(read(path, row["sha256"])) == row["bytes"], "selected initial draft")
        authored[path] = pins[path]
    row = json.loads(read(logical_draft))["file"]
    check(len(read(row["path"], row["sha256"])) == row["bytes"], "logical initial draft")
    authored[row["path"]] = pins[row["path"]]
    for path in (selected_draft, logical_draft, DOC, BASE + "/source-lookup-history.json", BASE + "/freeze_source.py", BASE + "/pure_fixtures.py"):
        read(path)
        authored[path] = pins[path]
    model = {"__name__": "frozen_supplied_model"}
    exec(compile(read(PRIOR + "/pure_fixtures.py"), "frozen-f9-local-fixture-source", "exec"), model)
    replay = model["run_checks"]()
    check(replay["passed"] == 174, "prior fixture replay count")
    fixtures = {}
    exec(compile(read(BASE + "/pure_fixtures.py"), "f9-selected-array-pure-fixtures", "exec"), fixtures)
    result = fixtures["run_checks"](model)
    edge_count = sum(len(row["imports"]) for row in modules.values())
    authored[BASE + "/dependencies.json"] = write(BASE + "/dependencies.json", {
        "schema": "f9_physical_slots_source_closure_v1", "scope": "complete provisional repository source closure; authoritative dependency analysis open",
        "module_count": len(modules), "edge_count": edge_count, "targets": TARGETS, "order": order, "modules": modules, **controls})
    authored[BASE + "/source-checks.json"] = write(BASE + "/source-checks.json", {
        "schema": "f9_physical_slots_source_checks_v1", "source_rows": rows, "all_prior_members_and_input_pins_unchanged": True,
        "first_drafts_preserved": 2, "lexical_checks_are_not_Rocq_parsing": True,
        "no_other_table_layout_capacity_or_postcondition_callback_added": True, **controls})
    authored[BASE + "/fixture-results.json"] = write(BASE + "/fixture-results.json", {"replayed_prior_cases": replay["passed"], "new_transcription_checks": result, **controls})
    authored[BASE + "/input-pins.json"] = write(BASE + "/input-pins.json", {"schema": "f9_physical_slots_source_inputs_v1", "files": pins, **controls})
    report = {"schema": "name_promotion_f9_scratch_reset_physical_slots_source_v1", "source_implementation_candidate": True,
              "narrative": DOC, "source_files": rows, "new_modules": 2, "new_proof_scripts": sum(row["proof_scripts"] for row in rows.values()),
              "provisional_source_modules": len(modules), "provisional_source_edges": edge_count, "input_pins": len(pins),
              "prior_fixture_cases": replay["passed"], "new_fixture_cases": result["passed"],
              "all_prior_execution_and_local_laws_files_unchanged": True, "independent_source_review_complete": False,
              "all_nineteen_selected_array_projection_source_implemented": True,
              "three_name_scratch_headers_layouts_and_final_logical_empty_source_implemented": True,
              "finite_success_corollary_derives_CTL62_guard": True,
              "other_sixteen_layouts_or_capacity_assumptions_added": False, "postcondition_callbacks_added": False,
              "new_initial_invariant_or_strengthened_bridge_proposed": False,
              "full_physical_NameStores_nDropScratch_complete": False, "full_twelve_clause_NWF_and_persistent_denotation_complete": False,
              "full_pool_guard_frontier_composition_complete": False, "old_scratch_lifetime_preservation_claimed": False,
              "generated_lookup_bridge_complete": False, "finite_fuel_success_not_totality": True,
              "first_drafts_preserved": 2, "failed_compiler_attempts": 0,
              "closure": {"path": BASE + "/dependencies.json", **authored[BASE + "/dependencies.json"]}, **controls}
    authored[REPORT] = write(REPORT, report)
    manifest = write(BASE + "/manifest.json", {"schema": "f9_physical_slots_source_manifest_v1", "files": authored, **controls})
    for path, row in authored.items():
        check(descriptor((ROOT / path).read_bytes()) == row, "post-write identity")
    freeze = write(BASE + "/freeze.json", {"schema": "f9_physical_slots_source_freeze_v1", "manifest": {"path": BASE + "/manifest.json", **manifest},
                   "files_rechecked": len(authored), "input_pins": len(pins), "source_modules": len(modules), "source_edges": edge_count,
                   "prior_cases": replay["passed"], "new_cases": result["passed"], **controls})
    print(json.dumps({"report": authored[REPORT], "manifest": manifest, "freeze": freeze, "authored_members": len(authored),
                      "input_pins": len(pins), "source_modules": len(modules), "source_edges": edge_count,
                      "prior_cases": replay["passed"], "new_cases": result["passed"], **controls}, sort_keys=True))


if __name__ == "__main__":
    main()
