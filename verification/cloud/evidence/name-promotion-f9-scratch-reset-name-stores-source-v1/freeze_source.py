"""F9 full physical name-store source candidate; pure repository checks only."""
from pathlib import Path, PurePosixPath
import ast
import hashlib
import json
import re

ROOT = Path(__file__).absolute().parents[4]
BASE = "verification/cloud/evidence/name-promotion-f9-scratch-reset-name-stores-source-v1"
POOL = "verification/cloud/evidence/name-promotion-f9-scratch-reset-pool-composition-source-v1"
CORRECTION = "verification/cloud/evidence/name-promotion-f9-scratch-reset-pool-composition-fixture-correction-v2"
LAWS = "verification/cloud/evidence/name-promotion-f9-scratch-reset-physical-laws-source-v1"
SLOTS = "verification/cloud/evidence/name-promotion-f9-scratch-reset-physical-slots-source-v1"
DOC = "verification/cloud/NAME_PROMOTION_F9_SCRATCH_RESET_NAME_STORES_SOURCE_V1.md"
REPORT = "verification/cloud/name-promotion-f9-scratch-reset-name-stores-source-v1.json"
TARGETS = ["AguaLArenaScratchReset" + suffix for suffix in ("NameControl", "PersistentTables", "NameStores")]
pins = {}
controls = {"source_only": True, "compiler_kernel_or_coqdep_run": False,
            "original_artifact_or_generated_extractor_access": False, "execution_authorization": False,
            "proof_acceptance": False, "full_port_complete": False}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def descriptor(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}


def read(name, sha=None):
    rel = PurePosixPath(name)
    check(str(rel) == name and not rel.is_absolute() and ".." not in rel.parts, "unsafe path")
    check(rel.parts[0] in ("rocq", "verification"), "outside repository source scope")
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
    for base, sha in ((POOL, "a55330153ab3b323a6bdf5550a88b5fb563973f7d4eb503293a104724ec5d5e1"),
                      (CORRECTION, "02c303323ff123774703a1ec1254c9e22ed7f91a6299ac637094120acc8d43c8")):
        manifest = json.loads(read(base + "/manifest.json", sha))
        for path, row in manifest["files"].items():
            check(len(read(path, row["sha256"])) == row["bytes"], "prior member length")
        old_pins = json.loads(read(base + "/input-pins.json"))
        for path, row in old_pins["files"].items():
            check(len(read(path, row["sha256"])) == row["bytes"], "prior input length")
    root = json.loads(read("verification/cloud/name-promotion-f9-scratch-reset-physical-root-source-review-v1.json",
                          "e38bd41e290fd2f1bc27d1e617ea48e11e4f04d0d191e7cdd94a3de19327c1de"))
    check(root["source_review_passed"] is True and root["proof_acceptance"] is False, "root source scope")
    read("verification/cloud/name-promotion-f9-scratch-reset-pool-composition-independent-source-review-v1.json",
         "57faa649face90125d6d7d784e070f02caf091f8a6edfa896e7f79849552ee57")
    helper = read("verification/cloud/rocq_dependencies.py", "e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c")
    selected = [n for n in ast.parse(helper).body if isinstance(n, ast.FunctionDef) and n.name == "uncomment"]
    check(len(selected) == 1, "pure comment-stripper selection")
    ns = {}
    exec(compile(ast.Module(body=selected, type_ignores=[]), "frozen-pure-comment-stripper", "exec"), ns)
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
        deps = []
        for match in re.finditer(pattern, text):
            if match[1] == "ConLeche":
                deps += match[2].split()
        check(all("." not in dep for dep in deps), "qualified local module")
        remaining = re.sub(pattern, "", text)
        check(not re.search(r'(?:^|\.(?=\s|$))\s*(?:From\s+\S+\s+)?(?:Require|Load)\s+', remaining), "unsupported directive")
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
                check(stack and "([{".index(stack.pop()) == ")]}".index(char), "unbalanced delimiter")
        check(not stack, "unclosed delimiter")
        proofs = len(re.findall(r"\bProof\.", text))
        check(proofs == len(re.findall(r"\bQed\.", text)), "unfinished source proof")
        rows[path] = {**pins[path], "proof_scripts": proofs, "declarations": re.findall(r"\b(?:Theorem|Lemma)\s+(\w+)", text)}
        authored[path] = pins[path]
    draft_path = BASE + "/initial-drafts/manifest.json"
    drafts = json.loads(read(draft_path))
    for basename, row in drafts["files"].items():
        path = BASE + "/initial-drafts/" + basename
        check(len(read(path, row["sha256"])) == row["bytes"], "first source draft")
        authored[path] = pins[path]
    last_draft_path = BASE + "/initial-drafts/composition-manifest.json"
    row = json.loads(read(last_draft_path))["file"]
    check(len(read(row["path"], row["sha256"])) == row["bytes"], "composition draft")
    authored[row["path"]] = pins[row["path"]]
    for path in (draft_path, last_draft_path, DOC, BASE + "/freeze_source.py", BASE + "/pure_fixtures.py"):
        read(path)
        authored[path] = pins[path]
    model = {"__name__": "frozen_supplied_model"}
    exec(compile(read(LAWS + "/pure_fixtures.py"), "frozen-f9-local-fixture-source", "exec"), model)
    local_result = model["run_checks"]()
    slots = {}
    exec(compile(read(SLOTS + "/pure_fixtures.py"), "frozen-f9-slot-fixture-source", "exec"), slots)
    slot_result = slots["run_checks"](model)
    corrected_bytes = read(CORRECTION + "/pure_fixtures.py")
    corrected = {}
    exec(compile(corrected_bytes, "frozen-corrected-pool-fixture-source", "exec"), corrected)
    pool_result = corrected["run_checks"](model)
    check((local_result["passed"], slot_result["passed"], pool_result["passed"]) == (174, 135, 495), "exact corrected prior replay")
    run = [n for n in ast.parse(corrected_bytes).body if isinstance(n, ast.FunctionDef) and n.name == "run_checks"]
    check(len(run) == 1, "corrected fixture entry point")
    extraction = [n for n in run[0].body if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name in ("BoundsFailure", "checked_reset")]
    check([n.name for n in extraction] == ["BoundsFailure", "checked_reset"], "exact pure checked model extraction")
    checked_ns = {name: model[name] for name in ("MOD", "LIMIT", "EPOCH", "POOL", "SLOTS", "COUNTS")}
    exec(compile(ast.Module(body=extraction, type_ignores=[]), "frozen-corrected-checked-list-model", "exec"), checked_ns)
    fixtures = {}
    exec(compile(read(BASE + "/pure_fixtures.py"), "f9-name-stores-pure-fixtures", "exec"), fixtures)
    result = fixtures["run_checks"](model, checked_ns["checked_reset"])
    edges = sum(len(row["imports"]) for row in modules.values())
    authored[BASE + "/dependencies.json"] = write(BASE + "/dependencies.json", {
        "schema": "f9_name_stores_source_closure_v1", "scope": "complete provisional repository source closure; authoritative dependency analysis open",
        "module_count": len(modules), "edge_count": edges, "targets": TARGETS, "order": order, "modules": modules, **controls})
    authored[BASE + "/source-checks.json"] = write(BASE + "/source-checks.json", {
        "schema": "f9_name_stores_source_checks_v1", "source_rows": rows,
        "all_prior_source_members_and_input_pins_unchanged": True, "first_drafts_preserved": 3,
        "lexical_checks_are_not_Rocq_parsing": True, "no_new_initial_invariant_or_postcondition_callback": True, **controls})
    authored[BASE + "/fixture-results.json"] = write(BASE + "/fixture-results.json", {
        "prior_corrected_replay_cases": 804, "new_physical_table_transcription": result,
        "checked_model_extracted_from_exact_corrected_V2_bytes": True,
        "old_incorrect_order_249_cases_not_counted_as_faithful": True, **controls})
    authored[BASE + "/input-pins.json"] = write(BASE + "/input-pins.json", {"schema": "f9_name_stores_source_inputs_v1", "files": pins, **controls})
    report = {"schema": "name_promotion_f9_scratch_reset_name_stores_source_v1", "source_implementation_candidate": True,
              "narrative": DOC, "source_files": rows, "new_modules": 3, "new_proof_scripts": sum(row["proof_scripts"] for row in rows.values()),
              "provisional_source_modules": len(modules), "provisional_source_edges": edges, "input_pins": len(pins),
              "prior_corrected_replay_cases": 804, "new_fixture_cases": result["passed"],
              "all_prior_execution_and_physical_sources_unchanged": True, "independent_source_review_complete": False,
              "three_name_counts_flag_and_epoch_bound_source_implemented": True,
              "full_concrete_persistent_TierRelations_source_implemented": True,
              "full_physical_NameStores_nDropScratch_source_composition_implemented": True,
              "successful_literal_invoke_derives_CTL62_guard": True,
              "optional_existing_PoolOK_NameStringSlices_bundle_source_implemented": True,
              "physical_NameStores_correspondence_kernel_accepted": False,
              "full_twelve_clause_NWF_and_persistent_denotation_composed": False,
              "new_numeric_nat_word_injectivity_claim": False, "new_initial_invariant_or_strengthened_bridge_proposed": False,
              "postcondition_callbacks_added": False, "other_sixteen_layouts_or_capacity_assumptions_added": False,
              "old_PoolSlKeep_scratch_MemoSound_or_PNContext_preserved": False,
              "generated_lookup_bridge_complete": False, "finite_fuel_success_not_totality": True,
              "first_drafts_preserved": 3, "failed_compiler_attempts": 0,
              "closure": {"path": BASE + "/dependencies.json", **authored[BASE + "/dependencies.json"]}, **controls}
    authored[REPORT] = write(REPORT, report)
    manifest = write(BASE + "/manifest.json", {"schema": "f9_name_stores_source_manifest_v1", "files": authored, **controls})
    for path, row in authored.items():
        check(descriptor((ROOT / path).read_bytes()) == row, "post-write source identity")
    freeze = write(BASE + "/freeze.json", {"schema": "f9_name_stores_source_freeze_v1", "manifest": {"path": BASE + "/manifest.json", **manifest},
                   "files_rechecked": len(authored), "input_pins": len(pins), "source_modules": len(modules), "source_edges": edges,
                   "prior_corrected_cases": 804, "new_cases": result["passed"], **controls})
    print(json.dumps({"report": authored[REPORT], "manifest": manifest, "freeze": freeze, "authored_members": len(authored),
                      "input_pins": len(pins), "source_modules": len(modules), "source_edges": edges,
                      "prior_corrected_cases": 804, "new_cases": result["passed"], **controls}, sort_keys=True))


if __name__ == "__main__":
    main()
