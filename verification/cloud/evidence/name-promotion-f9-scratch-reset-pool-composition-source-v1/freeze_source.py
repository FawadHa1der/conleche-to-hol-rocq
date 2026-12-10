"""Bounded source-only F9 pool composition seal. No operational imports."""
from pathlib import Path, PurePosixPath
import ast
import hashlib
import json
import re

ROOT = Path(__file__).absolute().parents[4]
BASE = "verification/cloud/evidence/name-promotion-f9-scratch-reset-pool-composition-source-v1"
LAWS = "verification/cloud/evidence/name-promotion-f9-scratch-reset-physical-laws-source-v1"
SLOTS = "verification/cloud/evidence/name-promotion-f9-scratch-reset-physical-slots-source-v1"
DOC = "verification/cloud/NAME_PROMOTION_F9_SCRATCH_RESET_POOL_COMPOSITION_SOURCE_V1.md"
REPORT = "verification/cloud/name-promotion-f9-scratch-reset-pool-composition-source-v1.json"
TARGETS = ["AguaLArenaScratchReset" + suffix for suffix in ("PoolAccess", "PoolResult", "Slices")]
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
    prior_controls = ((LAWS, "7668f7b7a705a32a57ed79026a0b0d83d075d70da31302db7ba333463f014387"),
                      (SLOTS, "fe943d6f000eb0c51eab5f5a7b59ea488222cc190dacf29be86a37cf9244f7ff"))
    for base, manifest_sha in prior_controls:
        manifest = json.loads(read(base + "/manifest.json", manifest_sha))
        for path, row in manifest["files"].items():
            check(len(read(path, row["sha256"])) == row["bytes"], "prior member length")
        old_pins = json.loads(read(base + "/input-pins.json"))
        for path, row in old_pins["files"].items():
            check(len(read(path, row["sha256"])) == row["bytes"], "prior input length")
    read("verification/cloud/name-promotion-f9-scratch-reset-physical-laws-independent-source-review-v1.json",
         "aa9b7279d5a3d3aa45463fb6683adc31604cc765cf59ebf4e9b86a8056f68323")
    read("verification/cloud/name-promotion-f9-scratch-reset-physical-slots-independent-source-review-v1.json",
         "527ef18a905e6cbbe774859f6bc2a7e8e4083c226a6c3a557f3d3483f284b351")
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
                check(stack and "([{".index(stack.pop()) == ")]}".index(char), "unbalanced source delimiter")
        check(not stack, "unclosed delimiter")
        proofs = len(re.findall(r"\bProof\.", text))
        check(proofs == len(re.findall(r"\bQed\.", text)), "unfinished source proof")
        rows[path] = {**pins[path], "proof_scripts": proofs, "declarations": re.findall(r"\b(?:Theorem|Lemma)\s+(\w+)", text)}
        authored[path] = pins[path]
    draft_path = BASE + "/initial-drafts/manifest.json"
    drafts = json.loads(read(draft_path))
    for basename, row in drafts["files"].items():
        path = BASE + "/initial-drafts/" + basename
        check(len(read(path, row["sha256"])) == row["bytes"], "initial draft changed")
        authored[path] = pins[path]
    for path in (draft_path, DOC, BASE + "/freeze_source.py", BASE + "/pure_fixtures.py"):
        read(path)
        authored[path] = pins[path]
    model = {"__name__": "frozen_supplied_model"}
    exec(compile(read(LAWS + "/pure_fixtures.py"), "frozen-f9-local-fixture-source", "exec"), model)
    replay = model["run_checks"]()
    check(replay["passed"] == 174, "prior local fixture count")
    slots = {}
    exec(compile(read(SLOTS + "/pure_fixtures.py"), "frozen-f9-slots-fixture-source", "exec"), slots)
    slot_replay = slots["run_checks"](model)
    check(slot_replay["passed"] == 135, "prior slots fixture count")
    fixtures = {}
    exec(compile(read(BASE + "/pure_fixtures.py"), "f9-pool-composition-pure-fixtures", "exec"), fixtures)
    result = fixtures["run_checks"](model)
    edges = sum(len(row["imports"]) for row in modules.values())
    authored[BASE + "/dependencies.json"] = write(BASE + "/dependencies.json", {
        "schema": "f9_pool_composition_source_closure_v1", "scope": "complete provisional repository source closure; authoritative dependency analysis open",
        "module_count": len(modules), "edge_count": edges, "targets": TARGETS, "order": order, "modules": modules, **controls})
    authored[BASE + "/source-checks.json"] = write(BASE + "/source-checks.json", {
        "schema": "f9_pool_composition_source_checks_v1", "source_rows": rows, "all_prior_members_and_input_pins_unchanged": True,
        "first_drafts_preserved": 3, "lexical_checks_are_not_Rocq_parsing": True,
        "no_new_initial_invariant_or_postcondition_callback": True, **controls})
    authored[BASE + "/fixture-results.json"] = write(BASE + "/fixture-results.json", {
        "replayed_local_cases": replay["passed"], "replayed_slot_cases": slot_replay["passed"], "new_checked_transcription": result, **controls})
    authored[BASE + "/input-pins.json"] = write(BASE + "/input-pins.json", {"schema": "f9_pool_composition_source_inputs_v1", "files": pins, **controls})
    report = {"schema": "name_promotion_f9_scratch_reset_pool_composition_source_v1", "source_implementation_candidate": True,
              "narrative": DOC, "source_files": rows, "new_modules": 3, "new_proof_scripts": sum(row["proof_scripts"] for row in rows.values()),
              "provisional_source_modules": len(modules), "provisional_source_edges": edges, "input_pins": len(pins),
              "prior_fixture_cases": replay["passed"] + slot_replay["passed"], "new_fixture_cases": result["passed"],
              "all_prior_execution_local_laws_and_physical_slots_files_unchanged": True,
              "independent_source_review_complete": False, "actual_outer_success_PT0_guard_source_implemented": True,
              "full_reset_top_saved_frontier_source_implemented": True, "final_PoolOK_source_implemented": True,
              "persistent_RecordSliceLive_source_implemented": True, "exact_scratch_string_count_zero_source_implemented": True,
              "complete_NameStringSlices_source_implemented": True,
              "new_initial_invariant_or_strengthened_bridge_proposed": False, "postcondition_callbacks_added": False,
              "other_sixteen_table_layouts_or_capacity_assumptions_added": False,
              "full_physical_NameStores_nDropScratch_complete": False, "full_twelve_clause_NWF_and_persistent_denotation_complete": False,
              "old_PoolSlKeep_scratch_MemoSound_or_PNContext_preserved": False,
              "generated_lookup_bridge_complete": False, "finite_fuel_success_not_totality": True,
              "first_drafts_preserved": 3, "failed_compiler_attempts": 0,
              "closure": {"path": BASE + "/dependencies.json", **authored[BASE + "/dependencies.json"]}, **controls}
    authored[REPORT] = write(REPORT, report)
    manifest = write(BASE + "/manifest.json", {"schema": "f9_pool_composition_source_manifest_v1", "files": authored, **controls})
    for path, row in authored.items():
        check(descriptor((ROOT / path).read_bytes()) == row, "post-write identity")
    freeze = write(BASE + "/freeze.json", {"schema": "f9_pool_composition_source_freeze_v1", "manifest": {"path": BASE + "/manifest.json", **manifest},
                   "files_rechecked": len(authored), "input_pins": len(pins), "source_modules": len(modules), "source_edges": edges,
                   "prior_cases": replay["passed"] + slot_replay["passed"], "new_cases": result["passed"], **controls})
    print(json.dumps({"report": authored[REPORT], "manifest": manifest, "freeze": freeze, "authored_members": len(authored),
                      "input_pins": len(pins), "source_modules": len(modules), "source_edges": edges,
                      "prior_cases": replay["passed"] + slot_replay["passed"], "new_cases": result["passed"], **controls}, sort_keys=True))


if __name__ == "__main__":
    main()
