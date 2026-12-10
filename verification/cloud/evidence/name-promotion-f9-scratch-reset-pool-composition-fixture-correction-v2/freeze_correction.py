"""Additive exact checked-fixture correction; no proof compiler or artifacts."""
from pathlib import Path, PurePosixPath
import ast
import copy
import difflib
import hashlib
import json

ROOT = Path(__file__).absolute().parents[4]
BASE = "verification/cloud/evidence/name-promotion-f9-scratch-reset-pool-composition-fixture-correction-v2"
V1 = "verification/cloud/evidence/name-promotion-f9-scratch-reset-pool-composition-source-v1"
LAWS = "verification/cloud/evidence/name-promotion-f9-scratch-reset-physical-laws-source-v1"
SLOTS = "verification/cloud/evidence/name-promotion-f9-scratch-reset-physical-slots-source-v1"
PEER = "verification/cloud/evidence/name-promotion-f9-scratch-reset-pool-composition-independent-v1"
DOC = "verification/cloud/NAME_PROMOTION_F9_SCRATCH_RESET_POOL_FIXTURE_CORRECTION_V2.md"
REPORT = "verification/cloud/name-promotion-f9-scratch-reset-pool-composition-fixture-correction-v2.json"
pins = {}
controls = {"source_only": True, "compiler_kernel_or_actual_interpreter_run": False,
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
    check(sha is None or row["sha256"] == sha, "identity: " + name)
    check(name not in pins or pins[name] == row, "changed source: " + name)
    pins[name] = row
    return raw


def write_raw(name, raw):
    with (ROOT / name).open("xb") as stream:
        stream.write(raw)
    return descriptor(raw)


def write(name, value):
    return write_raw(name, (json.dumps(value, sort_keys=True, indent=2) + "\n").encode())


def checked_function(raw):
    root = ast.parse(raw)
    run = [n for n in root.body if isinstance(n, ast.FunctionDef) and n.name == "run_checks"]
    check(len(run) == 1, "one fixture entry point")
    functions = [n for n in run[0].body if isinstance(n, ast.FunctionDef) and n.name == "checked_reset"]
    check(len(functions) == 1, "one checked model")
    return functions[0]


def span(path, first, last):
    text = read(path).decode()
    lines = text.splitlines(keepends=True)
    start = [i for i, line in enumerate(lines) if first in line]
    check(len(start) == 1, "unique anchor start")
    finish = [i for i in range(start[0], len(lines)) if last in lines[i]]
    check(finish, "anchor finish")
    end = finish[0]
    excerpt = "".join(lines[start[0]:end + 1])
    return {"path": path, "file_sha256": pins[path]["sha256"], "first_line": start[0] + 1,
            "last_line": end + 1, "text": excerpt, "span_sha256": hashlib.sha256(excerpt.encode()).hexdigest()}


def main():
    manifest = json.loads(read(V1 + "/manifest.json", "a55330153ab3b323a6bdf5550a88b5fb563973f7d4eb503293a104724ec5d5e1"))
    for path, row in manifest["files"].items():
        check(len(read(path, row["sha256"])) == row["bytes"], "V1 member length")
    inputs = json.loads(read(V1 + "/input-pins.json"))
    for path, row in inputs["files"].items():
        check(len(read(path, row["sha256"])) == row["bytes"], "V1 input length")
    v1_terminal = "verification/cloud/evidence/name-promotion-f9-scratch-reset-pool-composition-source-terminal-v1.json"
    read(v1_terminal, "093c7e38714b530b7149cb0d5fb3cbe532f9af8b1d8a20c7eff974bd5aa5e3a0")
    peer_freeze_path = PEER + "/header-order-witness-freeze-v1.json"
    peer_freeze = json.loads(read(peer_freeze_path, "24e2e11c1e1ccfafdabc55dc56231656b4c3ebb7425db8fbc6410134ec74b991"))
    for row in peer_freeze["files"]:
        check(len(read(row["path"], row["sha256"])) == row["bytes"], "peer witness member length")
    witness = json.loads(read(PEER + "/header-order-witness-v1.json", "1db31be27194f1598cceafe0aa3e2832b6108fc57b518fb6aa704c68c19b6e18"))
    check(witness["Rocq_source_statement_defect_found"] is False, "witness scope")
    check(len(witness["witnesses"]) == 3 and all(row["order_mismatch"] for row in witness["witnesses"]), "exact peer ordering witnesses")
    old = read(V1 + "/pure_fixtures.py")
    new_path = BASE + "/pure_fixtures.py"
    new = read(new_path)
    old_model = copy.deepcopy(checked_function(old))
    new_model = checked_function(new)
    loops = [n for n in ast.walk(old_model) if isinstance(n, ast.For) and isinstance(n.target, ast.Name)
             and n.target.id == "sa" and isinstance(n.iter, ast.Name) and n.iter.id == "SLOTS"]
    check(len(loops) == 1, "single literal vacate loop")
    loop = loops[0]
    check([node.targets[0].id for node in loop.body[:2]] == ["count", "cursor"], "V1 order retained")
    loop.body[0], loop.body[1] = loop.body[1], loop.body[0]
    check(ast.dump(old_model, include_attributes=False) == ast.dump(new_model, include_attributes=False), "only checked-model mutation is header assignment order")
    anchors = [span("rocq/AguaLArenaScratchResetCode.v", "Definition scratchVacB sa :=", "(growZeroLoop sa)))"),
               span("verification/cloud/evidence/native-explicit-header-census-v1/sources/conagua/ConAgua/Arena/Scratch.lean", "def vacB (sa : ArrId)", "⟪kzeroLs sa⟫")]
    check(anchors[0]["text"].index("(Const (W 1))) (Const (W 2))") < anchors[0]["text"].index("(Const (W 0))) (Const (W 8))"), "Rocq literal cursor/count order")
    check(anchors[1]["text"].index("x := sa⟨t⟩[1]") < anchors[1]["text"].index("e := (sa⟨t⟩[0]"), "retained Lean cursor/count order")
    model = {"__name__": "frozen_supplied_model"}
    exec(compile(read(LAWS + "/pure_fixtures.py"), "frozen-f9-local-fixture-source", "exec"), model)
    local_result = model["run_checks"]()
    slots = {}
    exec(compile(read(SLOTS + "/pure_fixtures.py"), "frozen-f9-slots-fixture-source", "exec"), slots)
    slot_result = slots["run_checks"](model)
    check(local_result["passed"] == 174 and slot_result["passed"] == 135, "earlier fixture reproduction")
    corrected = {}
    exec(compile(new, "f9-header-order-corrected-fixtures", "exec"), corrected)
    result = corrected["run_checks"](model)
    required = {"wrap-empty-header-event-order", "wrap-one-element-header-fails-at-cursor",
                "wrap-one-element-header-no-count-read", "wrap-two-element-zero-count-success",
                "wrap-two-element-zero-count-order", "wrap-two-element-zero-count-no-stores"}
    check(required <= set(result["case_names"]), "boundary regression membership")
    check(sum(":cursor-before-count:" in name for name in result["case_names"]) == 228, "all nineteen ordered headers in twelve wrap scenarios")
    authored = {}
    for path in (new_path, DOC, BASE + "/freeze_correction.py"):
        read(path)
        authored[path] = pins[path]
    diff = "".join(difflib.unified_diff(old.decode().splitlines(keepends=True), new.decode().splitlines(keepends=True),
                                     fromfile=V1 + "/pure_fixtures.py", tofile=new_path))
    authored[BASE + "/fixture-diff.patch"] = write_raw(BASE + "/fixture-diff.patch", diff.encode())
    authored[BASE + "/source-order-anchors.json"] = write(BASE + "/source-order-anchors.json", {"anchors": anchors, "literal_checked_header_order": [1, 0], **controls})
    authored[BASE + "/fixture-results.json"] = write(BASE + "/fixture-results.json", {
        "schema": "f9_pool_fixture_corrected_results_v2", "earlier_replay_cases": 309, "corrected_fixture": result,
        "checked_model_AST_equals_V1_after_only_header_assignment_swap": True,
        "V1_249_case_result_is_historical_incorrect_order_transcription": True, **controls})
    authored[BASE + "/input-pins.json"] = write(BASE + "/input-pins.json", {"schema": "f9_pool_fixture_correction_inputs_v2", "files": pins, **controls})
    report = {"schema": "name_promotion_f9_scratch_reset_pool_composition_fixture_correction_v2",
              "narrative": DOC, "superseded_scope": "V1 checked-fixture header load order and ordering expectations only",
              "V1_all_files_and_all_prior_inputs_unchanged": True, "all_three_Rocq_theorem_modules_unchanged": True,
              "theorem_premises_or_proof_scripts_changed": False,
              "peer_witness": {"path": PEER + "/header-order-witness-v1.json", **pins[PEER + "/header-order-witness-v1.json"]},
              "checked_model_AST_delta_is_only_assignment_swap": True, "literal_header_order": [1, 0],
              "empty_header_first_failure_index": 1, "one_word_header_has_no_count_read": True,
              "all_nineteen_header_event_order_checked": True, "corrected_fixture_cases": result["passed"],
              "earlier_replay_cases": 309, "input_pins": len(pins),
              "V1_fixture_result_249_is_not_faithful_header_order_evidence": True,
              "independent_successor_source_review_complete": False,
              "provisional_Rocq_source_closure_reused_unchanged": {"modules": 590, "edges": 5411},
              "new_initial_invariant_or_callback": False, "full_physical_NameStores_NWF_denotation_complete": False,
              "source_counterpart_remains_uncompiled": True, **controls}
    authored[REPORT] = write(REPORT, report)
    manifest_row = write(BASE + "/manifest.json", {"schema": "f9_pool_fixture_correction_manifest_v2", "files": authored, **controls})
    for path, row in authored.items():
        check(descriptor((ROOT / path).read_bytes()) == row, "post-write source identity")
    freeze = write(BASE + "/freeze.json", {"schema": "f9_pool_fixture_correction_freeze_v2", "manifest": {"path": BASE + "/manifest.json", **manifest_row},
                   "files_rechecked": len(authored), "input_pins": len(pins), "corrected_cases": result["passed"], "earlier_replay_cases": 309, **controls})
    print(json.dumps({"report": authored[REPORT], "manifest": manifest_row, "freeze": freeze,
                      "members": len(authored), "input_pins": len(pins), "corrected_cases": result["passed"],
                      "earlier_replay_cases": 309, **controls}, sort_keys=True))


if __name__ == "__main__":
    main()
