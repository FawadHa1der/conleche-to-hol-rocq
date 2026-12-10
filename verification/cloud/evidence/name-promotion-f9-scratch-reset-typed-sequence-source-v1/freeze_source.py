"""Finite repository-source closure and pure checks; no installed proof tools."""
from pathlib import Path, PurePosixPath
import ast
import hashlib
import json
import re

ROOT = Path(__file__).absolute().parents[4]
BASE = "verification/cloud/evidence/name-promotion-f9-scratch-reset-typed-sequence-source-v1"
DOC = "verification/cloud/NAME_PROMOTION_F9_SCRATCH_RESET_TYPED_SEQUENCE_SOURCE_V1.md"
REPORT = "verification/cloud/name-promotion-f9-scratch-reset-typed-sequence-source-v1.json"
NAME = "verification/cloud/evidence/name-promotion-f9-scratch-reset-name-stores-source-v1"
LAWS = "verification/cloud/evidence/name-promotion-f9-scratch-reset-physical-laws-source-v1"
SLOTS = "verification/cloud/evidence/name-promotion-f9-scratch-reset-physical-slots-source-v1"
CORRECTION = "verification/cloud/evidence/name-promotion-f9-scratch-reset-pool-composition-fixture-correction-v2"
TARGETS = ["AguaLArenaScratchResetTyped", "AguaLArenaNamePromotionReset"]
GENERATED_BASE = "verification/cloud/evidence/name-promotion-control-f7-independent-source-v2/generated-source-snapshots/"
GENERATED = {
    "AguaCheckerSourceData": "1a277005e04ca398437fa3caada056f75e3ec4e7b28ba939df5af27481c4b335",
    "AguaCheckerSourcePart040": "718e738513c726d4e6960f9c14d9a1034e0074b37a1b068a73cdf7555d44be8d",
    "AguaCheckerSourcePart041": "9d0b9861f395ab48ac7342f0a442c700a31249a1396a62524ab90a7136c36044",
    "AguaCheckerSourcePart042": "5e5d8b83f67e63e0eae90f65279ec35266a5abd2a0cce60ff6df6fd6b2e11226"}
FLAGS = {"source_only": True, "compiler_kernel_or_coqdep_run": False,
         "original_artifact_or_generated_extractor_access": False,
         "execution_authorization": False, "proof_acceptance": False, "full_port_complete": False}
pins = {}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def descriptor(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}


def read(name, sha=None):
    rel = PurePosixPath(name)
    check(str(rel) == name and not rel.is_absolute() and ".." not in rel.parts, "unsafe source path")
    check(rel.parts[0] in ("rocq", "verification"), "outside source scope")
    path = ROOT
    for part in rel.parts:
        path = path / part
        check(not path.is_symlink(), "source symlink refused")
    raw = path.read_bytes()
    row = descriptor(raw)
    check(sha is None or row["sha256"] == sha, "source identity: " + name)
    check(name not in pins or pins[name] == row, "source changed: " + name)
    pins[name] = row
    return raw


def write(name, value):
    raw = (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()
    with (ROOT / name).open("xb") as stream:
        stream.write(raw)
    return descriptor(raw)


def main():
    roots = {
        "verification/cloud/name-promotion-f9-scratch-reset-name-stores-root-source-review-v1.json":
            "3ac7651d4e526f63246b6854b5d9eb9185fb0ed9c89b01e46cf7cbdb6980a1b3",
        "verification/cloud/name-promotion-actual-pair-f8-root-source-review-v1.json":
            "a83056ccd76d50cfe14006883dee57b7055c65d1be6d26e991db22b9c3fed556"}
    for path, sha in roots.items():
        root = json.loads(read(path, sha))
        check(root["source_review_passed"] is True and root["proof_acceptance"] is False, "root source boundary")
        for absolute, expected in root["checked_files"].items():
            prefix = str(ROOT) + "/"
            check(absolute.startswith(prefix), "root pin outside retained repository")
            read(absolute[len(prefix):], expected)
    prior_manifest = json.loads(read(NAME + "/manifest.json", "9251e130388519f5bd46ab864e2f7e57fd6a879f4524e31b465fc941872cdca2"))
    for path, row in prior_manifest["files"].items():
        check(len(read(path, row["sha256"])) == row["bytes"], "prior source member length")
    old_inputs = json.loads(read(NAME + "/input-pins.json"))
    for path, row in old_inputs["files"].items():
        check(len(read(path, row["sha256"])) == row["bytes"], "prior source input length")
    read("verification/cloud/name-promotion-f9-scratch-reset-name-stores-independent-source-review-v1.json",
         "128ddd331f950ca1427f779e3e563c142f202cdd0e76b304c0da89c7cde325c1")
    helper = read("verification/cloud/rocq_dependencies.py", "e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c")
    selected = [node for node in ast.parse(helper).body if isinstance(node, ast.FunctionDef) and node.name == "uncomment"]
    check(len(selected) == 1, "pure comment-stripper selection")
    ns = {}
    exec(compile(ast.Module(body=selected, type_ignores=[]), "frozen-comment-stripper", "exec"), ns)
    uncomment = ns["uncomment"]
    pattern = r'\bFrom\s+(ConLeche|Stdlib|Coq)\s+Require\s+(?:Import|Export)\s+([\w.\s]+?)\.(?=\s|$)'
    modules, order, active = {}, [], set()

    def visit(name):
        check(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name), "local module name")
        if name in modules:
            check(name not in active, "source import cycle")
            return
        path = GENERATED_BASE + name + ".v" if name in GENERATED else "rocq/" + name + ".v"
        text = uncomment(read(path, GENERATED.get(name)).decode())
        deps, standard = [], []
        for match in re.finditer(pattern, text):
            if match[1] == "ConLeche":
                deps += match[2].split()
            else:
                standard += [match[1] + "." + item for item in match[2].split()]
        check(all("." not in dep for dep in deps), "qualified local module")
        remaining = re.sub(pattern, "", text)
        check(not re.search(r'(?:^|\.(?=\s|$))\s*(?:From\s+\S+\s+)?(?:Require|Load)\s+', remaining), "unsupported source directive")
        deps = sorted(set(deps))
        modules[name] = {"path": path, **pins[path], "imports": deps, "standard_imports_unresolved": sorted(set(standard)),
                         "retained_generated_source_snapshot": name in GENERATED}
        active.add(name)
        for dep in deps:
            visit(dep)
        active.remove(name)
        order.append(name)

    for name in TARGETS:
        visit(name)
    seen = set()
    for name in order:
        check(set(modules[name]["imports"]) <= seen, "topological source order")
        seen.add(name)
    check(seen == set(modules), "full provisional source closure")
    rows, authored = {}, {}
    for name in TARGETS:
        path = "rocq/" + name + ".v"
        text = uncomment(read(path).decode())
        check(not re.search(r"\b(?:Axiom|Axioms|Admitted|admit|Parameter|Parameters|Abort)\b", text), "new assumption or unfinished proof")
        stack = []
        for char in text:
            if char in "([{":
                stack.append(char)
            elif char in ")]}":
                check(stack and "([{".index(stack.pop()) == ")]}".index(char), "unbalanced source delimiter")
        check(not stack, "unclosed source delimiter")
        proofs = len(re.findall(r"\bProof\.", text))
        check(proofs == len(re.findall(r"\bQed\.", text)) == 1, "one complete composition proof per module")
        rows[path] = {**pins[path], "proof_scripts": proofs, "declarations": re.findall(r"\b(?:Theorem|Lemma|Record)\s+(\w+)", text)}
        authored[path] = pins[path]
    sequence_raw = read("rocq/AguaLArenaNamePromotionReset.v").decode().split("Proof.")[0]
    sequence = uncomment(sequence_raw)
    for required in ('exec p promotionFuel', 'exec p resetFuel', 'Z.to_nat(U f)', 'NLive st old -> persistent old=true',
                     'PNCode p growth -> PNContext', 'lookup p "scratch_reset"=Some exactScratchReset'):
        check(required in sequence_raw, "composition premise scope: " + required)
    check(sequence.index("exists nextMemo") < sequence.index("PNActualPost"), "postcondition is output")
    draft_manifest = BASE + "/initial-drafts/manifest.json"
    for name, row in json.loads(read(draft_manifest))["files"].items():
        path = BASE + "/initial-drafts/" + name
        check(len(read(path, row["sha256"])) == row["bytes"], "initial draft identity")
        authored[path] = pins[path]
    for path in (draft_manifest, DOC, BASE + "/freeze_source.py", BASE + "/pure_fixtures.py", BASE + "/source-history.json",
                 BASE + "/checker-failure-v1/freeze_source.py", BASE + "/checker-failure-v1/collection.json"):
        read(path)
        authored[path] = pins[path]
    anchor_selection = {
        "AguaLArenaTypedNameLevelStore": ["nDropScratch", "nStoreView"],
        "AguaLArenaTypedNameProjection": ["NStoreNumbersFit", "n_store_numbers_fit_drop", "n_store_graph_drop"],
        "AguaLArenaTypedNameWF": ["NWFAt"],
        "AguaLArenaTypedNamePromotionWF": ["NPromotionWFAt", "n_promotion_of_full", "n_promotion_drop_full", "n_promotion_drop_denotation"],
        "AguaLArenaTypedNameStringBytes": ["n_drop_strings_valid"],
        "AguaLArenaTypedNameDenotation": ["nDenoteAux", "nDenote", "n_denote_memory", "n_denote_aux_memory_word"],
        "AguaLArenaTypedNamePromotionExtension": ["NPromotionExtension"],
        "AguaLArenaTypedNamePromotionSuccess": ["NPromotionPost"],
        "AguaLArenaNamePromotionActualContext": ["PNCode", "PNContext"],
        "AguaLArenaNamePromotionActualPost": ["PNActualPost"],
        "AguaLArenaNamePromotionActualCorollaries": ["promote_n_actual_denotes"],
        "AguaLArenaScratchResetNameStores": ["scratch_reset_success_nDropScratch", "scratch_reset_success_nDropScratch_pool"]}
    anchors = []
    for module, names in anchor_selection.items():
        path = "rocq/" + module + ".v"
        raw = read(path)
        lines = raw.decode().splitlines(keepends=True)
        starts = [(i, match.group(1)) for i, line in enumerate(lines)
                  if (match := re.match(r'(?:Record|Definition|Fixpoint|Theorem|Lemma)\s+(\w+)\b', line))]
        for name in names:
            hits = [(j, index) for j, (index, decl) in enumerate(starts) if decl == name]
            check(len(hits) == 1, "owner declaration: " + name)
            j, start = hits[0]
            end = starts[j + 1][0] if j + 1 < len(starts) else len(lines)
            span = "".join(lines[start:end]).encode()
            anchors.append({"path": path, "declaration": name, "start_line": start + 1, "end_line_inclusive": end,
                            "source_sha256": pins[path]["sha256"], "span_sha256": descriptor(span)["sha256"], "text": span.decode()})
    local = {}
    exec(compile(read(LAWS + "/pure_fixtures.py"), "frozen-local-fixtures", "exec"), local)
    slots = {}
    exec(compile(read(SLOTS + "/pure_fixtures.py"), "frozen-slots-fixtures", "exec"), slots)
    corrected_raw = read(CORRECTION + "/pure_fixtures.py")
    corrected = {}
    exec(compile(corrected_raw, "frozen-corrected-pool-fixtures", "exec"), corrected)
    run = [node for node in ast.parse(corrected_raw).body if isinstance(node, ast.FunctionDef) and node.name == "run_checks"]
    check(len(run) == 1, "exact corrected fixture entry")
    extraction = [node for node in run[0].body if isinstance(node, (ast.FunctionDef, ast.ClassDef)) and node.name in ("BoundsFailure", "checked_reset")]
    check([node.name for node in extraction] == ["BoundsFailure", "checked_reset"], "exact pure checked model extraction")
    checked = {name: local[name] for name in ("MOD", "LIMIT", "EPOCH", "POOL", "SLOTS", "COUNTS")}
    exec(compile(ast.Module(body=extraction, type_ignores=[]), "corrected-checked-list-model", "exec"), checked)
    names = {}
    exec(compile(read(NAME + "/pure_fixtures.py"), "frozen-name-stores-fixtures", "exec"), names)
    replay = [local["run_checks"]()["passed"], slots["run_checks"](local)["passed"],
              corrected["run_checks"](local)["passed"], names["run_checks"](local, checked["checked_reset"])["passed"]]
    check(replay == [174, 135, 495, 160], "exact corrected prior fixture replay")
    fixtures = {}
    exec(compile(read(BASE + "/pure_fixtures.py"), "typed-composition-fragments", "exec"), fixtures)
    result = fixtures["run_checks"]()
    edges = sum(len(row["imports"]) for row in modules.values())
    outputs = {
        "dependencies.json": {"targets": TARGETS, "module_count": len(modules), "edge_count": edges,
                              "order": order, "modules": modules, "authoritative_dependency_analysis_open": True},
        "source-anchors.json": {"anchors": anchors, "count": len(anchors)},
        "source-checks.json": {"source_rows": rows, "lexical_checks_not_Rocq_parsing": True,
                               "prior_frozen_sources_unchanged": True, "first_drafts_preserved": 2,
                               "separate_invocation_fuels_and_old_liveness_checked_lexically": True},
        "fixture-results.json": {"corrected_prior_cases": sum(replay), "prior_case_groups": replay, "new_fragments": result},
        "input-pins.json": {"files": pins}}
    for basename, value in outputs.items():
        authored[BASE + "/" + basename] = write(BASE + "/" + basename, {"schema": "f9_typed_sequence_" + basename[:-5] + "_v1", **value, **FLAGS})
    report = {"schema": "name_promotion_f9_scratch_reset_typed_sequence_source_v1", "narrative": DOC,
              "source_files": rows, "new_modules": 2, "new_uncompiled_proof_scripts": 2,
              "source_modules": len(modules), "source_edges": edges, "source_input_pins": len(pins), "source_owner_anchors": len(anchors),
              "prior_corrected_cases_replayed": sum(replay), "new_fragment_groups": result["passed"],
              "source_full_twelve_clause_NWF_and_canonical_reset_composition_implemented": True,
              "source_actual_promotion_success_then_reset_composition_implemented": True,
              "old_sequence_handles_require_initial_liveness": True, "per_store_canonical_fuel_retained": True,
              "no_new_initial_invariant_or_postcondition_callback": True,
              "old_memo_PNContext_or_scratch_PoolSlKeep_preserved_across_reset": False,
              "actual_generated_lookup_complete": False, "definition_level_correspondence_kernel_accepted": False,
              "whole_program_or_full_port_complete": False, "independent_source_review_complete": False,
              "proof_compiler_attempts": 0, "source_checker_failures_before_freeze": 1,
              "initial_drafts_preserved": 2, "closure": {"path": BASE + "/dependencies.json", **authored[BASE + "/dependencies.json"]}, **FLAGS}
    authored[REPORT] = write(REPORT, report)
    manifest = write(BASE + "/manifest.json", {"schema": "f9_typed_sequence_source_manifest_v1", "files": authored, **FLAGS})
    for path, row in authored.items():
        check(descriptor((ROOT / path).read_bytes()) == row, "frozen output identity")
    freeze = write(BASE + "/freeze.json", {"schema": "f9_typed_sequence_source_freeze_v1",
                   "manifest": {"path": BASE + "/manifest.json", **manifest}, "authored_members": len(authored),
                   "source_input_pins": len(pins), "source_modules": len(modules), "source_edges": edges,
                   "prior_corrected_cases": sum(replay), "new_fragment_groups": result["passed"], **FLAGS})
    print(json.dumps({"report": authored[REPORT], "manifest": manifest, "freeze": freeze,
                      "authored_members": len(authored), "source_input_pins": len(pins), "source_modules": len(modules),
                      "source_edges": edges, "prior_corrected_cases": sum(replay), "new_fragment_groups": result["passed"], **FLAGS}, sort_keys=True))


if __name__ == "__main__":
    main()
