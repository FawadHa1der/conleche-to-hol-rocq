"""Repository-only F9 source seal; no compiler or original artifact access."""
from pathlib import Path, PurePosixPath
import ast
import hashlib
import json
import re

ROOT = Path(__file__).absolute().parents[4]
BASE = "verification/cloud/evidence/name-promotion-f9-scratch-reset-source-v1"
DOC = "verification/cloud/NAME_PROMOTION_F9_SCRATCH_RESET_EXECUTION_SOURCE_V1.md"
REPORT = "verification/cloud/name-promotion-f9-scratch-reset-execution-source-v1.json"
DESIGN = "verification/cloud/name-promotion-f9-scratch-reset-root-design-review-v1.json"
RECON = "verification/cloud/evidence/name-promotion-f9-scratch-reset-recon-v1/source-input-pins.json"
CAPTURE = "verification/cloud/evidence/native-explicit-header-census-v1"
HELPER = "verification/cloud/rocq_dependencies.py"
SUFFIXES = ["Code", "Memory", "Vacate", "Frame", "Tail", "Invoke", "Epoch"]
TARGETS = ["AguaLArenaScratchReset" + suffix for suffix in SUFFIXES]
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
        check(row["sha256"] == expected, "input changed: " + name)
    if name in pins:
        check(pins[name] == row, "changed within preparation: " + name)
    pins[name] = row
    return raw


def write(name, value):
    raw = (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()
    with (ROOT / name).open("xb") as stream:
        stream.write(raw)
    return descriptor(raw)


def main():
    design = json.loads(read(DESIGN, "66bd7bb6ceb74c3c06b1c74fe40dcb41ae312811372d299be6fa6d425e074574"))
    check(design["source_implementation_authorized"] is True, "source authorization missing")
    check(design["execution_authorization"] is False, "unexpected execution scope")
    recon = json.loads(read(RECON))
    for historical, sha in recon["checked_inputs"].items():
        # Only repository labels are normalized; no original descriptor is followed.
        name = str(Path(historical).relative_to(ROOT))
        read(name, sha)
    capture = json.loads(read(CAPTURE + "/manifest.json"))
    upstream = {}
    for suffix in ("ConAgua/Layout.lean", "ConAgua/Arena/Scratch.lean", "ConAgua/Arena/ConsLib.lean", "ConAgua/Arena/SlotGrow.lean", "ConAgua/Arena/SlotGrowSpec.lean"):
        rel = "sources/conagua/" + suffix
        row = capture["files"][rel]
        raw = read(CAPTURE + "/" + rel, row["sha256"])
        check(len(raw) == row["bytes"], "capture byte count")
        upstream[suffix] = raw.decode()
    raw_helper = read(HELPER, "e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c")
    parsed = ast.parse(raw_helper)
    functions = [n for n in parsed.body if isinstance(n, ast.FunctionDef) and n.name == "uncomment"]
    check(len(functions) == 1, "uncomment helper extraction")
    namespace = {}
    exec(compile(ast.Module(body=functions, type_ignores=[]), "frozen-uncomment-source-only", "exec"), namespace)
    uncomment = namespace["uncomment"]
    pattern = r'\bFrom\s+(ConLeche|Stdlib|Coq)\s+Require\s+(?:Import|Export)\s+([\w.\s]+?)\.(?=\s|$)'
    modules, order, active = {}, [], set()

    def visit(name):
        check(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name), "invalid module")
        if name in modules:
            check(name not in active, "dependency cycle")
            return
        path = "rocq/" + name + ".v"
        raw = read(path)
        text = uncomment(raw.decode())
        deps = []
        for match in re.finditer(pattern, text):
            if match[1] == "ConLeche":
                deps += match[2].split()
        check(all("." not in dep for dep in deps), "qualified local import")
        remaining = re.sub(pattern, "", text)
        check(not re.search(r'(?:^|\.(?=\s|$))\s*(?:From\s+\S+\s+)?(?:Require|Load)\s+', remaining), "unsupported directive")
        deps = sorted(set(deps))
        modules[name] = {"path": path, "sha256": pins[path]["sha256"], "imports": deps}
        active.add(name)
        for dep in deps:
            visit(dep)
        active.remove(name)
        order.append(name)

    for name in TARGETS:
        visit(name)
    seen = set()
    for name in order:
        check(set(modules[name]["imports"]) <= seen, "non-topological closure")
        seen.add(name)
    check(seen == set(modules), "closure membership")
    source_rows = {}
    for name in TARGETS:
        path = "rocq/" + name + ".v"
        text = uncomment(read(path).decode())
        check(not re.search(r"\b(?:Axiom|Axioms|Admitted|admit|Parameter|Parameters|Abort)\b", text), "forbidden assumption or unfinished proof")
        stack = []
        for c in text:
            if c in "([{":
                stack.append(c)
            elif c in ")]}":
                check(stack and "([{".index(stack.pop()) == ")]}".index(c), "unbalanced delimiters")
        check(not stack, "unclosed delimiter")
        proofs = len(re.findall(r"\bProof\.", text))
        qeds = len(re.findall(r"\bQed\.", text))
        check(proofs == qeds, "unfinished source proof")
        source_rows[path] = {**pins[path], "proof_scripts": proofs, "declarations": re.findall(r"\b(?:Lemma|Theorem)\s+(\w+)", text)}
    code = read("rocq/AguaLArenaScratchResetCode.v").decode()
    slots = [int(n) for n in re.search(r"Definition scratchSlots.*?\[(.*?)\]", code, re.S)[1].split(";")]
    counts = [int(n) for n in re.search(r"Definition scratchCounts.*?\[(.*?)\]", code, re.S)[1].split(";")]
    scratch = upstream["ConAgua/Arena/Scratch.lean"]
    symbols = re.search(r"def scrSlots.*?:=.*?\[(.*?)\]", scratch, re.S)[1].replace("\n", "").split(",")
    symbols = [s.strip() for s in symbols]
    layout = upstream["ConAgua/Layout.lean"]
    ids = {symbol: int(re.search(r"Arena\." + symbol + r"\s*:\s*word\s+tiered\s+min\s+2\s*:=\s*(\d+)", layout)[1]) for symbol in symbols}
    check(slots == [ids[s] for s in symbols] and len(slots) == 19 and len(set(slots)) == 19, "nineteen slot bindings")
    original_counts = [int(s.strip()) for s in re.search(r"def scratchCnts.*?:=.*?\[(.*?)\]", scratch, re.S)[1].split(",")]
    check(counts == original_counts and len(counts) == 19, "nineteen count bindings")
    check("FunDecl 1 16 (Seq scratchHead scratchTail)" in code, "literal calling convention")
    check("mapS Datatypes.S (scratchVacS scratchSlots)" in code, "literal renaming")
    check("def SN0 : Word := 8" in upstream["ConAgua/Arena/SlotGrow.lean"], "zero count base")
    draft_dir = ROOT / BASE / "initial-drafts"
    draft_manifest_name = BASE + "/initial-drafts/manifest.json"
    draft_manifest = json.loads(read(draft_manifest_name))
    for basename, row in draft_manifest["files"].items():
        raw = read(BASE + "/initial-drafts/" + basename, row["sha256"])
        check(len(raw) == row["bytes"], "draft preservation")
    read(DOC)
    read(BASE + "/freeze_source.py")
    controls = {"source_only": True, "compiler_kernel_or_coqdep_run": False, "original_artifact_or_generated_source_access": False, "execution_authorization": False, "proof_acceptance": False, "full_port_complete": False}
    outputs = {}
    outputs[BASE + "/dependencies.json"] = write(BASE + "/dependencies.json", {"schema": 1, "scope": "complete provisional repository source closure; authoritative coqdep and compilation remain open", "module_count": len(order), "order": order, "modules": modules, "targets": TARGETS, **controls})
    outputs[BASE + "/source-checks.json"] = write(BASE + "/source-checks.json", {"schema": "f9_reset_execution_source_checks_v1", "source_rows": source_rows, "literal_array_bindings": ids, "literal_count_controls": counts, "all_nineteen_blocks": True, "initial_NameStores_layout_assumptions_added": 0, "initial_capacity_assumptions_added": 0, "postcondition_callbacks_added": 0, "actual_fuel_success_not_totality": True, "preserved_first_drafts": 3, "initial_renamed_equality_orientation_refined": True, "lexical_checks_are_not_Rocq_parsing_or_proofs": True, **controls})
    outputs[BASE + "/input-pins.json"] = write(BASE + "/input-pins.json", {"schema": "f9_reset_execution_source_inputs_v1", "files": pins, **controls})
    report = {
        "schema": "name_promotion_f9_scratch_reset_execution_source_v1",
        "source_implementation_candidate": True,
        "narrative": DOC,
        "source_modules": len(modules),
        "source_edges": sum(len(v["imports"]) for v in modules.values()),
        "targets": TARGETS,
        "new_source_modules": 7,
        "new_source_proof_scripts": sum(v["proof_scripts"] for v in source_rows.values()),
        "source_files": source_rows,
        "all_47_recon_inputs_unchanged": len(recon["checked_inputs"]) == 47,
        "retained_upstream_copies_bound": list(upstream),
        "literal_success_state_frame_source_implemented": True,
        "both_SCB_branches_and_wrap_final_2pow32_source_implemented": True,
        "all_nineteen_vacate_blocks_and_counts_source_implemented": True,
        "PT0_save_and_top_restore_source_implemented": True,
        "CTL62_accessibility_derived_from_successful_load": True,
        "initial_NameStores_supplies_only_three_layouts": True,
        "additional_layout_capacity_or_callback_premises_added": False,
        "source_success_proof_is_not_totality": True,
        "full_physical_name_reset_correspondence_complete": False,
        "remaining_lemmas": ["derive free logical scratch slots in ordinary epoch and wrap from the three name TierLayouts", "preserve full persistent StoreRelation and derive name counts/flag", "physical NameStores for nDropScratch", "persistent NameStringSlices and PoolOK after saved-top restoration", "compose physical reset with existing full twelve-clause typed NWF and persistent denotation", "compose actual F8 promotion and reset", "concrete generated checker lookup bridge and authoritative source dependency analysis", "actual compilation and independent recursive kernel audit"],
        "forbidden_postconditions_claimed": [],
        "old_PoolSlKeep_scratch_key_MemoSound_PNContext_preserved": False,
        "first_uncompiled_drafts_preserved": True,
        "failed_compiler_attempts": 0,
        "independent_source_review_complete": False,
        "plan": {"path": BASE + "/dependencies.json", **outputs[BASE + "/dependencies.json"]},
        "pins": {"path": BASE + "/input-pins.json", **outputs[BASE + "/input-pins.json"]},
        **controls,
    }
    outputs[REPORT] = write(REPORT, report)
    outputs[DOC] = pins[DOC]
    outputs[BASE + "/freeze_source.py"] = pins[BASE + "/freeze_source.py"]
    for name in TARGETS:
        path = "rocq/" + name + ".v"
        outputs[path] = pins[path]
    outputs[draft_manifest_name] = pins[draft_manifest_name]
    for name in draft_manifest["files"]:
        path = BASE + "/initial-drafts/" + name
        outputs[path] = pins[path]
    manifest_name = BASE + "/manifest.json"
    manifest = write(manifest_name, {"schema": "f9_reset_execution_source_manifest_v1", "files": outputs, **controls})
    freeze = write(BASE + "/freeze.json", {"schema": "f9_reset_execution_source_freeze_v1", "manifest": {"path": manifest_name, **manifest}, "report": {"path": REPORT, **outputs[REPORT]}, **controls})
    for name, row in list(pins.items()):
        check(descriptor(read(name)) == row, "final input mismatch")
    for name, row in outputs.items():
        check(descriptor((ROOT / name).read_bytes()) == row, "final output mismatch")
    print(json.dumps({"report": outputs[REPORT], "manifest": manifest, "freeze": freeze, "source_modules": len(order), "source_edges": report["source_edges"], "targets": len(TARGETS), "proof_scripts": report["new_source_proof_scripts"], "input_pins": len(pins), "full_port_complete": False}, sort_keys=True))


if __name__ == "__main__":
    main()
