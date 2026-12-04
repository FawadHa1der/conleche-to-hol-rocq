#!/usr/bin/env python3
"""Independent source-only review checks; never execute Rocq or HOL."""
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / "verification/cloud"
OUT = CLOUD / "worker-held-count-phases-independent-source-review-v1.json"
assert not OUT.exists()
sys.path.insert(0, str(CLOUD))
import rocq_dependencies
sys.path.insert(0, str(ROOT / "verification"))
import check_rocq_tokens

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

pins = {
    "rocq/SourceSchedulerQueueActorHeldReadPhases.v": "a29f248cf38160b0f02708430e76fe36fe33ab62e56818168e4d895eced24f64",
    "verification/cloud/worker-held-count-phases-linux-dependencies-v1.json": "3cd695892c891c54cdac9b7b3602d54214e34b5c1fd032a74b2b88cc84bae58a",
    "verification/cloud/worker-held-count-phases-linux-source-pins-v1.json": "b08a6de2eae00da968f3def7558ec56952b2a2e13378822ec8f743573ff0dbbe",
    "verification/cloud/worker-held-count-phases-source-preparation-v1.json": "d2d11a45d70dfccc22db2c7470cea2051b368702b86d3809f57d442c742e6a12",
    "verification/cloud/worker-held-count-phases-source-review-v1.md": "74c4765b8b40c2af0e437935d2d7423c711e30d084cf9df6fadcdfb1e61becf0",
    "verification/cloud/worker-wait-next-design-v1.md": "ef81f65bb4f17c00a7c121965e62237dd123accd27f571184b4a07c801174686",
    "verification/cloud/rocq_dependencies.py": "e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c",
    "verification/logs/rocq-parallel-worker-claim-machine-closure-checkpoint.json": "e1dc5419c741e412f9c1c0631de22b3559946065bd3634b541bb48f346cdec7d",
}
for path, digest in pins.items():
    assert sha(ROOT / path) == digest, path
plan = json.loads((CLOUD / "worker-held-count-phases-linux-dependencies-v1.json").read_text())
computed = rocq_dependencies.plan(plan["targets"])
assert computed == plan
assert plan["module_count"] == 1715 and sum(len(r["imports"]) for r in plan["modules"].values()) == 19551
source_pins = json.loads((CLOUD / "worker-held-count-phases-linux-source-pins-v1.json").read_text())
assert source_pins == {n: r["sha256"] for n, r in plan["modules"].items()}
historical = json.loads((ROOT / "verification/logs/rocq-parallel-worker-claim-machine-closure-checkpoint.json").read_text())
assert len(historical["objects"]) == 4440
for name, row in historical["objects"].items():
    assert sha(ROOT / "rocq" / (name + ".v")) == row["source_sha256"], name
old = {n for n in plan["modules"] if n in historical["objects"]}
assert len(old) == 1712
for name in old:
    assert source_pins[name] == historical["objects"][name]["source_sha256"]
drafts = {n: source_pins[n] for n in set(plan["modules"]) - old}
assert drafts == {
    "SourceParallelWorkerQueueMutexAvailability": "fb07e024922de49bbb5a14d7a76cb87bb44902ebb277e2e37d4b7b05915a53e4",
    "SourceParallelWorkerStopAvailability": "484c1340ebb6fd1d82b784ed52c9390412b71e0ce6b08349e988321beb7db3cb",
    "SourceSchedulerQueueActorHeldReadPhases": pins["rocq/SourceSchedulerQueueActorHeldReadPhases.v"],
}
source = (ROOT / "rocq/SourceSchedulerQueueActorHeldReadPhases.v").read_text()
assert check_rocq_tokens.forbidden_tokens(source) == []
assert len(re.findall(r"^Theorem\s", source, re.M)) == len(re.findall(r"\bProof\.", source)) == len(re.findall(r"\bQed\.", source)) == 21
code = rocq_dependencies.uncomment(source)
assert not re.search(r"\b(?:admit|Admitted|Axiom|Axioms|Parameter|Parameters|Abort)\b", code)
assert "SourceSchedulerQueueActorIdleRead.complete" not in code
assert "SourceSchedulerQueueActorReadProgress.complete" not in code
assert "SourceSchedulerReadFramedProgress.complete" not in code
assert "SourceTypedRefGetProgress.complete nat unit(ref begun)who" in code
assert "T.threads(ref q)who=T.Returned(inl value)" in code
assert "Inductive Phase:=ReadyRead|DispatchRead|PendingRead|ResumeRead(value:nat)|DoneRead(value:nat)." in code
upstream = ROOT.parent / "upstream-con-leche"
revision = subprocess.check_output(["git", "-C", str(upstream), "rev-parse", "HEAD"], text=True).strip()
assert revision == "e3fd221f1e43826653e210ff725fb2cc3e0d93f0"
upstream_source = upstream / "ConLeche/Driver/ParInstall.lean"
assert sha(upstream_source) == "81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787"
assert upstream_source.read_text().splitlines()[561].strip() == "if !(← sc.stop.get) && (← sc.deferredN.get) == 0 then"
for path, digest in pins.items():
    assert sha(ROOT / path) == digest, path
report = {
    "recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "reviewer": "/root/hol_audit/relational_review",
    "status": "source_only_mathematical_review_cleared_for_fresh_compilation",
    "reviewed_input_sha256": pins, "review_script_sha256": sha(__file__),
    "proof_acceptance": False, "full_port_complete": False,
    "compiler_invoked": False, "kernel_invoked": False, "coqdep_invoked": False,
    "upstream_commit": revision, "upstream_source": str(upstream_source), "upstream_source_sha256": sha(upstream_source),
    "upstream_operand_line": 562,
    "proposed_theorems": 21, "proof_qed_pairs": 21, "forbidden_token_scan_clean": True,
    "dependency_plan_independently_recomputed": True, "module_count": 1715, "import_edge_count": 19551,
    "source_pin_map_exact": True, "historical_prerequisite_source_matches": 1712,
    "historical_main_sources_rehashed_unchanged": 4440, "source_only_drafts": drafts,
    "manual_statement_and_proof_review": [
        "The five PCs exactly constrain the selected queue local through dispatch, Get invocation, pending operation, retained-reply resumption and return.",
        "The continuation is fixed Return(Some value); the held-mutex exception does not permit arbitrary caller programs or exemption sets.",
        "Every Step constructor projects to an existing queue command or a real count-reference tick plus observe_count, on the same shared raw state.",
        "The invariant retains Q.Valid, Quiet, real Held mutex phase, transaction=None and unchanged ordinary protocols for every other active caller.",
        "one derives preservation from the actual queue Step, exact stable-field frame and individual foreign caller protocol theorem; no global selected-caller Free assumption is introduced.",
        "owner and inactive follow from unchanged mutex validity and raw Related; pending_fit follows from the existing pending caller validity, rather than a new premise.",
        "acquired_entry uses actual successful mutex acquisition to derive pre-acquire owner=None/transaction=None and post-acquire Held, then preserves foreign protocols.",
        "returned_protocol restores ordinary active-only protocol because the selected Ready(Return(...)) local is inactive, even while its idle mutex remains Held.",
        "complete constructs two start steps, at most five primitive Get ticks, and two return steps; the returned branch value is the retained physical reply.",
        "The proof consumes no completed whole-read theorem as an endpoint premise. Existing finite primitive Get progress is lifted tick by tick.",
    ],
    "source_review_findings": [],
    "elaboration_status": "Manual source inspection found no definite syntax/elaboration blocker; actual Rocq elaboration, assumption output and independent recursive kernel audit remain unperformed.",
    "limitations": [
        "Count-read interval only: outer worker acquisition/second stop invocation/false reply selection have not been composed.",
        "Physical foreign-holder ticks are real queue execution steps, but their enclosing worker PCs and arbitrary foreign queue/mutex/routing interleavings are not proved here.",
        "Condition wait, wake/reacquire, unlock, recursive StopBegin and StopWait safety projection remain separate obligations.",
        "No initialized-worker shortcut, native reference identity, fairness, wakeup guarantee or whole-worker termination is established.",
        "Provisional dependency parser equality is not actual coqdep reconciliation or proof acceptance.",
    ],
}
with OUT.open("x") as stream:
    json.dump(report, stream, indent=2)
    stream.write("\n")
print(json.dumps({k: report[k] for k in ("status", "proposed_theorems", "module_count", "import_edge_count", "historical_main_sources_rehashed_unchanged", "proof_acceptance")}))
