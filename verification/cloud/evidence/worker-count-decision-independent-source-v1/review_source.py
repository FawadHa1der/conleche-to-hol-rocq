#!/usr/bin/env python3
"""Independent source/map review only. Never launches Rocq or acquires locks."""
import hashlib
import json
import re
import sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / "verification/cloud"
sys.path.insert(0, str(CLOUD))
sys.path.insert(0, str(ROOT / "verification"))
import rocq_dependencies as dep
import check_rocq_tokens as scanner


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(name):
    return json.loads((CLOUD / name).read_text())


expected = {
    "rocq/SourceSchedulerQueueActorHeldReadValue.v": "2d7bc0788ff7080dcc54948d39acf5bc3b1ccb5b3d442d29ea21886ee8a8efa8",
    "rocq/SourceParallelWorkerCountDecision.v": "d5f6baa2457b9172882bef98ac017ed4fc899f49e563fa924986ba8919ab7544",
    "verification/cloud/worker-count-decision-linux-dependencies-v1.json": "d0183f0177fa05493a193d3650a05b1631c3efae68cb9980d340fc2c1ea543c0",
    "verification/cloud/worker-count-decision-linux-source-pins-v1.json": "455c14fe3bd5098358bf73c2bf3cc2e56a7eb7cf268d8693b004abf0319dcea2",
    "verification/cloud/worker-count-decision-source-preparation-v1.json": "0006809ed147bd4e50a60e6c5b30fd659d21253a30c7315e346074d367bd0e56",
    "verification/cloud/worker-held-count-continuation-linux-dependencies-v1.json": "7b347f9d77d69fac97f517c0ea3292d72ed625c9c2904e17ac4ebcafae7cef14",
    "verification/cloud/worker-held-count-continuation-linux-source-pins-v1.json": "e9d4130c1964597bc350387acd43512b8599040acba39c1b346142d657e9221f",
    "verification/logs/rocq-parallel-worker-claim-machine-closure-checkpoint.json": "e1dc5419c741e412f9c1c0631de22b3559946065bd3634b541bb48f346cdec7d",
    "verification/cloud/rocq_dependencies.py": "e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c",
}
inputs = {str(ROOT / name): sha for name, sha in expected.items()}
for name, sha in inputs.items():
    require(digest(Path(name)) == sha, f"frozen input changed: {name}")

plan = read("worker-count-decision-linux-dependencies-v1.json")
pins = read("worker-count-decision-linux-source-pins-v1.json")
prep = read("worker-count-decision-source-preparation-v1.json")
previous = read("worker-held-count-continuation-linux-dependencies-v1.json")
previous_pins = read("worker-held-count-continuation-linux-source-pins-v1.json")
require(plan == dep.plan(plan["targets"]), "independently regenerated dependency map differs")
require(plan["module_count"] == len(plan["modules"]) == len(plan["order"]) == 1722, "module count")
require(len(plan["targets"]) == 7, "target count")
require(plan["proof_acceptance"] is False and plan["full_port_complete"] is False, "plan acceptance")
require(prep["proof_acceptance"] is False and prep["full_port_complete"] is False, "preparation acceptance")
require(all(prep[k] is False for k in ("compiler_attempted", "coqdep_attempted", "kernel_attempted")), "source-only preparation")
require(pins == {name: row["sha256"] for name, row in plan["modules"].items()}, "incomplete pins")
require(len(previous["modules"]) == 1717, "previous module count")
require(all(plan["modules"].get(name) == row for name, row in previous["modules"].items()), "prior row changed")
require(all(pins[name] == sha for name, sha in previous_pins.items()), "prior pin changed")
edges = sum(len(row["imports"]) for row in plan["modules"].values())
require(edges == 19662, "edge count")
for name, row in plan["modules"].items():
    path = ROOT / row["path"]
    require(digest(path) == row["sha256"], f"source changed: {name}")
    require(dep.imports(path) == row["imports"], f"imports changed: {name}")
    inputs[str(path)] = row["sha256"]

historical = json.loads((ROOT / "verification/logs/rocq-parallel-worker-claim-machine-closure-checkpoint.json").read_text())["objects"]
require(len(historical) == 4440, "historical count")
for name, row in historical.items():
    path = ROOT / "rocq" / (name + ".v")
    require(digest(path) == row["source_sha256"], f"historical source changed: {name}")
    inputs[str(path)] = row["source_sha256"]
baseline = {name for name in plan["modules"] if name in historical}
require(len(baseline) == 1715, "historical prerequisite count")
require(set(plan["modules"]) - baseline == set(plan["targets"]), "unexpected source-only prerequisites")
require(all(pins[name] == historical[name]["source_sha256"] for name in baseline), "historical source mismatch")

upstream = Path("/workspace/upstream-con-leche/ConLeche/Driver/ParInstall.lean")
require(digest(upstream) == "81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787", "upstream source changed")
inputs[str(upstream)] = digest(upstream)
require(upstream.read_text().splitlines()[561:564] == [
    "    if !(← sc.stop.get) && (← sc.deferredN.get) == 0 then",
    "      sc.cv.wait sc.lock",
    "    sc.lock.unlock",
], "upstream branch mapping")

statements = {}
for name, count in (("SourceSchedulerQueueActorHeldReadValue", 9), ("SourceParallelWorkerCountDecision", 11)):
    source = (ROOT / "rocq" / (name + ".v")).read_text()
    require(scanner.forbidden_tokens(source) == [], f"forbidden source tokens: {name}")
    code = dep.uncomment(source)
    declarations = re.findall(r"(?ms)^(?:Theorem|Lemma)\s+.*?\nProof\.", code)
    require(len(declarations) == len(re.findall(r"\bQed\.", code)) == count, f"proof count: {name}")
    statements[name] = [text[:-len("\nProof.")].strip() for text in declarations]

for path, sha in inputs.items():
    require(digest(Path(path)) == sha, f"review input changed while reading: {path}")

report = {
    "schema": 1,
    "recorded_utc": datetime.now(timezone.utc).isoformat(),
    "reviewer": "/root/obligation_audit",
    "status": "source_scope_and_complete_map_review_cleared_actual_elaboration_pending",
    "review_script_sha256": digest(Path(__file__)),
    "frozen_inputs": expected,
    "module_count": 1722,
    "import_edges": edges,
    "independent_dependency_regeneration_equal": True,
    "previous1717_rows_and_pins_unchanged": True,
    "historical_prerequisites": 1715,
    "historical_main4440_sources_rehashed_unchanged": True,
    "all_reviewed_files_unchanged_at_finish": True,
    "reviewed_file_count": len(inputs),
    "reviewed_file_map_sha256": hashlib.sha256(json.dumps(inputs, sort_keys=True, separators=(",", ":")).encode()).hexdigest(),
    "statements": statements,
    "held_read_value_findings": [
        "no_writer projects the count-reference Safe predicate from existing Q/shared validity. Existing transaction=None and Related derive active=None through L.inactive, which reduces count_permit to None. It assumes neither no-writer permission nor an unoccupied/occupied physical cell.",
        "read_event applies the existing ReadOnlyValue.tick theorem to Good(current staged count) and derived Safe None. Any caller's actual tick can only be Silent or Read of that value: modify and swap releases are excluded.",
        "observed_control and value_one preserve the entire staged control across allowed count observations; all other held-read steps leave the staged count definitionally unchanged.",
        "Coherent is history-derived. A successful fresh H.Get invocation installs WaitingGet and eliminates the stale Returned case. During each actual tick, ReplyEvent.tick classifies a retained reply as old, actual Read, or Swap; induction handles old, readonly value handles Read, and SafeNone excludes Swap.",
        "Actual resume consumes the physical Returned reply; phase finish retains its proven value. coherent_history and value_history induct over genuine L.Runs and use L.one to restore the unchanged invariant at each step.",
        "returned_current derives answer=current staged count, unchanged staged value from entry, and P.Good(answer) at exit from ReadyRead-to-DoneRead history. It does not assert cell=Some(answer): another reader may hold the cell.",
        "idle_size derives staged count=tree size from existing raw lock Valid and L.inactive. It does not supply a current-count equality as a premise."
    ],
    "decision_findings": [
        "The modeled branch tests the physically retained nat reply with eqb 0, conditional on the physically retained false stop reply. The Step constructor requires the actual O.run result and imposes no fabricated current-count or resulting-state equality.",
        "Resources retains the existing DoneRead invariant. action derives owner=Some who and Held from that invariant, then reduces the actual M.wait/M.unlock definitions to M.leave Sleeping/Released. allowed independently derives active=None for both operations.",
        "after_valid uses actual idle-mutex preservation for Q.Valid and Quiet and the returned caller's ordinary active protocol. after_fields preserves outer Frames, count reference and staged value, sets owner=None, and records exactly Sleeping on zero or Released on nonzero.",
        "ambient and caller project the chosen real primitive through the existing queue and promise-caller semantics. Concrete with_mutex preserves the routing records, so no endpoint equivalence premise is introduced.",
        "complete_decision constructs a genuine fresh L.complete history of at most nine steps, invokes returned_current and idle_size on that history, and then constructs exactly one enabled wait-entry/unlock primitive.",
        "initialized_decision starts from a single initialized old W history at WaitBoundary, derives the request and consumes conditional actual acquisition, then composes the actual ordered stop history and held-count history. With false stop reply it constructs at most twenty modeled steps including one decision primitive, retaining both replies and the original task origin. It does not assume a completed count endpoint."
    ],
    "upstream": {
        "commit": "e3fd221f1e43826653e210ff725fb2cc3e0d93f0",
        "path": str(upstream),
        "sha256": digest(upstream),
        "lines": [562, 563, 564],
        "scope": "false second stop reply; fresh held deferredN read and retained-value comparison; atomic wait entry on zero or immediate unlock on nonzero"
    },
    "limitations": [
        "Source review only: no coqdep, elaboration, compilation, kernel check or assumptions audit has been run for these drafts by this reviewer.",
        "Conditional successful mutex acquisition and a constructed finite modeled schedule are required. No arbitrary scheduling, acquisition fairness or wakeup fairness is proved.",
        "SleepEntered is atomic release-and-register-as-sleeping only. No wake, reacquisition, wait return, post-wait unlock or recursive nextReady completion is covered.",
        "The true-stop branch remains the earlier unlock-entry boundary; the new initialized theorem describes the false-stop branch only.",
        "Separate new phases preserve the old WaitBoundary as origin. No all-old-worker-invariants theorem, foreign outer-PC mapping, native reference/condition-variable identity, platform refinement or complete upstream correspondence is claimed."
    ],
    "proof_tools_launched": False,
    "proof_lock_acquired": False,
    "proof_acceptance": False,
    "full_port_complete": False,
}
out = CLOUD / "worker-count-decision-independent-source-review-v1.json"
with out.open("x") as stream:
    json.dump(report, stream, indent=2)
    stream.write("\n")
print(json.dumps({"report": str(out), "sha256": digest(out), "modules": 1722, "edges": edges, "historical_sources": 4440, "proof_acceptance": False}))
