#!/usr/bin/env python3
"""Freeze source-only notification design; never invokes proof or build tools."""
import datetime
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / "verification/cloud"
OUT = CLOUD / "evidence/worker-refined-notification-design-v1"
DESIGN = CLOUD / "WORKER_REFINED_NOTIFICATION_DESIGN_V1.md"
META = CLOUD / "worker-refined-notification-design-v1.json"
UPSTREAM = Path("/workspace/upstream-con-leche/ConLeche/Driver/ParInstall.lean")
UPSTREAM_SHA = "81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def checked(path, expected=None):
    if path.is_symlink() or not path.is_file():
        raise RuntimeError(f"expected ordinary source file: {path}")
    got = sha(path)
    if expected is not None and got != expected:
        raise RuntimeError(f"source pin mismatch: {path}")
    return {"path": str(path), "realpath": str(path.resolve()), "sha256": got,
            "bytes": path.stat().st_size}

def put(path, value):
    data = value if isinstance(value, bytes) else (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    with path.open("xb") as stream:
        stream.write(data)
    path.chmod(0o444)

if OUT.exists() or META.exists():
    raise RuntimeError("immutable design output already exists")

maps = [
    ("worker-refined-queue-count-linux-dependencies-v1.json", "worker-refined-queue-count-linux-source-pins-v1.json", 1730),
    ("name-physical-reflag-linux-dependencies-v1.json", "name-physical-reflag-linux-source-pins-v1.json", 628),
]
inventory = {}
map_records = []
for plan_name, pin_name, count in maps:
    plan_path, pin_path = CLOUD / plan_name, CLOUD / pin_name
    plan, pins = json.loads(plan_path.read_text()), json.loads(pin_path.read_text())
    if len(plan["modules"]) != count or set(plan["modules"]) != set(pins):
        raise RuntimeError(f"unexpected complete source map: {plan_name}")
    for module, row in plan["modules"].items():
        if row["sha256"] != pins[module]:
            raise RuntimeError(f"map/pins disagreement: {module}")
        path = Path(row["path"])
        if not path.is_absolute():
            path = ROOT / path
        if not path.is_relative_to(ROOT) and path.parent != Path("/workspace/.proof-native/linux-generated"):
            raise RuntimeError(f"unexpected source location: {path}")
        entry = checked(path, row["sha256"])
        previous = inventory.setdefault(str(path), entry)
        if previous != entry:
            raise RuntimeError(f"conflicting source map: {path}")
    for path in (plan_path, pin_path):
        inventory[str(path)] = checked(path)
    map_records.append({"plan": checked(plan_path), "source_pins": checked(pin_path), "module_count": count,
                        "imports": sum(len(row["imports"]) for row in plan["modules"].values()),
                        "preserved": True})

source_names = """
SourceParallelWorkerRefinedFoundation SourceParallelRefinedQueueCore
SourceParallelRefinedQueueCountInvariant SourceParallelRefinedStopInvariant
SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorCallerProtocol
SourceSchedulerMutex SourceSchedulerMutexFinite SourceSchedulerMutexCallerFrames
SourceSchedulerQueueActorIdleMutex SourceSchedulerQueueActorRebase
SourceSchedulerRawDeferredExecution SourceSchedulerDeferredActions
SourceSchedulerQueueActorNotifyAllFramed SourceSchedulerQueueActorNotifyFrame
SourceSchedulerQueueActorTailProgress SourceSchedulerReleaseQueueNotify
SourceSchedulerDeferredTailCaller SourceDeferredCallerProgram
SourceSchedulerDeferredReleasePlan SourceSchedulerQueueActorCallEntry
SourceSchedulerReleaseControl SourceSchedulerReleaseQueueTrace
SourceSchedulerControlledDefer SourceParallelRuntimeControlledDefer
SourceParallelRuntimeCommitInstallControl SourceParallelRuntimeControlledStopFlag
SourceTypedRefSwapFinishControl SourceTypedRefAwait SourceTypedRefHistory
SourceTypedRefThreadFrames SourceSchedulerStopControl
SourceSchedulerControlledStopNotify SourceParallelRuntimeControlledStopNotify
SourceParallelRuntimeStopControl SourceParallelRuntimeStopControlCleanup
SourceParallelPostCommitControl SourceParallelCommitCatchProgram
SourceParallelInstallSpawnPrefix SourceParallelWorkerClaimMachine
SourceParallelInstallTaskOrigins SourceParallelInstallBody
SourcePromiseSignalInstruction SourcePromiseFineSchedulerExecution
SourcePromiseCallerAmbient SourceParallelCallerMachine
SourceParallelWorkerWaitEntryPhases SourcePromiseInstallerControlledTail
SourceSchedulerQueueActorHeldReadInterference SourceSchedulerIdleMutexActions
""".split()
anchors = []
for name in source_names:
    path = ROOT / "rocq" / (name + ".v")
    item = checked(path)
    inventory[str(path)] = item
    lines = path.read_text().splitlines()
    item = dict(item)
    item["declaration_anchors"] = [
        {"line": i, "text": line.strip()}
        for i, line in enumerate(lines, 1)
        if re.match(r"^(?:Local )?(?:Definition|Inductive|Record|Theorem|Lemma)\s", line)
    ]
    anchors.append(item)

upstream_item = checked(UPSTREAM, UPSTREAM_SHA)
inventory[str(UPSTREAM)] = upstream_item
upstream_lines = UPSTREAM.read_bytes().splitlines(keepends=True)
ranges = [
    ("scheduler_fields", 476, 484), ("release", 498, 516),
    ("next_ready", 550, 565), ("shared_commit_fields", 571, 589),
    ("install_publish_and_commit_signal", 605, 646),
    ("defer_record", 650, 655), ("worker_install_call", 673, 685),
    ("stop_workers", 691, 698), ("commit_wait_resource", 714, 730),
    ("commit_self_install_and_defer", 779, 789),
    ("construction_and_spawn", 982, 996),
    ("exception_stop", 1017, 1023), ("normal_report_and_stop", 1024, 1050),
]
range_records = []
for name, start, end in ranges:
    data = b"".join(upstream_lines[start - 1:end])
    range_records.append({"name": name, "first_line": start, "last_line": end,
                          "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)})

design_item = checked(DESIGN)
script_item = checked(Path(__file__).resolve())
inventory[str(DESIGN)] = design_item
inventory[str(Path(__file__).resolve())] = script_item
before = list(inventory.values())
OUT.mkdir()
put(OUT / "before-inventory.json", before)
put(OUT / DESIGN.name, DESIGN.read_bytes())
put(OUT / "source-anchors.json", anchors)
for name, start, end in ranges:
    put(OUT / (name + ".lean.txt"), b"".join(upstream_lines[start - 1:end]))

record = {
    "schema": "worker-refined-notification-source-design-v1",
    "created_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "design": design_item, "freeze_script": script_item,
    "implementation_authorized": False, "implementation_performed": False,
    "proof_acceptance": False, "ready": False, "full_port_complete": False,
    "actual_jobs": [], "active_main_evidence_read": False,
    "upstream": {**upstream_item, "commit": "e3fd221f1e43826653e210ff725fb2cc3e0d93f0", "ranges": range_records},
    "source_anchor_inputs": anchors, "preserved_complete_source_maps": map_records,
    "immediate_proposal": "transport-only definitions and lemmas; no refined Step or provider reachability",
    "transport_interfaces": ["sleeping_iff", "wake_one_tasks", "wake_all_tasks", "wake_one_invariant",
        "wake_all_invariant", "notification_frames", "stop_fit_transport", "finite_notification_choice"],
    "provider_control_blockers": [
        "No InstallRunning/release/defer/provider task PC in frozen R",
        "mainPC remains spawn-prefix; no commit/catch/report-to-stop transition",
        "Actor 0 absent worker task currently implies Returned and Free",
        "Actor 0 absent stop classification implies Available, not WaitingSwap true",
        "Await.Fits has no Swap constructor; new main Swap fit required",
        "Legacy PopRunning grammar does not prove exact pop residual",
        "Existing whole-call wrappers do not update all authoritative sleeping task PCs",
        "Commit notification uses a different mutex/condition resource",
    ],
    "conditional_projection": "Old fit views only at explicitly compatible main Free/Available phases; never old R.Step/W.Step/Runs for new control",
    "no_claims": ["source-selected provider yet", "enclosing initialized main path", "AM.Valid during exceptional held reads",
        "whole worker recurrence", "eventual acquisition", "fairness", "native resource identity", "final port completion"],
}
put(META, record)
put(OUT / META.name, META.read_bytes())
after = [checked(Path(item["path"]), item["sha256"]) for item in before]
if before != after:
    raise RuntimeError("source path or metadata changed during design freeze")
put(OUT / "after-inventory.json", after)
manifest = [{"path": str(p.relative_to(ROOT)), "sha256": sha(p), "bytes": p.stat().st_size}
            for p in sorted(OUT.iterdir()) if p.is_file()]
put(OUT / "manifest.json", {"schema": "source-design-immutable-manifest-v1", "files": manifest,
    "preserved_inventory_count": len(before), "all_before_after_equal": True,
    "proof_acceptance": False, "full_port_complete": False})
DESIGN.chmod(0o444)
Path(__file__).chmod(0o444)
print(json.dumps({"design_sha256": sha(DESIGN), "metadata_sha256": sha(META),
                  "manifest_sha256": sha(OUT / "manifest.json"), "preserved_paths": len(before)}, sort_keys=True))
