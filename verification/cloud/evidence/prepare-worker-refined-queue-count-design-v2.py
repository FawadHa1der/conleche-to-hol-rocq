#!/usr/bin/env python3
"""Freeze a source-only design; no build tools, active artifacts, or locks."""
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True


def forbidden(*args, **kwargs):
    raise RuntimeError("source-only preparation forbids processes and locks")


subprocess.Popen = forbidden
os.system = forbidden
fcntl.flock = forbidden
repo = Path(__file__).resolve().parents[3]
cloud = repo / "verification/cloud"
out = cloud / "evidence/worker-refined-queue-count-design-v2"
if out.exists():
    raise RuntimeError("refusing to overwrite a previous design attempt")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, value):
    with path.open("x") as handle:
        json.dump(value, handle, indent=2, sort_keys=True)
        handle.write("\n")


def allowed(path):
    resolved = path.resolve(strict=True)
    if not any(resolved.is_relative_to(root) for root in (
        repo, Path('/workspace/.proof-native/linux-generated'),
        Path('/workspace/upstream-con-leche'),
    )):
        raise RuntimeError(f"outside approved source-only roots: {path}")
    return resolved


spec = {
    "SourceParallelWorkerRefinedFoundation": ["IdlePC", "PC", "legacy_view", "embed", "StopPending", "CountPending", "Step", "embedded_view_at", "selected_entry_invariant", "step_other"],
    "SourceParallelHeldEntryRuntime": ["entered", "Ready", "Step"],
    "SourceParallelRefinedStopInvariant": ["pending", "Invariant"],
    "SourceParallelWorkerClaimMachine": ["WorkerPC", "Step", "initialized_scheduler", "initial_reference_values"],
    "SourceParallelWorkerQueueMutexAvailability": ["record_frame", "protocol_frame", "expected", "Returned", "Tracked", "protocol_step", "protocol_reachable", "tracked_step", "tracked_reachable", "selected_returned", "selected_free"],
    "SourceParallelWorkerClaimAllocation": ["Future", "future_step"],
    "SourceParallelWorkerWaitEntryPhases": ["with_mutex", "Locked", "count_entry", "acquired_locked"],
    "SourceSchedulerQueueActorHeldReadPhases": ["wanted", "Held", "OtherProtocol", "Invariant", "Step", "stable", "one", "owner", "inactive", "pending_fit", "returned_protocol", "entered", "acquired_entry"],
    "SourceSchedulerQueueActorHeldReadValue": ["Coherent", "no_writer", "read_event", "observed_control", "coherent_one", "returned_current", "idle_size"],
    "SourceSchedulerQueueActorState": ["Local", "Valid", "Quiet", "shared_valid"],
    "SourceSchedulerActorQuiet": ["CountReady", "Valid"],
    "SourceSchedulerCallerQuiet": ["Read", "Count"],
    "SourceTypedRefQuiet": ["Quiet", "no_tick"],
    "SourceSchedulerCountReadCaller": ["Control", "Valid"],
    "SourceSchedulerCountModifyCaller": ["Control", "Valid", "callback"],
    "SourceSchedulerQueueActorExecution": ["refresh", "count_refresh", "Step", "one"],
    "SourceSchedulerQueueActorCallerProtocol": ["Valid", "count_refresh", "one", "returned"],
    "SourceSchedulerQueueActorActiveProtocol": ["Active", "Valid", "count_refresh", "idle"],
    "SourceSchedulerQueueActorAmbientExecution": ["Valid", "one"],
    "SourceSchedulerQueueActorIdleMutex": ["apply_mutex", "preserved", "other_protocol"],
    "SourceSchedulerIdleMutexActions": ["Allowed", "waiting_other", "other_awake"],
    "SourceSchedulerIdleMutexFacts": ["acquired", "before_acquire"],
    "SourceSchedulerMutex": ["begin", "acquire", "unlock", "wait", "Valid"],
    "SourceSchedulerMutexCallerFrames": ["requested", "acquired", "unlocked"],
    "SourceSchedulerDeferredLock": ["Valid", "inactive_agreement", "sync"],
    "SourceSchedulerRawDeferredState": ["Related", "Valid"],
    "SourceDeferredConcurrentRefs": ["Valid", "observe_count"],
    "SourceDeferredStageCallbacks": ["count_permit"],
    "SourceTypedRefSingleWriter": ["SafePhase", "Safe"],
    "SourceTypedRefReadOnlyValue": ["ReadEvent", "tick", "fresh_get"],
    "SourceTypedRefReplyEvent": ["Released", "tick"],
    "SourceTypedRefThreadFrames": ["invoke_owner", "tick_other"],
    "SourceTypedRefAwait": ["Fits", "invoked", "ticked"],
    "SourceSchedulerQueueActorPhysicalHistory": ["only", "finite_mutex"],
    "SourceDeferredMutexProjection": ["count_observed"],
    "SourceDeferredCountAwait": ["observed_count"],
}

inputs = {}
anchors = []
boundary = re.compile(r"^(?:Definition|Lemma|Theorem|Corollary|Proposition|Inductive|Record|Section|End|Module|Print|Context|Variables?)\b", re.M)
for stem, names in spec.items():
    path = repo / "rocq" / (stem + ".v")
    allowed(path)
    content = path.read_text()
    inputs[str(path)] = digest(path)
    for name in names:
        matches = list(re.finditer(r"^(Definition|Lemma|Theorem|Corollary|Proposition|Inductive|Record)\s+" + re.escape(name) + r"\b", content, re.M))
        if len(matches) != 1:
            raise RuntimeError(f"ambiguous/missing declaration {stem}.{name}")
        start = matches[0].start()
        following = boundary.search(content, matches[0].end())
        end = following.start() if following else len(content)
        block = content[start:end]
        if matches[0].group(1) in ("Lemma", "Theorem", "Corollary", "Proposition"):
            stop = block.find("Qed.")
            if stop < 0:
                raise RuntimeError(f"not a completed source proof: {stem}.{name}")
            block = block[:stop + len("Qed.")]
        else:
            block = block.rstrip()
        proof = block.find("Proof.")
        header = block if proof < 0 else block[:proof].rstrip()
        anchors.append({
            "file": str(path.relative_to(repo)), "declaration": stem + "." + name,
            "kind": matches[0].group(1), "start_line": content.count("\n", 0, start) + 1,
            "source_sha256": inputs[str(path)],
            "declaration_block_sha256": hashlib.sha256(block.encode()).hexdigest(),
            "statement_or_definition_sha256": hashlib.sha256(header.encode()).hexdigest(),
        })

preserved = {}
for directory in ("worker-refined-foundation-source-v1", "worker-refined-stop-source-v1"):
    manifest = cloud / "evidence" / directory / "manifest.json"
    preserved[str(manifest)] = digest(manifest)
    for name, expected in json.loads(manifest.read_text())["files_sha256"].items():
        path = repo / name
        allowed(path)
        if digest(path) != expected:
            raise RuntimeError(f"frozen manifest mismatch: {path}")
        preserved[str(path)] = expected
    for filename in ("current-source-sha256.json", "preserved-inputs-sha256.json"):
        inventory = cloud / "evidence" / directory / filename
        for name, expected in json.loads(inventory.read_text()).items():
            path = Path(name)
            allowed(path)
            if digest(path) != expected:
                raise RuntimeError(f"frozen input mismatch: {path}")
            if str(path) in preserved and preserved[str(path)] != expected:
                raise RuntimeError(f"conflicting preserved source pin: {path}")
            preserved[str(path)] = expected

prior_manifest = cloud / 'evidence/worker-refined-queue-count-design-v1/manifest.json'
preserved[str(prior_manifest)] = digest(prior_manifest)
for name, expected in json.loads(prior_manifest.read_text())["files_sha256"].items():
    path = repo / name
    allowed(path)
    if digest(path) != expected:
        raise RuntimeError(f"preserved design v1 changed: {path}")
    preserved[str(path)] = expected

upstream = Path('/workspace/upstream-con-leche/ConLeche/Driver/ParInstall.lean')
allowed(upstream)
if digest(upstream) != '81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787':
    raise RuntimeError('upstream source anchor changed')
inputs[str(upstream)] = digest(upstream)
document = cloud / "WORKER_REFINED_QUEUE_COUNT_DESIGN_V2.md"
inputs[str(document)] = digest(document)
inputs[str(Path(__file__).resolve())] = digest(Path(__file__).resolve())
for name in ("WORKER_REFINED_MACHINE_DESIGN_V2.md", "worker-held-entry-physical-scope-audit-v1.json",
             "worker-refined-stop-independent-source-review-v1.json"):
    path = cloud / name
    inputs[str(path)] = digest(path)

foundation = (repo / 'rocq/SourceParallelWorkerRefinedFoundation.v').read_text()
worker = (repo / 'rocq/SourceParallelWorkerClaimMachine.v').read_text()
refined_rules = re.findall(r'^ \|([a-z_]+):', foundation.split('Inductive Step:', 1)[1].split('Inductive Runs:', 1)[0], re.M)
old_rules = re.findall(r'^ \|([a-z_]+):', worker.split('Inductive Step:', 1)[1].split('Inductive Runs:', 1)[0], re.M)
old_pcs = re.findall(r'^ \|([A-Za-z_]+)', worker.split('Inductive WorkerPC:=', 1)[1].split('Record Task:=', 1)[0], re.M)
if (len(refined_rules), len(old_rules), len(old_pcs)) != (16, 24, 15):
    raise RuntimeError('source control boundary changed')

out.mkdir()
write_json(out / 'source-declaration-anchors.json', anchors)
write_json(out / 'preserved-inputs-sha256.json', preserved)
snapshot = out / document.name
with snapshot.open('xb') as handle:
    handle.write(document.read_bytes())
receipt = {
    "schema": "worker_refined_queue_count_design_v2",
    "recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "status": "source_only_proposed_guarded_lemmas_and_invariant_not_implemented",
    "input_sha256": inputs,
    "declaration_anchors": {"path": str((out / 'source-declaration-anchors.json').relative_to(repo)), "sha256": digest(out / 'source-declaration-anchors.json'), "count": len(anchors)},
    "preservation": {"path": str((out / 'preserved-inputs-sha256.json').relative_to(repo)), "sha256": digest(out / 'preserved-inputs-sha256.json'), "files_rehashed": len(preserved), "frozen_foundation_stop_prior_source_maps_unchanged": True},
    "refined_rule_names": refined_rules, "old_prefix_rule_names": old_rules,
    "old_worker_pc_names": old_pcs, "only_old_pc_exempt_from_returned_local": "PopRunning",
    "proposed_first_slice": [
        "successful count tick derives Reading/Counting Pending local from Quiet",
        "actual pending local plus Valid derives exact Await request fit",
        "actual acquisition derives owner/Held/active None/no transaction",
        "protected active None derives Safe None without a physical Some-cell premise",
        "phase-independent actual count refresh preserves held invariant/value/coherence",
        "actual retained replies and foreign request frames are preserved explicitly",
    ],
    "unproved_design_obligations": [
        "all six proposed additive lemmas and their elaboration",
        "phase-indexed all-actor queue/count relation and all sixteen preservation cases",
        "history-derived Coherent and physical reply retention",
        "exact legacy pop residual relation before adding old pop commands",
        "all-actor source notifier updates, remaining legacy/main rules and progress schedules",
    ],
    "prior_scope_exclusions_retained": ["no old Entry/Runs-to-C.Step composition", "no old W recurrence from WaitBoundary", "no notification/provider/fairness/native identity/full checker acceptance"],
    "implementation_written": False, "compiler_executed": False, "coqdep_executed": False,
    "kernel_executed": False, "proof_lock_acquired": False, "active_main_evidence_accessed": False,
    "execution_authorization": False, "ready": False, "proof_acceptance": False, "full_port_complete": False,
}
for name, expected in {**preserved, **inputs}.items():
    path = Path(name)
    allowed(path)
    if digest(path) != expected:
        raise RuntimeError(f"input changed during source-only design preparation: {path}")
receipt_path = cloud / 'worker-refined-queue-count-design-v2.json'
write_json(receipt_path, receipt)
members = list(out.iterdir()) + [document, Path(__file__).resolve(), receipt_path]
manifest = {"schema": "worker_refined_queue_count_design_freeze_v2", "files_sha256": {str(p.relative_to(repo)): digest(p) for p in sorted(members)}, "proof_acceptance": False, "full_port_complete": False}
write_json(out / 'manifest.json', manifest)
for path in members + [out / 'manifest.json']:
    path.chmod(0o444)
print(json.dumps({"design": digest(document), "receipt": digest(receipt_path), "manifest": digest(out / 'manifest.json'), "declaration_anchors": len(anchors), "preserved_files_rehashed": len(preserved)}, indent=2))
