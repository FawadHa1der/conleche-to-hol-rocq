#!/usr/bin/env python3
"""Bounded independent source-design audit; no proof or execution jobs."""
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
    raise RuntimeError('design review forbids child processes and proof locks')


subprocess.Popen = forbidden
os.system = forbidden
fcntl.flock = forbidden
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
FROZEN = CLOUD / 'evidence/worker-refined-notification-design-v1'
checked = {}
resolved = {}


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def pin(path, expected=None):
    path = Path(path)
    if not path.is_absolute():
        path = ROOT / path
    source_roots = (ROOT, Path('/workspace/upstream-con-leche'),
                    Path('/workspace/.proof-native/linux-generated'))
    need(any(path.is_relative_to(base) for base in source_roots), 'outside source roots')
    target = path.resolve(strict=True)
    need(any(target.is_relative_to(base) for base in source_roots), 'source alias escaped roots')
    need(not path.is_symlink() and path.is_file(), 'non-ordinary source input')
    got = sha(path)
    need(expected is None or got == expected, 'hash mismatch: '+str(path))
    need(str(path) not in checked or checked[str(path)] == got, 'input changed during review')
    checked[str(path)] = got
    resolved[str(path)] = str(target)
    return path


def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, 'duplicate JSON key')
        result[key] = value
    return result


def read_json(path, expected=None):
    return json.loads(pin(path, expected).read_bytes(), object_pairs_hook=unique)


def record(item):
    path = pin(item['path'], item['sha256'])
    need(path.stat().st_size == item['bytes'], 'byte length mismatch')
    if 'realpath' in item:
        need(str(path.resolve()) == item['realpath'], 'frozen realpath differs')
    return path


design_sha = '7b1dc1bb9e5947da7c59c5c82530a60a5a2a0467b6551a73a75f35b3efcf8d26'
meta_sha = '6dde8f78724702c954eba25744492f02ebfd87f3410fca04ceb6ceacd5bad4fb'
manifest_sha = '39b01139f61e7ef6ef7223ffa585ab50e652d763bfdf416a5f3c3db337c8acff'
pin(CLOUD / 'WORKER_REFINED_NOTIFICATION_DESIGN_V1.md', design_sha)
meta = read_json(CLOUD / 'worker-refined-notification-design-v1.json', meta_sha)
manifest = read_json(FROZEN / 'manifest.json', manifest_sha)
for entry in manifest['files']:
    record(entry)
before = read_json(FROZEN / 'before-inventory.json')
after = read_json(FROZEN / 'after-inventory.json')
need(before == after and len(before) == 2348, 'frozen preservation inventory differs')
need(len({entry['path'] for entry in before}) == len(before), 'duplicate preserved path')
for entry in before:
    record(entry)
record(meta['design'])
record(meta['freeze_script'])
need(meta['design']['sha256'] == design_sha, 'design linkage differs')
need(len(meta['source_anchor_inputs']) == 50, 'source anchor count differs')
for entry in meta['source_anchor_inputs']:
    lines = record(entry).read_text().splitlines()
    actual = [{'line': i, 'text': line.strip()} for i, line in enumerate(lines, 1)
              if re.match(r'^(?:Local )?(?:Definition|Inductive|Record|Theorem|Lemma)\s', line)]
    need(actual == entry['declaration_anchors'], 'source declaration anchors differ')
need(read_json(FROZEN / 'source-anchors.json') == meta['source_anchor_inputs'], 'anchor sidecar differs')
upstream = record(meta['upstream'])
need(meta['upstream']['commit'] == 'e3fd221f1e43826653e210ff725fb2cc3e0d93f0', 'upstream label differs')
lines = upstream.read_bytes().splitlines(keepends=True)
need(len(meta['upstream']['ranges']) == 13, 'upstream range count differs')
for entry in meta['upstream']['ranges']:
    data = b''.join(lines[entry['first_line']-1:entry['last_line']])
    need(hashlib.sha256(data).hexdigest() == entry['sha256'] and len(data) == entry['bytes'], 'range mismatch')
    need(pin(FROZEN / (entry['name']+'.lean.txt'), entry['sha256']).read_bytes() == data, 'range snapshot mismatch')
provider_lines = [i for i, line in enumerate(lines, 1) if b'notifyOne' in line or b'notifyAll' in line]
need(provider_lines == [515, 644, 655, 695], 'upstream provider enumeration differs')
map_counts = []
for entry in meta['preserved_complete_source_maps']:
    plan = read_json(record(entry['plan']))
    pins = read_json(record(entry['source_pins']))
    need(len(plan['modules']) == entry['module_count'] and set(plan['modules']) == set(pins), 'preserved map differs')
    need(sum(len(row['imports']) for row in plan['modules'].values()) == entry['imports'], 'preserved edge count differs')
    for module, row in plan['modules'].items():
        need(row['sha256'] == pins[module], 'map/pins mismatch')
        pin(row['path'], row['sha256'])
    map_counts.append(entry['module_count'])
need(map_counts == [1730, 628], 'unexpected preserved maps')
for key in ('ready', 'implementation_authorized', 'implementation_performed', 'proof_acceptance', 'full_port_complete', 'active_main_evidence_read'):
    need(meta[key] is False, 'design has execution or acceptance claim')
need(meta['actual_jobs'] == [], 'design records unexpected jobs')
interfaces = ['sleeping_iff', 'wake_one_tasks', 'wake_all_tasks', 'wake_one_invariant',
              'wake_all_invariant', 'notification_frames', 'stop_fit_transport', 'finite_notification_choice']
need(meta['transport_interfaces'] == interfaces, 'transport interface set differs')

# Preserve the earlier physical-entry limitation explicitly; this audit does
# not promote a view equality, an extended runtime step, or an initialized
# overlay execution into the old caller/worker transition relation.
gap = read_json(CLOUD / 'worker-held-entry-physical-scope-audit-v1.json',
    'b8176052d1a3850e5f1a11df3a35ef5c5e07e6942d34a651522b884fb6e86ced')
pin(CLOUD / 'WORKER_HELD_ENTRY_PHYSICAL_SCOPE_AUDIT_V1.md', gap['note_sha256'])
need(gap['entry_changes_caller_queue_local'] is True and gap['entry_is_old_caller_stutter'] is False,
     'entry scope limitation differs')
need(gap['whole_entry_or_combined_runs_to_C_Step_composition_proved'] is False,
     'old caller projection unexpectedly accepted')
for name in ('SourceParallelHeldEntryRuntime', 'SourceSchedulerDeferredLock',
             'SourceSchedulerRawDeferredInterleave', 'SourceDeferredConcurrentExecution',
             'SourceDeferredTreeModifyOnly'):
    pin(ROOT / 'rocq' / (name+'.v'))
pin(Path(__file__))
for path, digest in checked.items():
    need(sha(path) == digest and str(Path(path).resolve(strict=True)) == resolved[path],
         'input changed or alias retargeted during review')

receipt = {
    'schema': 'worker_refined_notification_independent_source_design_review_v1',
    'reviewer': '/root/obligation_audit/queue_count_peer',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'design_review_pass': True,
    'design_sha256': design_sha,
    'metadata_sha256': meta_sha,
    'frozen_manifest_sha256': manifest_sha,
    'transport_interfaces_reviewed': {
        'sleeping_iff': 'TaskFit exhausts None, all15 Legacy PCs and all8 Idle constructors. CP.Valid reduces to MP.Valid; MP.not_sleeping excludes ordinary callers, including pending acquisition. Only Idle Sleeping permits a physical Sleeping phase. No completeness premise is needed.',
        'wake_one_tasks': 'The actual M.wake equation forces its selected phase Sleeping. sleeping_iff yields the authoritative task, whose origin/timing/range are retained when only its PC changes to Reacquiring. M.awakened preserves owner; all other task entries stay literal.',
        'wake_all_tasks': 'Pointwise wake_task and M.notify_all change exactly Sleeping to Reacquiring for every actor. Every nonsleeper is unchanged; no ownership is granted. The no-sleepers conclusion holds immediately, not after arbitrary future steps.',
        'wake_one_invariant': 'Raw notify preserves shared validity. QueueActorRebase.valid/quiet applies globally: tree/count phases are unchanged and every Acquiring phase remains Acquiring. MP.rebase handles nonsleeping CP callers. Held readers retain Held, inactive/transaction, full count value/reply and outer false stop. This uses no global AM.Valid or selected-Returned actor premise.',
        'wake_all_invariant': 'The same rebase argument works for every actor under notify_all, with finite support preserved by MutexFinite.one. TaskFit switches only Sleeping to Reacquiring. TreeOnly observes the unchanged tree reference; no single-actor step_other premise is used.',
        'notification_frames': 'R.mutex_common expands through E.with_mutex/W.queued, CallerMachine.scheduled, PromiseCallerAmbient.scheduled, FineSchedulerExecution.scheduled and IdleMutex.apply_mutex/Actions.sync. These setters retain queue locals, routing, tree/count references, active/transaction, outer stop, separate commit mutex/wait, promise and installer states, pending map, live/self/counters and origins/drain/main.',
        'stop_fit_transport': 'The stop classifier is false at both Sleeping and Reacquiring. Pointwise task remapping preserves busy and the full outer reference is unchanged. S.Invariant and separately supplied history/Good witnesses therefore transport verbatim; this is not a main Swap preservation theorem.',
        'finite_notification_choice': 'SourceSchedulerMutexFinite.notify constructively gives an actual sleeper/wake equation or all-actor absence of sleepers. G.Core supplies its finite support. The empty branch must be represented by exact existing state or pointwise identity, without functional extensionality, and a future source rule must still consume NotifyOne.',
    },
    'provider_review': {
        'scheduler_release_notify_one_line': 515,
        'scheduler_defer_notify_one_line': 655,
        'scheduler_stop_notify_all_line': 695,
        'separate_commit_notify_one_line': 644,
        'all_upstream_notify_sites_enumerated': True,
        'release_budget': 'Actual zero decCount replies form newly; retain first, notify only each rest member after insertion/count/unlock. Empty/singleton newly has no notification.',
        'defer_entry': 'Actual self-install Some result follows installTimed and selfStats.set before deferRecord; source entry is not inferred from a queue endpoint.',
        'stop_entry': 'Normal call follows commit/report registration; catch invokes stopWorkers true. Actual Swap true precedes lock/unlock/notifyAll and optional promise cleanup. Neither caller constitutes a worker join.',
        'resource_identity': 'Sched.cv/lock and Shared.commitCv/commitLock are distinct source fields and distinct Body scheduler/mutex projections. SignalInstruction.scheduler frames the scheduler during every commit signal instruction. This establishes no native address correspondence.',
    },
    'main_extension_review': [
        'Actual initialized W histories make actor0 absent from the worker task table; current G fit then forces Returned+Free, excluding actual main Acquiring/Held. A separate MainQueueFit is required.',
        'Absent actor0 currently requires stop Available. Actual H.Swap true installs WaitingSwap true, outside Available and AW.Get Fits. New MainSwapFit must be phase-specific and use the real swapped event; Get-fit cannot substitute.',
        'After successful swap, Good true may be derived; physical cell Some true holds at exchange only. Subsequent Get can hold the cell, and retained old false replies remain historical replies.',
        'Conditional old-fit projection is valid only with compatible worker tasks, actor0 Returned+Free, and main Available for stop fit, together with the extended shared invariant. It is not old R.Step/Runs or a source-entry proof.',
        'Frozen R has no release/defer/install-running/notify provider or main commit/catch/report-to-stop transition. Future source entry and exact residual provenance remain required; CP.Valid at old PopRunning alone does not supply them.',
    ],
    'old_entry_gap_explicitly_preserved': {
        'historical_scope_audit_sha256': 'b8176052d1a3850e5f1a11df3a35ef5c5e07e6942d34a651522b884fb6e86ced',
        'reason': 'E.branch false installs IdleRead.enter and changes the actual queue local. HE.Step is separately extended; it is not an old C.Step or stutter. Notification transport neither changes this fact nor supplies whole Entry/Runs-to-C.Step composition or old W recurrence.',
    },
    'implementation_notes_not_new_endpoint_assumptions': [
        'Use SourceSchedulerMutexFinite.notify; M.Finite.notify in the prose denotes that existing standalone module, not an actual nested module.',
        'Prove notification rebasing directly for all Acquiring phases; do not force IdleMutex.preserved selected-Returned actor premise onto pure notify_all transport.',
        'State all-actor task identities pointwise, and keep common runtime/setter equalities concrete; do not add functional extensionality.',
    ],
    'blocking_findings': [],
    'changes_requested_before_transport_implementation': [],
    'source_anchor_files_checked': 50,
    'upstream_ranges_checked': 13,
    'preserved_inventory_entries_checked': 2348,
    'preserved_source_maps': map_counts,
    'input_files_rehashed_before_and_after': len(checked),
    'input_sha256': checked,
    'resolved_input_paths': resolved,
    'scope': 'Source design feasibility and precise exclusions only; no implementation, ordinary elaboration, kernel acceptance, enclosing source provider reachability, native execution, fairness, wait completion or full worker correspondence.',
    'compiler_executed': False, 'coqdep_executed': False, 'kernel_executed': False,
    'native_or_audit_job_executed': False, 'proof_lock_acquired': False,
    'actual_prefix_or_active_Main_accessed': False,
    'source_or_prior_evidence_modified': False,
    'implementation_authorized_by_this_review': False,
    'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
}
out = CLOUD / 'worker-refined-notification-independent-source-design-review-v1.json'
with out.open('x') as stream:
    json.dump(receipt, stream, indent=2, sort_keys=True)
    stream.write('\n')
out.chmod(0o444)
Path(__file__).chmod(0o444)
print(json.dumps({'receipt': str(out), 'sha256': sha(out), 'input_count': len(checked)}, indent=2))
