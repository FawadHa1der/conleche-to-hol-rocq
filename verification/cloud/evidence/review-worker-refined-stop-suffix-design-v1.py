#!/usr/bin/env python3
"""Independent stop-suffix source-design audit; no execution or proof jobs."""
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
C = ROOT / 'verification/cloud'
E = C / 'evidence/worker-refined-stop-suffix-design-v1'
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
    target = path.resolve(strict=True)
    allowed = (ROOT, Path('/workspace/.proof-native/linux-generated'), Path('/workspace/upstream-con-leche'))
    need(any(path.is_relative_to(base) for base in allowed) and
         any(target.is_relative_to(base) for base in allowed), 'outside source-only roots')
    got = sha(path)
    need(expected is None or got == expected, 'hash mismatch: '+str(path))
    need(str(path) not in checked or checked[str(path)] == got, 'input changed during review')
    checked[str(path)] = got
    resolved[str(path)] = str(target)
    return path


def unique(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, 'duplicate JSON key')
        out[key] = value
    return out


def read_json(path, expected=None):
    return json.loads(pin(path,expected).read_bytes(),object_pairs_hook=unique)


design_sha = '29ac1c3bc3daff93141ea8581a2d691949b64ad343513021b91d650110bfe844'
metadata_sha = '61b94a1a20151bc1230bf7bd45cf4444c2723c143aa3f64d33d5810745989d57'
manifest_sha = 'da78eff4636c03b7c91189a1cc5a1f2e2def0c2b112c5b3f9171010c3073282b'
pin(C/'WORKER_REFINED_STOP_SUFFIX_DESIGN_V1.md',design_sha)
meta = read_json(C/'worker-refined-stop-suffix-design-v1.json',metadata_sha)
manifest = read_json(E/'manifest.json',manifest_sha)
need(meta['design_sha256'] == design_sha, 'design linkage mismatch')
for path,digest in manifest['files_sha256'].items():
    pin(path,digest)
preserved = read_json(E/'preserved-inputs-sha256.json')
identity = read_json(E/'before-after-identity.json')
need(len(preserved) == meta['preserved_input_count'] == 2398, 'preservation count mismatch')
need(identity['all_equal'] is True and identity['paths_rehashed'] == 2398 and
     set(identity['realpaths']) == set(preserved), 'identity inventory mismatch')
for path,digest in preserved.items():
    selected = pin(path,digest)
    need(str(selected.resolve()) == identity['realpaths'][path], 'frozen alias mismatch')
anchors = read_json(E/'source-anchors.json',meta['source_anchors_sha256'])
need(len(anchors) == 21, 'anchor source count mismatch')
for item in anchors:
    lines = pin(item['path'],item['sha256']).read_text().splitlines()
    actual = [{'line':i,'text':line.strip()} for i,line in enumerate(lines,1)
              if re.match(r'^(?:Local )?(?:Definition|Inductive|Record|Theorem|Lemma)\s',line)]
    need(actual == item['declaration_anchors'], 'source anchor mismatch')
for plan_name,plan_sha,pin_name,pins_sha,count in (
    ('worker-refined-notification-transport-linux-dependencies-v1.json',
     'c90ab5f8b15a91347602c8377cf6a733a49dc86d4d3ae52a382524ffd0f00199',
     'worker-refined-notification-transport-linux-source-pins-v1.json',
     '5d55e5e95e13c6692ccf1532a442a11a3ef83c80bb5915979257172e0bcc6cec',1732),
    ('name-physical-reflag-linux-dependencies-v1.json',
     '5478c9e4ee053625b71e2ca53aaf8c35e3abe597cc05b07625f671c9a485ce78',
     'name-physical-reflag-linux-source-pins-v1.json',
     '33f4cd56ae3b5cccc179ef02eb81475cff35b022c729ec593716c8e669d35668',628)):
    plan = read_json(C/plan_name,plan_sha)
    pins = read_json(C/pin_name,pins_sha)
    need(len(plan['modules']) == count and set(plan['modules']) == set(pins), 'source map membership mismatch')
    for name,row in plan['modules'].items():
        need(row['sha256'] == pins[name], 'source map pin mismatch')
        pin(row['path'],row['sha256'])
pin('/workspace/upstream-con-leche/ConLeche/Driver/ParInstall.lean',
    '81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787')
for name in ('SourceSchedulerIdleMutexFacts','SourceDeferredRawFrames','SourceDeferredMutexProjection',
             'SourceParallelHeldEntryRuntime','SourceSchedulerQueueActorState',
             'SourceTypedRefGetCall','SourceSchedulerMutex','SourceSchedulerMutexCallerFrames'):
    pin(ROOT/'rocq'/(name+'.v'))
transport_review = read_json(C/'worker-refined-notification-transport-independent-source-review-v1.json',
    '44fd4f9d2d6b38b785d3f1b083506bd720d64d0e837411b200c7424fdf62a3a7')
need(transport_review['source_scope_review_pass'] is True and transport_review['proof_acceptance'] is False,
     'transport status linkage differs')
for key in ('active_Main_or_native_artifacts_read','arbitrary_foreign_or_completed_call_rule',
            'compiler_or_kernel_or_coqdep_executed','execution_authorized','fake_worker_zero',
            'full_port_complete','implementation_authorized','new_Step_implemented',
            'new_initialized_endpoint_premise','old_all_actor_invariant_assumed_through_main_pending_or_held',
            'proof_acceptance','proof_lock_acquired','ready'):
    need(meta[key] is False, 'unsupported design status')
need(meta['new_rocq_sources'] == [], 'implementation already present in frozen design')
need(meta['proposed_main_pcs'] == ['SetBegin','SetPending','LockBegin','LockPending','Unlock','NotifyAll','Next'],
     'proposed control differs')
pin(Path(__file__))
for path,digest in checked.items():
    need(sha(path) == digest and str(Path(path).resolve(strict=True)) == resolved[path], 'input changed/alias retargeted')

receipt = {
    'schema':'worker_refined_stop_suffix_independent_source_design_review_v1',
    'reviewer':'/root/obligation_audit/queue_count_peer',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'design_review_pass':True,
    'design_sha256':design_sha,'metadata_sha256':metadata_sha,'manifest_sha256':manifest_sha,
    'blocking_findings':[],
    'changes_required_before_bounded_implementation':[],
    'state_and_fit_review':[
        'Single common runtime and authoritative table, immutable prefixMain and separate StopPC avoid divergent saved states. Main0 remains absent; call-site descriptor/resolveAll are preserved data only.',
        'WorkersQueue/WorkersStop quantify nonzero actors, including unused actors. MainReturned is available during every main phase. MainQueue correctly distinguishes Free, Acquiring and Held+inactive/noTxn.',
        'MainStop distinguishes exact WaitingSwap true from GetCall.Available. AW.Get cannot be used for Swap. SetBegin invocation is enabled by the available main thread; SetPending tick cases match actual protocol constructors.',
        'StopValue allows any initial logical value and requires Good true only after successful exchange. This does not equate retained old false replies with current true or insist on a permanently occupied cell.',
    ],
    'generalized_worker_case_review':{
        'wait_entry':'Task-only branch; worker remains Returned+Free; main resources unchanged.',
        'request':'Actual nonzero begin changes only selected thread; main queue local, mutex phase, active/txn and reference fields frame.',
        'acquire':'Actual acquire derives worker inactive/noTxn; other threads and main fields frame. A held main owner blocks incompatible acquisition by physical validity/primitive owner guard.',
        'locked_invoke':'Actual worker Get invocation frames main0 including WaitingSwap; shared logical value preserved by H.invoke_valid.',
        'stop_tick':'Actual worker pending PC plus Get fit excludes Modify/Swap observations. ThreadFrames.tick_other preserves main0; P.refinement then preserves logical value.',
        'locked_true':'Task-only branch; returned protected fields retained; no current-value inference from an old reply.',
        'held_entry':'Actual HE.Ready and exact selected IdleRead.enter update the nonzero local only. Main remains Returned; entry uses HE.Step, not old C.Step/stutter.',
        'read_local':'Actual L.Step with non-Pending phase excludes the arbitrary-caller tick constructor. Generalized selected L.Invariant uses MainReturned for observer0 and physical ownership for other held readers.',
        'read_resume':'Exact actual count reply drives resume; caller setter leaves main0 unchanged. Coherence/retention use generalized selected L.Invariant, not invented G.Invariant.',
        'count_tick':'G.count_basic_frame and raw count_observed frames preserve every selected mutex phase and active/transaction independently of reader phase. Nonzero held-reader value/reply preservation separately requires generalized L.Invariant and I.held_refresh.',
        'zero_wait':'Actual selected wait and inactivity guard frame main0 and other actors; no hidden assumption that main or another worker eventually releases.',
        'nonzero_unlock':'Task-only decision retains actual old false and count replies; main resources unchanged.',
        'unlock':'Actual selected unlock frames main thread and count/outer reference fields; active/transaction remain unchanged under literal mutex sync.',
        'reacquire':'Actual enabled acquisition derives inactivity/noTxn and frames main0; physical mutex validity rules out two held actors.',
        'recurrent_invoke':'Actual fresh worker Get frames main0; reference history records a real invoke, not a completed Get premise.',
        'recurrent_reply':'Task-only retained reply branch; it does not rewrite historical false to current true.',
    },
    'critical_derivations':[
        'Core alone derives mutex validity. Generalized held ownership/uniqueness therefore needs no old all-actor G.Invariant.',
        'For selected nonzero held-read OtherProtocol, observer0 is excluded from Active by MainReturned regardless of main mutex phase. Other nonzero actors use G.local_cases and unique Held ownership; no global AM.Valid during exceptional reads.',
        'Preservation of the generalized invariant must reprove the16 cases. G.preserved_step/selected_read/count_preserved cannot simply be applied when main is Acquiring/Held.',
        'Main request/acquire/unlock use actual IM primitives with its genuine Returned local. I.acquired_resources and IdleMutexFacts.before_acquire derive inactivity/noTxn from Q.Valid plus successful acquire; merely Free/Acquiring main does not imply global inactivity.',
        'Actual WaitingSwap true tick is either Silent with missing cell and identical state, or Swapped0 old true with immediate Some true cell and Returned(inl old). P.refinement derives Good true. Future permitted Get invocations/ticks preserve logical true while allowing transient empty cell.',
        'Every main stop operation frames nonzero Get fits and retained false replies by exact invoke_other/tick_other. Worker reference ticks must keep the real pending-PC/Get-fit guard; no generic foreign tick or SourceSchedulerStopControl.foreign callback is imported.',
    ],
    'projection_and_notification_review':[
        'Old G projection is derivable at main Free phases only: SetBegin, SetPending, LockBegin, NotifyAll, Next. Old S projection additionally excludes SetPending because main must be Available.',
        'Both projections hold at NotifyAll. Frozen transport then updates every Sleeping task with physical notify_all, frames the entire outer reference/commit resources and preserves main Free via nonsleeping phase.',
        'Conditional projection proves fit predicates, never old R/W execution histories. Main source selection is local StopPC only until actual call-site entry is proved.',
    ],
    'open_boundaries':[
        'Actual initialized source entry from commit outcome/report registration or catch, including main readiness and original Future/origin/spawn obligations.',
        'Next is before optional promise cleanup/return. Existing StopControlCleanup/CommitCatch/PostCommit whole-call relations do not become primitive constructors or prove the new combined path.',
        'Exact old PopRunning residual provenance, general enlarged-machine preservation proof, holder scheduling, eventual acquisition, no-lost-wake, wait completion, full recurrence, native identity and final whole-port correspondence.',
        'Old E.branch/IdleRead.enter physical-entry versus C.Step gap remains explicit; extended HE projection cannot be relabeled old caller execution.',
    ],
    'preserved_1732_and628_maps_sources_pins':True,
    'source_anchor_files_checked':21,'preserved_inventory_entries_checked':2398,
    'input_files_rehashed_before_and_after':len(checked),'input_sha256':checked,'resolved_input_paths':resolved,
    'status':'source_design_feasible_obligations_unproved',
    'implementation_performed':False,'proof_tools_executed':False,'coqdep_executed':False,
    'proof_lock_acquired':False,'active_Main_or_actual_prefix_accessed':False,
    'prior_source_or_evidence_modified':False,'implementation_authorized_by_this_review':False,
    'ready':False,'proof_acceptance':False,'full_port_complete':False,
}
out = C/'worker-refined-stop-suffix-independent-source-design-review-v1.json'
with out.open('x') as stream:
    json.dump(receipt,stream,indent=2,sort_keys=True)
    stream.write('\n')
out.chmod(0o444)
Path(__file__).chmod(0o444)
print(json.dumps({'receipt':str(out),'sha256':sha(out),'inputs':len(checked)},indent=2))
