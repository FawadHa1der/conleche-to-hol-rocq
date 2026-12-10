"""Source/metadata check only. No compiler, runtime, archive or Git operations."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib
import json

H=Path(__file__).resolve().parent;C=H.parents[1];ROOT=C.parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_bytes())
def write(p,v):
    with p.open('x')as stream:json.dump(v,stream,sort_keys=True,indent=2);stream.write('\n')
name='SourceParallelWorkerQueueMutexAvailability'
source=ROOT/'rocq'/(name+'.v')
old=C/'evidence/worker-held-count-phases-failure-v1/controls/rocq'/(name+'.v')
assert sha(old)=='fb07e024922de49bbb5a14d7a76cb87bb44902ebb277e2e37d4b7b05915a53e4'
assert sha(source)=='a0cd01bf4a4a17b8cb6295ea0b54e0ad6cb5cf764c511c9fc7e44f239466f4da'
before=old.read_text();after=source.read_text()
failed=' unfold Q.caller in Quiet;rewrite ReturnedControl in Quiet;exact(proj2 Quiet).'
repaired=' change(SourceSchedulerActorQuiet.Valid Packet actor\n  (Q.assemble Packet(Q.shared Packet(W.scheduler s))\n   (Q.actors Packet(W.scheduler s)actor)))in Quiet.\n rewrite ReturnedControl in Quiet;exact(proj2 Quiet).'
assert before.count(failed)==1 and before.replace(failed,repaired,1)==after
statement=after.split('Theorem selected_count_available',1)[1].split('Proof.',1)[0]
assert before.split('Theorem selected_count_available',1)[1].split('Proof.',1)[0]==statement
planpath=C/'worker-count-decision-linux-dependencies-v2.json';pinpath=C/'worker-count-decision-linux-source-pins-v2.json'
originpath=C/'failed-main-prefix1713-origin-spec-v1.json'
plan,pins,origin=read(planpath),read(pinpath),read(originpath)
suffix=plan['order'][1713:]
assert len(plan['order'])==1722 and len(suffix)==9 and suffix[0]==name
assert origin['boundary']['suffix']==suffix and len(origin['boundary']['completed'])==1713
assert origin['usable_as_origin']is False and origin['proof_acceptance']is False
rows=[]
for module in suffix:
    path=ROOT/'rocq'/(module+'.v');pin=sha(path)
    rows.append({'module':module,'path':str(path),'current_sha256':pin,'original1722_sha256':pins[module],
                 'matches_original1722':pin==pins[module],'legacy_failed_tactic_occurrences':path.read_text().count(failed)})
assert [r['module']for r in rows if not r['matches_original1722']]==[name]
assert not any(r['legacy_failed_tactic_occurrences']for r in rows)
laterpath=C/'worker-stop-suffix-linux-source-pins-v1.json'
assert read(laterpath)[name]==sha(source)
failurepath=C/'evidence/worker-count-decision-main-failure-v1/failure-scope.json'
failure=read(failurepath)
assert failure['failed_module']==name and failure['failed_actual_dependency_position_one_based']==1714
assert failure['successful_prefix_modules']==1713 and failure['outer_exit_code']==1
assert failure['raw_failure_log']=='File "./SourceParallelWorkerQueueMutexAvailability.v", line 302, characters 26-58:\nError: Found no subterm matching "Q.actors Packet (W.scheduler s) actor"\nin Quiet.\n\n'
dependencies=['SourceParallelWorkerClaimMachine','SourceSchedulerQueueActorAmbientExecution','SourceSchedulerQueueActorState',
 'SourceSchedulerActorQuiet','SourceSchedulerDeferredCallerState','SourceSchedulerRawDeferredState','SourceDeferredConcurrentRefs',
 'SourceTypedRefQuiet','SourceTypedRefGetCall','SourceTypedRefProtocol','SourceTypedRefHistory','SourceTypedRefSingleWriter',
 'SourceTypedRefHistoryReply','SourceTypedRefSwapCall','SourceTypedRefThreadFrames','SourceTypedRefReplyEvent']
paths=[old,planpath,pinpath,originpath,laterpath,failurepath,
 C/'worker-queue-mutex-availability-repair-root-source-review-v1.json',
 C/'evidence/worker-queue-mutex-availability-repair-proposal-v1/proposed-proof-only.patch',
 C/'evidence/worker-queue-mutex-availability-repair-proposal-v1/review.json',
 C/'rocq_extend_main_partial.py',H/'REVIEW.md',Path(__file__)]
paths += [ROOT/'rocq'/(m+'.v')for m in sorted(set(suffix+dependencies))]
checked={str(p):sha(p)for p in sorted(set(paths))}
record={'schema':'main1722_suffix_conversion_source_review_v1','recorded_utc':datetime.now(timezone.utc).isoformat(),
 'reviewer':'/root/g04_observer_repair','scope':'independent proof-script source reasoning and exact preserved-source/metadata checks only',
 'queue_mutex_repair_source_ready_for_fresh_attempt':True,'current_queue_mutex_sha256':sha(source),
 'single_reviewed_proof_body_replacement_exact':True,'all_other_file_bytes_identical':True,'unchanged_selected_statement':True,
 'suffix':rows,'legacy_failed_tactic_absent_in_exact_suffix':True,'additional_concrete_source_defects_identified':[],
 'canonical_proof_source_modified':False,'proof_tools_executed':False,'archive_payload_read_or_reverified':False,
 'current1722_original_map_runnable':False,'reason_original_map_not_current':'still pins original fb07 QueueMutex; later1736 map has a0cd',
 'prefix_certificate_created':False,'source_map_created':False,'compiler_acceptance':False,'kernel_acceptance':False,
 'execution_authorized':False,'proof_acceptance':False,'full_port_complete':False,'checked_files':checked}
write(H/'review.json',record)
print(json.dumps({'queue_mutex_source':sha(source),'suffix_modules':len(rows),'unmodified_original_suffix_modules':sum(r['matches_original1722']for r in rows),
 'checked_files':len(checked),'review_sha256':sha(H/'review.json'),'proof_tools_executed':False,'full_port_complete':False},sort_keys=True))
