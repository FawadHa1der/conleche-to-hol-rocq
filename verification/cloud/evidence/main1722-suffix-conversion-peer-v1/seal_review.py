"""Finite source hash/index bookkeeping only; no proof tool or process scan."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib
import json

HERE=Path(__file__).resolve().parent
C=HERE.parents[1]
ROOT=C.parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def ref(p):return {'path':str(p),'sha256':sha(p)}
def write(p,v):
    with p.open('x')as stream:json.dump(v,stream,sort_keys=True,indent=2);stream.write('\n')
names=['SourceSchedulerQueueActorHeldReadPhases','SourceParallelWorkerWaitEntryPhases','SourceParallelWorkerHeldCountContinuation','SourceSchedulerQueueActorHeldReadValue']
pin_path=C/'worker-count-decision-linux-source-pins-v2.json'
dep_path=C/'worker-count-decision-linux-dependencies-v2.json'
pins=json.loads(pin_path.read_text());deps=json.loads(dep_path.read_text())
assert deps['module_count']==len(deps['order'])==1722
rows=[]
for name in names:
    p=ROOT/'rocq'/(name+'.v');current=sha(p);frozen=pins[name]
    assert current==frozen==deps['modules'][name]['sha256']
    rows.append({'module':name,'path':str(p),'ordinal':deps['order'].index(name)+1,'current_sha256':current,
     'frozen_source_sha256':frozen,'frozen_dependency_sha256':deps['modules'][name]['sha256'],'hash_drift':False})
exception='SourceParallelWorkerQueueMutexAvailability';ep=ROOT/'rocq'/(exception+'.v')
assert sha(ep)=='a0cd01bf4a4a17b8cb6295ea0b54e0ad6cb5cf764c511c9fc7e44f239466f4da'
assert pins[exception]=='fb07e024922de49bbb5a14d7a76cb87bb44902ebb277e2e37d4b7b05915a53e4'
support=['SourceSchedulerQueueActorState','SourceSchedulerQueueActorIdleMutex','SourceSchedulerIdleMutexActions',
 'SourceSchedulerActorQuiet','SourceSchedulerReadFramedProgress','SourceSchedulerQueueActorCountTicks',
 'SourceTypedRefReadOnlyValue','SourceTypedRefReplyEvent','SourceTypedRefGetProgress','SourceParallelWorkerClaimMachine',
 'SourceParallelCallerMachine','SourcePromiseCallerAmbient','SourceSchedulerQueueActorAmbientExecution','SourceSchedulerRawDeferredState',
 'SourceDeferredConcurrentRefs','SourceDeferredStageCallbacks','SourceSchedulerIdleMutexFacts','SourceSchedulerDeferredActions',
 'SourceSchedulerCountReadCaller','SourceSchedulerDeferredCallerSteps','SourceSchedulerDeferredCallerState','SourceSchedulerQueueActorPacketOrigin',
 'SourceSchedulerQueueActorCounterTicks','SourceSchedulerQueueActorIdleRead','SourceSchedulerQueueActorCallerProtocol',
 'SourceSchedulerMutex','SourceTypedRefProtocol','SourceTypedRefHistory','SourceSchedulerQueueActorPaths',exception]
paths=[ROOT/'rocq'/(n+'.v')for n in names+support]+[pin_path,dep_path,HERE/'REVIEW.md',Path(__file__).resolve()]
checked={str(p):sha(p)for p in sorted(set(paths))}
report={'schema':'main1722_suffix_conversion_independent_source_review_v1','recorded_utc':datetime.now(timezone.utc).isoformat(),
 'scope':'four frozen suffix proof sources and necessary source-definition interfaces only',
 'reviewed_modules':rows,'known_separate_exception':{'module':exception,'ordinal':deps['order'].index(exception)+1,
  'current_sha256':sha(ep),'frozen_sha256':pins[exception],'hash_drift':True,'repair_cleared_by_this_review':False},
 'disposition':'no_concrete_new_source_defect_identified_elaboration_untested','concrete_findings':[],
 'patch_proposed':False,'canonical_proof_sources_edited':False,'checked_files':checked,'narrative':ref(HERE/'REVIEW.md'),
 'proof_tool_invoked':False,'coqdep_or_compiler_invoked':False,'runtime_or_proc_scan_invoked':False,'archive_or_git_invoked':False,
 'elaboration_tested':False,'kernel_checked':False,'assumption_audit_run':False,'source_execution_authorized':False,
 'proof_acceptance':False,'full_port_complete':False}
write(HERE/'review.json',report)
manifest={'schema':'main1722_suffix_conversion_source_manifest_v1','checked_files':{**checked,str(HERE/'review.json'):sha(HERE/'review.json')},
 'proof_acceptance':False,'full_port_complete':False}
manifest['file_count']=len(manifest['checked_files']);manifest['total_bytes']=sum(Path(p).stat().st_size for p in manifest['checked_files'])
write(HERE/'manifest.json',manifest)
write(HERE/'freeze.json',{'schema':'main1722_suffix_conversion_source_freeze_v1','manifest':ref(HERE/'manifest.json'),'review':ref(HERE/'review.json'),
 'recorded_utc':datetime.now(timezone.utc).isoformat(),'elaboration_tested':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'review':sha(HERE/'review.json'),'manifest':sha(HERE/'manifest.json'),'freeze':sha(HERE/'freeze.json'),
 'reviewed_modules':len(rows),'current_target_hash_drifts':0,'known_separate_queue_mutex_hash_drift':True,
 'manifest_files':manifest['file_count'],'total_bytes':manifest['total_bytes'],'elaboration_tested':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
