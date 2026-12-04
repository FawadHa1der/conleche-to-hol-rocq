#!/usr/bin/env python3
"""Read-only actual partial269 audit; no compiler/kernel/runner/lock calls."""
from pathlib import Path
import datetime
import fcntl
import hashlib
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
C = ROOT/'verification/cloud'
OUT = Path(__file__).resolve().parent
B = Path('/workspace/.proof-native/worker-held-count-partial269-v1')
PREFIX = Path('/workspace/.proof-native/opam/conleche-linux')
sys.path.insert(0, str(C))
sys.dont_write_bytecode = True
def blocked(*args, **kwargs):
    raise RuntimeError('Proof processes, runner, copy/prepare/execute and lock forbidden in review')
subprocess.Popen = blocked
fcntl.flock = blocked
def need(x, why):
    if not x:
        raise RuntimeError(why)
def sha(p):
    with Path(p).open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
fixed = {
    'rocq_partial.py':'5172bd4bfc24d8d70fcff0f4a0382ac4424b2a06a602edb71ac5de16b36ab271',
    'rocq_extend.py':'d68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa',
    'rocq_fresh.py':'b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f',
    'rocq_dependencies.py':'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
    'linux_job.py':'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
    'review_rocq_extension_v3.py':'35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281',
}
for name,value in fixed.items():need(sha(C/name)==value,'frozen helper changed: '+name)
import rocq_partial as p
import review_rocq_extension_v3 as verifier
p.linux_job.run = blocked
p.prepare = p.execute = p.main = p.ext.main = p.ext.copy_checked = blocked
verifier.verify_completed_extension = blocked
audit = verifier.Audit()
for name,value in fixed.items():audit.remember(C/name,value)
result_sha = '6f76e7cf89c9b267157ff9d9119d181968ef3a2856c1e745004a4fae4ab676a2'
preflight_sha = '7ccfeb7b7416011a8ffae1e222f22d10fe4448f3661e8f9c397fdf41fef46522'
kernel_sha = '2b2f131eb7c049e7d9a35ff696152a67938528e98102a03381332b1dd3f33c7a'
audit.remember(B/'partial-result.json',result_sha,True)
audit.remember(B/'preflight.json',preflight_sha,True)
for path in PREFIX.rglob('*'):
    if path.is_file():audit.bind(path)
result,preflight,info = p.verify_certificate(B/'partial-result.json',result_sha,PREFIX)
need(result['preflight_sha256']==preflight_sha and result['kernel_receipt']['receipt_sha256']==kernel_sha,'explicit actual anchors')
audit.absorb(info)
for relative,value in info['identity']['library_sha256'].items():audit.remember(PREFIX/relative,value)
origin=Path(info['build']);plan=info['subset_plan'];names=set(plan['modules'])
frontier=['SourceSchedulerIdleMutexFacts','SourceSchedulerQueueActorIdleRead']
need(len(names)==len(info['modules'])==269 and len(info['original_plan']['modules'])==1715,'exact subset count')
need(result['targets']==preflight['targets']==plan['targets']==frontier,'exact frontier')
need(names=={x.stem for x in (origin/'compiled').glob('*.json')},'successful markers differ')
need('SourceSchedulerQueueActorHeldReadPhases' not in names,'failed target cannot be certified')
need(not names.intersection(info['original_plan']['targets']),'original requested target improperly included')
seen=set();used=set()
for name in plan['order']:
    deps=set(plan['modules'][name]['imports']);need(deps<=seen,'subset not closed/topological');seen.add(name);used.update(deps)
need([n for n in plan['order'] if n not in used]==frontier,'frontier recomputation')
todo=list(frontier);reachable=set()
while todo:
    n=todo.pop()
    if n not in reachable:reachable.add(n);todo.extend(plan['modules'][n]['imports'])
need(reachable==names,'target reachability')
copies=audit.json(B/'copy-manifest.json',preflight['copy_manifest_sha256'])
snapshots=audit.json(B/'origin-index.json',preflight['origin_index_sha256'])
for path,row in snapshots.items():audit.remember(path,row['sha256'],True);audit.remember(row['snapshot'],row['sha256'],True)
objects={}
for name in plan['order']:
    row=info['modules'][name]
    copy_path=B/'copies'/(name+'.json');copy=audit.json(copy_path,copies[name])
    need(copy==p.copy_record(name,info,B),'copy/ultimate receipt/dependency lineage differs')
    for suffix,key in (('.v','source_sha256'),('.vo','object_sha256')):
        audit.remember(B/(name+suffix),row[key]);audit.remember(origin/(name+suffix),row[key])
    audit.remember(ROOT/plan['modules'][name]['path'],row['source_sha256'])
    objects[name]={k:row[k] for k in ('source_sha256','object_sha256','marker_sha256','compile_receipt')}
    objects[name]['partial_copy_record_sha256']=copies[name]
need(not list(origin.glob('kernel-result-*.json')) and not list(B.glob('kernel-result-*.json')),'no full-origin relabeling')
print('Frozen5172 certificate, complete original provenance, closed269 copies and toolchain verified.',flush=True)

GIB=1024**3
def policy(seconds,rss):
    return {'timeout_seconds':seconds,'rss_cap_bytes':rss,'reserve_bytes':7*GIB,'sampling_seconds':0.1,
            'admission':'headroom >= RSS cap + reserve','live':'headroom >= reserve; summed process-group RSS <= cap',
            'warning':'sampling is not an allocation reservation or hard cgroup limit'}
def resource_review(path,expected):
    row=audit.json(path)
    need(type(row['exit_code']) is int and row['exit_code']==0 and row['failure'] is None and row['status']=='command_passed_not_proof_accepted','terminal successful child')
    need(row['policy']==expected,'exact expected resource policy')
    for name,value in row['evidence_files'].items():audit.remember(path.parent/name,value,True)
    request=audit.json(path.with_name('request.json'))
    for key in ('command','cwd','executable','inputs','expected_outputs','runner_sha256','policy'):need(row[key]==request[key],'request linkage '+key)
    admission=audit.json(path.with_name('admission.json'));final=audit.json(path.with_name('final-memory.json'))
    need(admission['effective_headroom_bytes']>=expected['rss_cap_bytes']+7*GIB,'actual admission')
    samples=[verifier.strict_json(line) for line in path.with_name('samples.jsonl').read_text().splitlines()]
    need(samples,'missing resource samples')
    peak=0;head=admission['effective_headroom_bytes'];last=-1;identities={}
    for sample in samples:
        elapsed=sample['elapsed_seconds'];need(last<=elapsed<=row['elapsed_seconds'] and elapsed<=expected['timeout_seconds'],'sample duration');last=elapsed
        rss=sum(x['rss_bytes'] for x in sample['members']);peak=max(peak,rss);head=min(head,sample['memory']['effective_headroom_bytes'])
        need(rss<=expected['rss_cap_bytes'] and sample['memory']['effective_headroom_bytes']>=7*GIB,'live resource sample')
        for member in sample['members']:
            need(member['pgrp']==row['leader']['pgrp'],'observed escaped member');identities[member['pid']]=member['start_ticks']
    need(peak==row['sampled_peak_group_rss_bytes'] and head==row['minimum_headroom_bytes'],'sample aggregates')
    need(row['elapsed_seconds']<=expected['timeout_seconds'],'terminal elapsed cap')
    need(len(admission['cgroups'])==len(final['cgroups']),'cgroup lineage')
    for first,last_group in zip(admission['cgroups'],final['cgroups']):
        need(first['path']==last_group['path'],'cgroup path')
        for counter in ('oom','oom_kill'):need(last_group['events'].get(counter,0)<=first['events'].get(counter,0),'OOM counter increased')
    for pid,start in identities.items():
        current=p.linux_job.process_info(pid)
        need(current is None or current['start_ticks']!=start or current['state']=='Z','recorded proof worker remains live')
    need('stop_action' not in row and 'emergency_stop' not in row,'unexpected stop in passed run')
    return row,{'receipt_sha256':sha(path),'sample_count':len(samples),'policy':expected,'elapsed_seconds':row['elapsed_seconds'],'sampled_peak_group_rss_bytes':peak,'minimum_headroom_bytes':head,'oom_counters_unchanged':True,'no_recorded_worker_identity_live':True}

audit.remember(C/'worker-held-count-phases-root-launch-plan-v1.json','2ae62f7823af7bdc276bd5861fd5b416cedc31d701f0f42c47ffba8d7a6316bd',True)
audit.remember(C/'worker-held-count-partial269-root-launch-plan-v1.json','3769742fbee6b8ce51a597633404b7df76924a560d60242d1af759d1365d6941',True)
launch=audit.json(C/'worker-held-count-partial269-root-launch-plan-v1.json')
need((launch['audit_seconds'],launch['audit_rss_gib'],launch['reserve_gib'])==(3600,16,7),'launch budget')
need(launch['preflight_sha256']==preflight_sha and launch['original_identity_sha256']==info['identity_sha256'],'launch origin linkage')
resource_rows={}
for path in sorted(info['metadata']):
    path=Path(path)
    if path.name!='receipt.json':continue
    old=verifier.strict_json(path.read_text());command=old['command'];tool=Path(command[0]).name
    expected=policy(300,12*GIB) if tool=='coqc' and command[-1].endswith('.v') else policy(120,GIB) if tool=='coqdep' else policy(30,GIB)
    _,resource_rows[str(path)]=resource_review(path,expected)
kernel_path=Path(result['kernel_receipt']['receipt']);audit.remember(kernel_path,kernel_sha,True)
kernel,kernel_resources=resource_review(kernel_path,policy(3600,16*GIB))
need(kernel['command']==p.kernel_command(PREFIX,plan) and kernel['cwd']==str(B),'whole subset kernel command')
need(kernel['inputs']=={str(x.resolve(strict=True)):sha(x) for x in p.kernel_inputs(B,info)},'exact kernel source/object/control inputs')
need(len(kernel['inputs'])==819 and kernel['outputs']=={} and kernel['expected_outputs']==[],'kernel input/output set')
raw=kernel_path.with_name('command.log').read_text();need(raw.count('CONTEXT SUMMARY')==1,'raw summary count')
summary=raw.split('CONTEXT SUMMARY')[1]
for category in p.ext.fresh.CATEGORIES:
    need(summary.count(category)==1 and re.search(r'^\*\s*'+re.escape(category)+r'\s*<none>[ \t]*$',summary,re.M),'raw forbidden assumption category')
need(result['assumption_categories']=={c:'empty' for c in p.ext.fresh.CATEGORIES},'stored assumptions')
archive=ROOT/'verification/cloud/evidence/worker-held-count-phases-failure-v1/actual-failed-build.tar.gz'
audit.remember(archive,'4c1d9c39f2dfac7372e9bdcb9c640e0308ff4107a2270ee20ddb8340f4b7ee38')
audit.remember(archive.with_name('archive-review.json'),'7a625463bd785b44306a532cf572844afd52be7e9f6a84d5276a765003ab199b',True)
manifest=audit.json(archive.with_name('archive-manifest.json'),'2b797f454f14ef8affa73119514168030e72af22944068ab76938963b3f31d34')
for relative,row in manifest['files'].items():audit.remember(origin/relative,row['sha256'])
need({str(x.relative_to(origin)) for x in origin.rglob('*') if x.is_file()}==set(manifest['files']),'frozen original failed build membership changed')
audit.remember(C/'evidence/worker-held-count-partial269-preflight-review-v1/review.json','a8dc1a922a871cd893676806776f878eaa5f743b454adbcae7ce10fc14599e60',True)
need(p.ext.fresh.libraries(PREFIX)==info['identity']['library_sha256'],'complete runtime inventory final check')
audit.recheck();p.code_guard()
print('All274 original successful commands and new269 kernel raw resources/receipts/assumptions checked.',flush=True)

report={
    'schema':1,'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'/root/obligation_audit',
    'status':'actual_closed269_certificate_source_object_provenance_resources_and_empty_assumptions_independently_verified',
    'review_script_sha256':sha(__file__),'pinned_verifiers_sha256':fixed,
    'certificate':str(B/'partial-result.json'),'certificate_sha256':result_sha,'preflight_sha256':preflight_sha,
    'original_identity_sha256':info['identity_sha256'],'source_plan_sha256':result['source_plan_sha256'],'copy_manifest_sha256':result['copy_manifest_sha256'],
    'source_modules':269,'original_plan_modules':1715,'frontier_targets':frontier,'failed_target_excluded':'SourceSchedulerQueueActorHeldReadPhases',
    'original_requested_targets_certified':[],'closed_subset_and_exact_frontier_independently_recomputed':True,
    'all_source_object_copy_compile_chains':objects,'origin_metadata_snapshots_verified':len(info['metadata']),
    'origin_artifacts_verified':len(info['artifacts']),'complete_toolchain_inventory_entries':len(info['identity']['library_sha256']),
    'all_original_failed_build_files_unchanged':len(manifest['files']),'original_failure_archive_sha256':sha(archive),
    'original_successful_command_resource_reviews':resource_rows,'kernel':kernel_resources,'kernel_input_count':819,
    'kernel_command':kernel['command'],'kernel_log_sha256':sha(kernel_path.with_name('command.log')),
    'assumption_categories':result['assumption_categories'],'aliases_and_parent_bindings_checked':len(audit.bindings),
    'all_inputs_and_toolchain_unchanged_at_finish':True,
    'certified_reuse_evidence_review_passed':True,
    'scope':'Exactly269 preserved successful dependency-closed modules are now recursively kernel-certified and may be considered by strict source/object/receipt-checked reuse. This does not certify the failed held-read target, original1715 closure or any new outer-worker correspondence.',
    'limits':['No proof tool, runtime runner or proof lock was invoked by this audit.','Resource samples and no-OOM evidence are supervised measurements, not hard allocation limits or hardware guarantees.','Future extension must revalidate this exact certificate, its original lineage and complete selected toolchain; allchanged/new modules and the full target closure still require fresh compilation/kernel audit.'],
    'proof_tools_launched':False,'proof_lock_acquired':False,'proof_acceptance':False,'full_port_complete':False,
}
out=OUT/'actual-review.json'
with out.open('x') as stream:json.dump(report,stream,indent=2,sort_keys=True);stream.write('\n')
for source in [B/'partial-result.json',B/'preflight.json',kernel_path,*[kernel_path.with_name(n) for n in kernel['evidence_files']]]:
    dest=OUT/('kernel-'+source.name if source.parent==kernel_path.parent else source.name)
    with dest.open('xb') as stream:stream.write(source.read_bytes())
    need(sha(dest)==sha(source),'durable evidence copy differs')
print(json.dumps({'review':str(out),'sha256':sha(out),'certificate_sha256':result_sha,'source_modules':269,'resource_receipts':len(resource_rows)+1,'kernel_peak_rss_bytes':kernel_resources['sampled_peak_group_rss_bytes']}))
