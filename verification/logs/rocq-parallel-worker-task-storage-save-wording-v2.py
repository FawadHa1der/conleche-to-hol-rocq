"""Prepare readable acceptance prose; preserve v1 candidates and all proof evidence unchanged."""
from pathlib import Path
import json,hashlib,copy
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-worker-task-storage';D=N/'main4422-save-candidate-v2'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();load=lambda p:json.loads(Path(p).read_text())
def write(p,t):assert not p.exists(),p;p.write_text(t)
def put(p,v):write(p,json.dumps(v,indent=2)+'\n')
P=L/(S+'-native-save-plan-v1.json');assert sha(P)=='57fc3b8b3814422d4b4984a918db9488a9a320b0c1acc9c9ce7e696cdd94e785';p=load(P)
assert not D.exists();D.mkdir();oldcp=load(p['outputs'][p['checkpoint']]['candidate']);cp=copy.deepcopy(oldcp)
replacements={'Exact4,420':'The exact 4,420','a4,422':'a 4,422','Reuse exact4,420':'Reuse the exact 4,420','and703':'and 703','boundary4,422':'boundary 4,422','took22.63':'took 22.63','at3,738,320KiB':'at 3,738,320 KiB','least81%':'least 81%','is4,422':'is 4,422','remains3,299':'remains 3,299'}
def prose(t):
 for a,b in replacements.items():t=t.replace(a,b)
 return t
paths={**p['immutable_artifact_sha256'],str(P.relative_to(R)):sha(P),str(Path(__file__).relative_to(R)):sha(__file__)}
cp['scope']=prose(cp['scope']);cp['transcription_files'].update({k:v for k,v in paths.items()if k.startswith('verification/')});put(D/'closure-checkpoint.json',cp)
for path in ['rocq/verify.sh','rocq/_CoqProject']:write(D/Path(path).name,Path(p['outputs'][path]['candidate']).read_text())
results=load(p['outputs']['verification/RESULTS.json']['candidate']);entry=results['latest_checks']['rocq_parallel_worker_task_storage'];entry['scope']=cp['scope'];entry['command']=prose(entry['command']);results['latest_source_sha256'].update(paths);results['latest_source_sha256'][p['checkpoint']]=sha(D/'closure-checkpoint.json');put(D/'RESULTS.json',results)
change=p['status_replacement'];newparagraph=prose(change['new_computed_paragraph']);append=prose(change['appended_paragraph']);oldstatus=(R/'verification/STATUS.md').read_text();assert oldstatus.count(change['old_computed_paragraph'])==1;write(D/'STATUS.md',oldstatus.replace(change['old_computed_paragraph'],newparagraph,1)+append)
q=copy.deepcopy(p);q['status']='frozen_host_only_main4422_additive_recording_proposal_v2_unexecuted';q['scope']=cp['scope'];q['immutable_artifact_sha256']=paths;q['checkpoint_candidate_sha256']=sha(D/'closure-checkpoint.json');q['status_replacement']={'old_computed_paragraph':change['old_computed_paragraph'],'new_computed_paragraph':newparagraph,'appended_paragraph':append}
for path,row in q['outputs'].items():
 leaf='closure-checkpoint.json'if path==q['checkpoint']else Path(path).name;row['candidate']=str(D/leaf);row['sha256']=sha(D/leaf)
for k in ['proposal','recorder','reviewer','review_report']:q[k]=q[k].replace('-v1.','-v2.')
newplan=L/(S+'-native-save-plan-v2.json');extras=[str(newplan.relative_to(R))]+[str(Path(q[k]).relative_to(R))for k in ['proposal','recorder','reviewer','review_report']]
q['exact_stage_paths']=sorted(set(paths)|set(q['outputs'])|set(extras)|{q['post_prepare_receipt']});q['stage_path_count']=len(q['exact_stage_paths']);q['wording_only_predecessor']={'path':str(P.relative_to(R)),'sha256':sha(P),'change':'Readable spacing in newly proposed status/scope prose; actual audit evidence, objects, failure history, guards and shared baselines unchanged. V1 candidates retained unexecuted.'};put(newplan,q)
print(json.dumps({'plan_sha256':sha(newplan),'checkpoint_candidate_sha256':q['checkpoint_candidate_sha256'],'stage_paths':q['stage_path_count'],'artifact_paths':len(paths),'shared_files_untouched':True},indent=2))
