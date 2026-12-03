from pathlib import Path
import hashlib,json,shutil,re,sys
W=Path.cwd();R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-worker-task-storage';h=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def write(p,t):assert not p.exists(),p;p.write_text(t)
def dump(p,d):write(p,json.dumps(d,indent=2)+'\n')
mods=['SourceParallelWorkerTaskStore','SourceParallelStoredTaskEffects'];oldH=L/'rocq-parallel-install-spawn-prefix-native-kernel-v2.py';oldP=L/'rocq-parallel-install-spawn-prefix-native-audit-proposal-v2.json';op=json.loads(oldP.read_text());cpath=L/'rocq-parallel-install-spawn-prefix-closure-checkpoint.json';c=json.loads(cpath.read_text());assert c['module_count']==4420
snap=N/'main4422-successful-firstcheck-pairs';assert not snap.exists();snap.mkdir();objects={}
for m in mods:
 objects[m]={'source_sha256':h(R/'rocq'/(m+'.v')),'object_sha256':h(N/'build'/(m+'.vo'))}
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:
  q=N/'build'/(m+ext);assert h(q)==objects[m][key];shutil.copyfile(q,snap/q.name)
receipts={}
for m,i in zip(mods,[3,6]):
 q=L/(S+f'-firstcheck-attempt{i}-checkpoint.json');d=json.loads(q.read_text());log=L/(S+f'-firstcheck-attempt{i}.log');raw=L/(S+f'-firstcheck-attempt{i}-stdoutstderr.log');assert m in d['passed_modules']and d['outputs'][m]=={'.v':objects[m]['source_sha256'],'.vo':objects[m]['object_sha256']}
 block=re.search(r'^BUILD '+re.escape(m)+r'\n(?:(?!^BUILD ).)*?^EXIT 0 seconds ([0-9.]+) peakKiB (\d+) native_min_free_percentage (\d+)$',log.read_text(),re.M|re.S);assert block
 receipts[m]={'receipt':str(q),'receipt_sha256':h(q),'log':str(log),'log_sha256':h(log),'stdoutstderr':str(raw),'stdoutstderr_sha256':h(raw),'overall_helper_exit_code':d['helper_exit_code'],'module_compiler_exit_code':0,'module_seconds':float(block[1]),'module_peak_rss_kib':int(block[2]),'module_minimum_memory_free_percentage':int(block[3])}
sp=L/(S+'-source-proposal-v7.json');sourceplan=json.loads(sp.read_text());pinfiles={str(q.relative_to(R)):h(q)for q in sorted(L.glob(S+'-*'))if q.is_file()};proofguard=json.loads((L/(S+'-firstcheck-proposal-v6.json')).read_text())
P=L/(S+'-native-audit-proposal-v1.json');H=L/(S+'-native-kernel-v1.py')
p={'status':'prepared_two_target_kernel_audit_not_run','prior_checkpoint':str(cpath.relative_to(R)),'prior_checkpoint_sha256':h(cpath),'prior_module_count':4420,'module_count':4422,'new_modules':mods,'new_objects':objects,'successful_source_object_snapshot':str(snap),'firstcheck_records':receipts,'firstcheck_evidence_kind':'WorkerTaskStore passed in attempt3 before Effects failed; exact pair reused unchanged through one-target Effects attempts4-6. Effects passed in attempt6. No redundant rebuild, and neither pair independently kernel accepted yet.','source_plan':str(sp.relative_to(R)),'source_plan_sha256':h(sp),'evidence_files':pinfiles,'native_provenance':op['native_provenance'],'native_provenance_sha256':op['native_provenance_sha256'],'native_checker':op['native_checker'],'python_executable':op['python_executable'],'native_environment':op['native_environment'],'inherited_relevant_variables_expected':proofguard['inherited_relevant_variables_expected'],'guards':op['guards'],'actual_free_kib_admission_floor':None,'command':op['command'][:10]+[x for m in mods for x in ['-norec','ConLeche.'+m]],'kernel_log':'verification/logs/'+S+'-native-kernel-attempt1.log','audit_receipt':str(L/(S+'-native-kernel-attempt1-receipt.json')),'stdoutstderr':str(L/(S+'-native-kernel-attempt1-stdoutstderr.log')),'audited_objects_output':str(N/'main4422-audited-new-objects.json'),'expected_checkpoint':'verification/logs/'+S+'-closure-checkpoint.json','helper':str(H),'predecessor_helper':str(oldH),'predecessor_helper_sha256':h(oldH),'predecessor_proposal':str(oldP),'predecessor_proposal_sha256':h(oldP),'fully_recursive_audited_module_count':3299,'final_recursive_audit_required':True,'full_port_complete':False,'registration_mutation':False,'compiler_or_kernel_launched':False,'scope':'Conditional source worker-PC/completion/storage and report/drain observation interpreter. Successful installation requires stored noMark=true. Replies are obtained from actual Completed cells and remain stable across modeled steps. Both new targets will be checked against exact4420 previously audited dependencies; this is not final full recursive audit or native runtime refinement.','explicit_remaining_boundaries':sourceplan['remaining_obligations'][1:],'historical_status_note':'All source-only/uncompiled statuses in immutable earlier packets are historical. TaskStore attempt3 and Effects attempt6 are now local firstcheck successes; no independent kernel result exists yet.','metadata_generator':str(Path(__file__)),'metadata_generator_sha256':h(__file__)}
prefix='''from pathlib import Path
import argparse,json,hashlib,subprocess,time,re,os,sys
w=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight')
r=w/'port';n=w/'.proof-native';b=n/'build';prefix=n/'opam/conleche-native'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
parser=argparse.ArgumentParser();mode=parser.add_mutually_exclusive_group(required=True)
mode.add_argument('--review-only',action='store_true');mode.add_argument('--audit',action='store_true')
args=parser.parse_args()
proposal_path=Path(PROPOSAL)
proposal=json.loads(proposal_path.read_text());assert proposal['helper_sha256']==sha(Path(__file__))
assert sha(proposal['predecessor_helper'])==proposal['predecessor_helper_sha256']
assert sha(proposal['predecessor_proposal'])==proposal['predecessor_proposal_sha256']
assert sha(proposal['metadata_generator'])==proposal['metadata_generator_sha256']
assert sha(sys.executable)==proposal['python_executable']['sha256']
for key,value in proposal['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,(key,os.environ.get(key),value)
previous=json.loads((r/proposal['prior_checkpoint']).read_text());assert sha(r/proposal['prior_checkpoint'])==proposal['prior_checkpoint_sha256']
assert previous['module_count']==len(previous['objects'])==4420 and previous['assumption_categories']=='all four empty'
mods=proposal['new_modules'];objects=proposal['new_objects'];assert mods==list(objects)==['SourceParallelWorkerTaskStore','SourceParallelStoredTaskEffects']
assert not set(mods)&set(previous['objects']);all_objects={**previous['objects'],**objects};assert len(all_objects)==4422
assert proposal['guards']=={'seconds':600,'rss_kib':12582912,'host_memory_free_percentage_floor':20,'sampling_seconds':0.5}
assert proposal['actual_free_kib_admission_floor']is None
assert proposal['final_recursive_audit_required']and previous['final_recursive_audit_required']and not proposal['full_port_complete']
assert proposal['fully_recursive_audited_module_count']==previous['fully_recursive_audited_module_count']==3299
def check():
 merged={}
 for table in [previous.get('transcription_files',{}),previous['files'],proposal['evidence_files']]:
  for path,h in table.items():
   assert path not in merged or merged[path]==h,path
   merged[path]=h
 for path,h in merged.items():assert sha(r/path)==h,path
 for name,pair in all_objects.items():
  assert sha(r/'rocq'/(name+'.v'))==pair['source_sha256'],name
  for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(b/(name+ext))==pair[key],(name,ext)
 for name,pair in objects.items():
  for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(Path(proposal['successful_source_object_snapshot'])/(name+ext))==pair[key]
  row=proposal['firstcheck_records'][name];fpath=Path(row['receipt']);assert sha(fpath)==row['receipt_sha256'];f=json.loads(fpath.read_text())
  assert f['helper_exited_and_reaped']and f['helper_exit_code']==row['overall_helper_exit_code']and name in f['passed_modules']
  assert f['outputs'][name]=={'.v':pair['source_sha256'],'.vo':pair['object_sha256']}
  assert f['guard_policy']=={'per_compiler_seconds':300,'compiler_rss_kib':12582912,'system_memory_free_percentage_floor':20,'actual_free_kib_admission_floor':None,'OCAMLRUNPARAM':'o=1'}
  assert sha(row['log'])==row['log_sha256']and sha(row['stdoutstderr'])==row['stdoutstderr_sha256']
  match=re.search(r'^BUILD '+re.escape(name)+r'\\n(?:(?!^BUILD ).)*?^EXIT 0 seconds ([0-9.]+) peakKiB (\\d+) native_min_free_percentage (\\d+)$',Path(row['log']).read_text(),re.M|re.S);assert match
  assert(float(match[1]),int(match[2]),int(match[3]))==(row['module_seconds'],row['module_peak_rss_kib'],row['module_minimum_memory_free_percentage'])
 old='/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/';assert len(previous['installed_library_inventory'])==703
 for path,h in previous['installed_library_inventory'].items():assert path.startswith(old)and sha(n/'linux-coqlib'/path[len(old):])==h,path
 provenance_path=r/proposal['native_provenance'];assert sha(provenance_path)==proposal['native_provenance_sha256']
 provenance=json.loads(provenance_path.read_text());assert len(provenance['native_artifact_sha256'])==3705
 for path,h in provenance['native_artifact_sha256'].items():assert sha(path)==h,path
 assert sha(proposal['native_checker']['path'])==proposal['native_checker']['sha256']
check()
'''.replace('PROPOSAL',repr(str(P)))
old=oldH.read_text();tail=old[old.index('env=dict(os.environ,**proposal[\'native_environment\'])'):]
tail=tail.replace(" print('MAIN4420_METADATA_ONLY_PASS:4418 exact prior pairs+2 preserved new pairs;4422 proposed inputs;703 libraries;3705 runtime; no compiler or checker launched',flush=True)"," print('MAIN4422_METADATA_ONLY_PASS:4420 exact prior pairs+2 preserved local-pass pairs;703 libraries;3705 runtime; no compiler or checker launched',flush=True)")
tail=tail.replace('All4422 proposed source/registration inputs, preserved firstcheck evidence,4420 source/object pairs','All4422 source/object pairs, preserved firstcheck/failure evidence').replace('exact4418 previously audited dependencies','exact4420 previously audited dependencies').replace('MAIN4420','MAIN4422').replace('both2_new_targets_independently_kernel_checked_exact4418_audited_dependencies','both2_new_targets_independently_kernel_checked_exact4420_audited_dependencies')
write(H,prefix+tail);p['helper_sha256']=h(H);p['kernel_invocation']=[p['python_executable']['path'],str(H),'--audit'];p['review_invocation']=[p['python_executable']['path'],str(H),'--review-only'];dump(P,p)
print('proposal',h(P),'helper',h(H),'evidence',len(pinfiles));print('pairs',objects)
