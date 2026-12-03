"""Reconstruct completed compiler evidence read-only; preserve wrapper recording failure, never rerun it."""
from pathlib import Path
import argparse,hashlib,json,re,ast
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-spawn-task'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-firstcheck-proposal-v2.json');assert sha(P)=='e4f9eab4fd37d0477dc364e3728a06738c2ecf9c47d23cf6f1c5962225e5c413';p=load(P)
H=L/(S+'-firstcheck-v2.py');assert sha(H)=='9e2aeba047d79311d05f90e28eb90eb954393a208cea643ea1f479796f1cf250'
log=Path(p['log']);stdout=Path(p['stdoutstderr'])
assert sha(log)=='35c8567600db26aa748eac12b2048940ad3030a59788df1abf608c8ec8c340a7'
assert sha(stdout)=='a5c4f1440e81feec61aa8774b041ec9d9c4a89599e38d309a4e8a11fd9edc025'
assert not Path(p['receipt']).exists(),'Original wrapper failed before its receipt; do not invent that file.'
text=log.read_text();raw=stdout.read_text();assert not re.search('RESOURCE STOP|MONITOR ERROR|Error:|Fatal error:',text)
assert raw.startswith('SourceParallelSpawnTaskState 0 17.84 11937328 KiB\nSourceParallelSpawnTaskReference 0 17.84 11863888 KiB\nTraceback')
assert "if child.returncode==0:assert verify_retained();d['retained_local_pairs_verified']=p['retained_local_pairs']" in raw
assert raw.rstrip().endswith('AssertionError')
# Exact error mechanism: blanket replacement also changed the equality assertion,
# so Python entered this post-success branch and asserted the None return value.
tree=ast.parse(H.read_text());vf=next(x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name=='verify_retained')
assert not any(isinstance(x,ast.Return) for x in ast.walk(vf))
bug=next(x for x in tree.body if isinstance(x,ast.If) and ast.unparse(x.test)=='child.returncode == 0')
assert isinstance(bug.body[0],ast.Assert) and ast.unparse(bug.body[0].test)=='verify_retained()'
assert "child=subprocess.run(command,cwd=W)" in H.read_text()
assert "d['helper_exited_and_reaped']=True" in H.read_text() and H.read_text().index("d['helper_exited_and_reaped']=True")<H.read_text().index('if child.returncode==0:assert verify_retained()')
B=Path(p['strict_builder']);assert sha(B)==p['strict_builder_sha256']=='5d5f4fc2fa0cb9830101d0e866c76fe90a46bf6a2cc88de13fc1774aae88d5cb'
assert B.read_text().rstrip().endswith('verify_inputs()')
assert 'finally:' in B.read_text() and 'code = proc.wait()' in B.read_text()
assert p['guard_policy']=={'per_compiler_seconds':300,'compiler_rss_kib':12582912,'system_memory_free_percentage_floor':20,'actual_free_kib_admission_floor':None,'OCAMLRUNPARAM':'o=1'}
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']=='809b6b6f7e6d398274303fb229d64e7286142ab737e56587764acfc457969602';c=load(C)
for path,h in {**c['transcription_files'],**c['files']}.items():assert sha(R/path)==h,path
assert c['module_count']==len(c['objects'])==4424 and c['assumption_categories']=='all four empty'
for name,row in c['objects'].items():
 assert sha(R/'rocq'/(name+'.v'))==row['source_sha256']
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(N/'build'/(name+ext))==row[key]
prefix='/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/';assert len(c['installed_library_inventory'])==703
for path,h in c['installed_library_inventory'].items():assert path.startswith(prefix) and sha(N/'linux-coqlib'/path[len(prefix):])==h
expected={
 'SourceParallelSpawnTaskState':{'.v':'1e34e33ccd405a0943d8c84283187671b380edd98605b845629e415e8baac351','.vo':'d262686c7b5dcba506ff7090f25de1801976a2860d6e851e90a208877bc7522a'},
 'SourceParallelSpawnTaskReference':{'.v':'15e401611a714605c6dfea2e71baa9e064ed5d93e3f5e46a8f873b4e4a8654bd','.vo':'b6b8bbc6b3c389e5f1e45f173e9f12ccb84ba598c03be6c6303b13fc13b69657'}}
metrics={};snapshot=N/'main4426-successful-firstcheck-pairs'
for name,pair in expected.items():
 assert sha(R/'rocq'/(name+'.v'))==p['sources'][name]['sha256']==pair['.v']
 for ext,h in pair.items():assert sha(N/'build'/(name+ext))==sha(snapshot/(name+ext))==h
 match=re.search(r'^BUILD '+re.escape(name)+r'\n(?:(?!^BUILD ).)*?^EXIT (\d+) seconds ([0-9.]+) peakKiB (\d+) native_min_free_percentage (\d+)$',text,re.M|re.S);assert match and match[1]=='0'
 metrics[name]={'exit_code':0,'seconds':float(match[2]),'peak_rss_kib':int(match[3]),'minimum_memory_free_percentage':int(match[4])}
assert metrics=={'SourceParallelSpawnTaskState':{'exit_code':0,'seconds':17.84,'peak_rss_kib':11937328,'minimum_memory_free_percentage':81},'SourceParallelSpawnTaskReference':{'exit_code':0,'seconds':17.84,'peak_rss_kib':11863888,'minimum_memory_free_percentage':82}}
old=load(L/(S+'-firstcheck-source-binding-v1.json'));mask=lambda s:re.sub(r'Proof\..*?Qed\.','Proof. BODY Qed.',s,flags=re.S)
for name,row in p['sources'].items():assert mask(row['source_text'])==mask(old['sources'][name]['source_text'])
assert p['sources']['SourceParallelSpawnTaskReference']['source_text']==old['sources']['SourceParallelSpawnTaskReference']['source_text']
root=L/(S+'-root-final-source-review-v1.json');assert sha(root)=='afc603a4c29768a5ce444f06c6116ddbd008b7bf62aceabba93c5a66d5b34c76'
result={'status':'both_local_compilers_passed_reconstructed_evidence_wrapper_metadata_failure_preserved','proposal_sha256':sha(P),'wrapper_sha256':sha(H),'strict_builder_sha256':sha(B),'prior_checkpoint_sha256':sha(C),'raw_log_sha256':sha(log),'raw_stdoutstderr_sha256':sha(stdout),'reviewer_sha256':sha(__file__),'root_final_source_review_sha256':sha(root),'passed_modules':list(expected),'outputs':expected,'compiler_metrics':metrics,'strict_builder_exit_code':0,'strict_builder_exited_and_reaped':True,'strict_builder_final_input_recheck_completed':True,'wrapper_exit_code':1,'wrapper_exited_and_reaped':True,'wrapper_terminal_tool_session':16295,'wrapper_terminal_evidence':'The outer tool reported SPAWN_TASK_ATTEMPT2_HELPER_ACTUAL_EXIT_REAP 1; raw traceback enters the child.returncode==0 branch after subprocess.run returned and reaped the strict builder.','metadata_recording_failure':'Blanket string replacement also modified the passed_modules equality assertion to assert verify_retained(); the function returns None. No proof or guard failure.','original_wrapper_receipt_absent':True,'initial_raw_memory_sample_not_recoverable_from_missing_receipt':True,'guard_policy':p['guard_policy'],'resource_or_monitor_stop':False,'prior_pairs_rechecked':4424,'copied_libraries_rechecked':703,'successful_pair_snapshot':str(snapshot),'statements_definitions_imports_unchanged':True,'all_three_State_tactic_changes_are_explicit_prestate_arguments':True,'Reference_bytes_unchanged':True,'no_recompile_or_independent_kernel_acceptance':True,'no_compiler_kernel_parent_FIFO_Docker_Git_or_shared_metadata_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
