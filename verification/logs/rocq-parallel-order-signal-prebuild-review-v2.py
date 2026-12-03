"""Read-only metadata admission. No compiler, version query, process, Git, Docker or HOL action."""
from pathlib import Path
import argparse,ast,hashlib,json,os,re
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-order-signal'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-firstcheck-proposal-v2.json');assert sha(P)=='ad7f61035d2bdc7e2f0a30c6d4db7ed6810550279db286108c54d4e1cd8f60e2';p=load(P)
SP=Path(p['source_proposal']);assert sha(SP)==p['source_proposal_sha256']=='b8cd66f64341ef279e207b4ec042276705d6a43aa107e5843907fdb96a49eb95';sp=load(SP)
assert p['sources']==sp['sources'] and p['new_modules']==sp['new_source_order']==['SourceParallelSignalWaitValue']
for path,h in p['preserved_evidence'].items():assert sha(path)==h,path
for path,h in sp['original_source_packets'].items():assert sha(path)==h,path
originals=[load(path)for path in sp['original_source_packets']]
assert (R/'rocq/SourceParallelSpawnTaskOrder.v').read_text()==originals[0]['source']['source_text']
oldtext=originals[1]['source_text'];assert oldtext.count('S.Step mode fuel pins ds hash parts base gate jobs owner key')==2 and oldtext.count('S.Runs mode fuel pins ds hash parts base gate jobs owner key')==2
expected_source=oldtext.replace('S.Step mode fuel pins ds hash parts base gate jobs owner key','S.Step owner key').replace('S.Runs mode fuel pins ds hash parts base gate jobs owner key','S.Runs owner key')
assert p['sources']['SourceParallelSignalWaitValue']['source_text']==expected_source
assert sha(sp['exact_source_diff'])==sp['exact_source_diff_sha256']=='da0981dfb5d16fd71b673466805100bbdefdbb1e6f226ae71121e2fa4a7729c7'
import difflib
assert Path(sp['exact_source_diff']).read_text()==''.join(difflib.unified_diff(oldtext.splitlines(True),expected_source.splitlines(True),fromfile='attempt1/SourceParallelSignalWaitValue.v',tofile='attempt2/SourceParallelSignalWaitValue.v'))
SR=Path(p['root_source_review']);assert sha(SR)==p['root_source_review_sha256']==sha(p['independent_source_review'])==p['independent_source_review_sha256']=='e664da0bb3637a0e04ad27418dbe817e246c3622a35256590eb91d22c0b0e6ab'
sr=load(SR);assert sr['full_port_complete'] is False and sr['status']=='root_source_review_only_no_compile_acceptance'
oldbinding=load(sp['original_two_source_binding']);assert sha(sp['original_two_source_binding'])==sp['original_two_source_binding_sha256']
assert sr['source_sha256']=={row['path']:row['sha256']for row in oldbinding['sources'].values()}
assert sha(sp['original_two_source_proposal'])==sp['original_two_source_proposal_sha256']
assert p['root_source_review_applies_to_preserved_original_bytes'] and p['exact_parameter_only_correction']
assert not p['preserved_source_statement_and_proof_bytes']
assert sp['explicit_remaining_boundaries']==p['explicit_remaining_boundaries']
assert sp['original_limits']=={'Order':originals[0]['explicit_limits'],'Signal':originals[1]['limitations']}
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']==sp['baseline_checkpoint']['sha256']==sr['checkpoint_sha256']=='b2d07312d4895a444c3da422f9f9cb487ea61389ea13700347283a819c6147fd';c=load(C)
assert c['module_count']==len(c['objects'])==p['prior_modules']==4426 and c['assumption_categories']==p['prior_assumption_categories']=='all four empty'
assert c['compile_resource_limit_kib']==12582912 and c['compile_system_memory_free_percentage_floor']==20
assert c['full_port_complete']is False and c['final_recursive_audit_required']
for path,h in c['transcription_files'].items():assert sha(R/path)==h,path
for path,h in c['files'].items():assert sha(R/path)==h,path
for name,row in c['objects'].items():
 assert sha(R/'rocq'/(name+'.v'))==row['source_sha256'],name
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(N/'build'/(name+ext))==row[key],(name,ext)
oldlib='/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/';assert len(c['installed_library_inventory'])==703
for path,h in c['installed_library_inventory'].items():assert path.startswith(oldlib)and sha(N/'linux-coqlib'/path[len(oldlib):])==h,path
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name);path=R/'rocq'/(name+'.v')
 if name not in p['new_modules']:assert name in c['objects']and sha(path)==c['objects'][name]['source_sha256'],name
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',path.read_text()):
  for dep in block.split():visit(dep)
for name,row in p['sources'].items():
 assert sha(row['path'])==row['sha256']and Path(row['path']).read_text()==row['source_text']
 assert name not in c['objects']and not(N/'build'/(name+'.vo')).exists()
 imports=sum([b.split()for b in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',row['source_text'])],[])
 assert imports==row['direct_imports']==p['direct_local_imports'][name]
 assert all(dep in c['objects']for dep in imports)
 text=re.sub(r'\(\*.*?\*\)','',row['source_text'],flags=re.S)
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit|Parameter)\b',text)
 assert text.count('Proof.')==text.count('Qed.')==len(row['planned_theorems']);visit(name)
assert len(seen)==p['transitive_source_modules']==1353 and len(seen-set(p['new_modules']))==p['old_provider_modules']==1352
assert not p['missing_original_provider_modules']
assert [len(sp['accepted_direct_provider_tables'][m])for m in p['new_modules']]==[8]
for m,table in sp['accepted_direct_provider_tables'].items():
 assert list(table)==p['sources'][m]['direct_imports']
 for name,row in table.items():
  assert {k:row[k]for k in ['source_sha256','object_sha256']}==c['objects'][name]
  for kind,key in [('source_path','source_sha256'),('object_path','object_sha256')]:assert sha(row[kind])==row[key]
for name,row in originals[1]['providers'].items():assert {k:row[k]for k in ['source_sha256','object_sha256']}==c['objects'][name]
assert sp['literal_upstream_excerpt']==originals[1]['literal_source'];e=sp['literal_upstream_excerpt']
assert sha(e['path'])==e['sha256']
assert ''.join(Path(e['path']).read_text().splitlines(keepends=True)[e['first_line']-1:e['last_line']])==e['text']
assert 'uncompiled State b3d2c1e6' in sp['historical_provider_correction'] and 'accepted4426 State1e34e33c/VOd262686c' in sp['historical_provider_correction']
assert sp['proof_body_counts']==[4] and sp['no_compiler_execution']
assert 'signal-only interval' in p['explicit_remaining_boundaries'][2]
attempt=load(sp['attempt1_receipt']);assert sha(sp['attempt1_receipt'])==sp['attempt1_receipt_sha256']=='cc802b0c740c2b833a8d547616fbce2f7671a181fe152e214f62d32f9a46ba52'
assert attempt['helper_exited_and_reaped'] and attempt['helper_exit_code']==1 and attempt['passed_modules']==['SourceParallelSpawnTaskOrder']
order={'source_sha256':attempt['outputs']['SourceParallelSpawnTaskOrder']['.v'],'object_sha256':attempt['outputs']['SourceParallelSpawnTaskOrder']['.vo']}
assert order=={'source_sha256':'ea94ae48382f6b6c809ad6183342dd9c1f8090a9f8a6980290d1baa69bea0f15','object_sha256':'6b8563eb7fd1f89c103a39059ace4af0c8b0738d23b006f7a2a0c7f8aa7aa3bc'}
assert p['retained_local_pairs']=={**{name:c['objects'][name]for name in ['SourceParallelSpawnTaskState','SourceParallelSpawnTaskReference']},'SourceParallelSpawnTaskOrder':order}==sp['retained_local_pairs']
for name,row in p['retained_local_pairs'].items():
 assert sha(R/'rocq'/(name+'.v'))==row['source_sha256']
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(N/'build'/(name+ext))==row[key]
for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(Path(p['retained_Order_snapshot'])/('SourceParallelSpawnTaskOrder'+ext))==order[key]
log=L/(S+'-firstcheck-attempt1.log');assert sha(log)==attempt['log_sha256']=='18bbb6c008e3a1ad3f88e9e349a7fc1e869e7ee15c8533d824e9cfa52e92920e'
assert 'EXIT 0 seconds 17.51 peakKiB 12111728' in log.read_text() and 'The term "mode" has type "CheckMode" while it is expected to have type "nat".' in log.read_text()
# Exact accepted source and a compiled consumer corroborate the dropped Section parameters.
sig=(R/'rocq/SourcePromiseSignalInstruction.v').read_text();body=sig[sig.index('Inductive Step:'):sig.index('Theorem projected')]
assert all(not re.search(r'\b'+name+r'\b',body) for name in ['mode','fuel','pins','ds','hash','parts','base','gate','jobs'])
consumer=R/'rocq/SourcePromiseCallerPhaseFrame.v';assert sha(consumer)==c['objects']['SourcePromiseCallerPhaseFrame']['source_sha256']
assert 'SourcePromiseSignalInstruction.Runs owner key before after' in consumer.read_text()
assert not (L/(S+'-firstcheck-attempt2-checkpoint.json')).exists()
B=Path(p['strict_builder']);assert sha(B)==p['strict_builder_sha256']=='5d5f4fc2fa0cb9830101d0e866c76fe90a46bf6a2cc88de13fc1774aae88d5cb';bs=B.read_text();ast.parse(bs)
assert 'rss_limit = 12 * 1024 * 1024'in bs and 'pressure_floor = 20'in bs and 'time.monotonic() - start > 300'in bs and "OCAMLRUNPARAM='o=1'"in bs
assert 'finally:'in bs and 'proc.wait()'in bs and 'cannot rebuild frozen object'in bs and bs.count('verify_inputs()')==3
assert p['guard_policy']=={'per_compiler_seconds':300,'compiler_rss_kib':12582912,'system_memory_free_percentage_floor':20,'actual_free_kib_admission_floor':None,'OCAMLRUNPARAM':'o=1'}
assert p['command']==['python3',str(B),'--prior-checkpoint',p['prior_checkpoint'],'--log',p['log'],'--time']+p['new_modules']
for key in ['log','receipt','stdoutstderr']:assert not Path(p[key]).exists(),key
prov=Path(p['native_provenance']);assert sha(prov)==p['native_provenance_sha256']=='ed6731824795a69cc9aa684fd8aabb12a67aad855e0f83551a50248cea80fe3c';inventory=load(prov)['native_artifact_sha256'];assert len(inventory)==p['native_inventory_count']==3705
for path,h in p['selected_compiler_runtime_sha256'].items():assert sha(path)==h==inventory[path],path
assert len(p['selected_compiler_runtime_sha256'])==4 and sha(p['python_executable']['path'])==p['python_executable']['sha256']
for key,value in p['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,key
# Wrapper changes only its proposal path/hash; the correct void-return calls stay byte-exact.
old=Path(p['prior_wrapper']);assert sha(old)==p['prior_wrapper_sha256']=='b49d0f01ce1ddfda14b5d9767d272c8045599acdd70c47dff7c5dd144e4e624f'
expected=old.read_text().replace('rocq-parallel-order-signal-firstcheck-proposal-v1.json',P.name).replace('d620c7f83960105475e57f0efc9cc1dbc1404e6acf124dfba57df80153c9c643',sha(P))
H=L/(S+'-firstcheck-v2.py');assert H.read_text()==expected;tree=ast.parse(expected)
parents={child:node for node in ast.walk(tree)for child in ast.iter_child_nodes(node)}
calls=[n for n in ast.walk(tree)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='verify_retained']
assert len(calls)==2 and all(isinstance(parents[n],ast.Expr)for n in calls)
fn=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='verify_retained');assert not any(isinstance(n,ast.Return)for n in ast.walk(fn))
assert "if child.returncode==0:assert d['passed_modules']==p['new_modules'] and all('.vo'in x for x in d['outputs'].values())" in expected
assert 'if percent<20:'in expected and 'prelaunch_free_floor_kib=None'in expected and 'if free<'not in expected
assert sha(p['metadata_generator'])==p['metadata_generator_sha256']
assert p['firstcheck_only']and p['independent_kernel_audit_required_before_acceptance']and p['no_rebuild_of_prior_objects']and p['no_automatic_retry']and p['full_port_complete']is False
result={'status':'signal_parameter_only_retry_metadata_read_only_passed_no_compiler','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'source_binding_sha256':sha(SP),'root_source_review_sha256':sha(SR),'strict_builder_sha256':sha(B),'prior_checkpoint_sha256':sha(C),'prior_source_object_pairs':4426,'copied_library_objects':703,'prior_transcription_pins':len(c['transcription_files']),'selected_compiler_runtime_artifacts':4,'native_provenance_inventory':3705,'new_sources':{name:row['sha256']for name,row in p['sources'].items()},'transitive_source_modules':1353,'old_provider_source_modules':1352,'missing_providers':[],'direct_provider_pairs_per_module':[8],'source_excerpts_rechecked':1,'exact_four_Section_parameter_applications_corrected':True,'retained_Order_pair_unchanged_not_rebuilt':True,'prior_attempt_log_source_receipt_preserved':True,'original_limits_and_global_PC_gap_preserved':True,'inherited_relevant_environment_unchanged':True,'exact_wrapper_derivative_with_two_void_verifier_calls':True,'void_return_never_asserted_AST_checked':True,'passed_modules_assertion_preserved':True,'old_metadata_wrapper_failure_preserved':True,'unique_attempt2_outputs_and_Signal_vo_absent':True,'guards':p['guard_policy'],'firstcheck_only':True,'independent_kernel_required':True,'full_port_complete':False,'no_compiler_proof_process_Docker_parent_or_Git_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
