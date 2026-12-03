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
P=L/(S+'-firstcheck-proposal-v1.json');assert sha(P)=='d620c7f83960105475e57f0efc9cc1dbc1404e6acf124dfba57df80153c9c643';p=load(P)
SP=Path(p['source_proposal']);assert sha(SP)==p['source_proposal_sha256']=='27d028ba607792a07fce7263390d40548dffd045c01272a2fd1db32fd3cc5b8c';sp=load(SP)
assert p['sources']==sp['sources'] and p['new_modules']==sp['new_source_order']==['SourceParallelSpawnTaskOrder','SourceParallelSignalWaitValue']
for path,h in p['preserved_evidence'].items():assert sha(path)==h,path
for path,h in sp['original_source_packets'].items():assert sha(path)==h,path
originals=[load(path)for path in sp['original_source_packets']]
assert p['sources']['SourceParallelSpawnTaskOrder']['source_text']==originals[0]['source']['source_text']
assert p['sources']['SourceParallelSignalWaitValue']['source_text']==originals[1]['source_text']
SR=Path(p['root_source_review']);assert sha(SR)==p['root_source_review_sha256']==sha(p['independent_source_review'])==p['independent_source_review_sha256']=='e664da0bb3637a0e04ad27418dbe817e246c3622a35256590eb91d22c0b0e6ab'
sr=load(SR);assert sr['full_port_complete'] is False and sr['status']=='root_source_review_only_no_compile_acceptance'
assert sr['source_sha256']=={row['path']:row['sha256']for row in p['sources'].values()}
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
assert len(seen)==p['transitive_source_modules']==1725 and len(seen-set(p['new_modules']))==p['old_provider_modules']==1723
assert not p['missing_original_provider_modules']
assert [len(sp['accepted_direct_provider_tables'][m])for m in p['new_modules']]==[6,8]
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
assert sp['proof_body_counts']==[6,4] and sp['no_source_edit_or_execution']
assert 'signal-only interval' in p['explicit_remaining_boundaries'][2]
assert p['retained_local_pairs']=={name:c['objects'][name]for name in ['SourceParallelSpawnTaskState','SourceParallelSpawnTaskReference']}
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
# The original wrapper is retained; the only new logic is an explicit side-effect verifier.
old=Path(p['prior_wrapper']);assert sha(old)==p['prior_wrapper_sha256']=='435acd8a323c0f91586e17c0ada91aff6cc2cb1ab154129512f4cf0990ddf656'
expected=old.read_text().replace('rocq-parallel-spawn-task-firstcheck-proposal-v1.json',P.name).replace('156c935ff624333bc421f4365af926c2e8231b77331cc9bf18449674ba182b7a',sha(P)).replace('809b6b6f7e6d398274303fb229d64e7286142ab737e56587764acfc457969602',sha(C))
function="""def verify_retained():
 for name,row in p['retained_local_pairs'].items():
  assert sha(R/'rocq'/(name+'.v'))==row['source_sha256'],name
  for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(W/'.proof-native/build'/(name+ext))==row[key],(name,ext)
verify_retained()
"""
needle="log=Path(p['log']);receipt=Path(p['receipt']);assert not log.exists()and not receipt.exists()\n";assert expected.count(needle)==1;expected=expected.replace(needle,function+needle,1)
needle="d['passed_modules']=re.findall";assert expected.count(needle)==1;expected=expected.replace(needle,"verify_retained()\nd['retained_local_pairs_verified']=p['retained_local_pairs']\n"+needle,1)
H=L/(S+'-firstcheck-v1.py');assert H.read_text()==expected;tree=ast.parse(expected)
parents={child:node for node in ast.walk(tree)for child in ast.iter_child_nodes(node)}
calls=[n for n in ast.walk(tree)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='verify_retained']
assert len(calls)==2 and all(isinstance(parents[n],ast.Expr)for n in calls)
fn=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='verify_retained');assert not any(isinstance(n,ast.Return)for n in ast.walk(fn))
assert "if child.returncode==0:assert d['passed_modules']==p['new_modules'] and all('.vo'in x for x in d['outputs'].values())" in expected
assert 'if percent<20:'in expected and 'prelaunch_free_floor_kib=None'in expected and 'if free<'not in expected
assert sha(p['metadata_generator'])==p['metadata_generator_sha256']
assert p['firstcheck_only']and p['independent_kernel_audit_required_before_acceptance']and p['no_rebuild_of_prior_objects']and p['no_automatic_retry']and p['full_port_complete']is False
result={'status':'order_signal_firstchecks_metadata_read_only_passed_no_compiler','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'source_binding_sha256':sha(SP),'root_source_review_sha256':sha(SR),'strict_builder_sha256':sha(B),'prior_checkpoint_sha256':sha(C),'prior_source_object_pairs':4426,'copied_library_objects':703,'prior_transcription_pins':len(c['transcription_files']),'selected_compiler_runtime_artifacts':4,'native_provenance_inventory':3705,'new_sources':{name:row['sha256']for name,row in p['sources'].items()},'transitive_source_modules':1725,'old_provider_source_modules':1723,'missing_providers':[],'direct_provider_pairs_per_module':[6,8],'source_excerpts_rechecked':1,'all_frozen_source_bytes_and_proofs_unchanged':True,'original_limits_and_global_PC_gap_preserved':True,'inherited_relevant_environment_unchanged':True,'exact_wrapper_derivative_with_two_void_verifier_calls':True,'void_return_never_asserted_AST_checked':True,'passed_modules_assertion_preserved':True,'old_metadata_wrapper_failure_preserved':True,'unique_attempt1_outputs_and_new_vo_absent':True,'guards':p['guard_policy'],'firstcheck_only':True,'independent_kernel_required':True,'full_port_complete':False,'no_compiler_proof_process_Docker_parent_or_Git_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
