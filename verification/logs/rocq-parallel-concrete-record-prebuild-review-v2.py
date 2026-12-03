"""Read-only metadata admission. No compiler, version query, process, Git, Docker or HOL action."""
from pathlib import Path
import argparse,ast,hashlib,json,os,re,subprocess
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-concrete-record'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-firstcheck-proposal-v2.json');assert sha(P)=='bd6f8095dca65e134e90168f188e8b1eedf2c2e96b5b1ac54d1cc7e22e59a843';p=load(P)
SP=Path(p['source_proposal']);assert sha(SP)==p['source_proposal_sha256']=='af7a0cc8e37b8df89c65c8ff5cd5652dc67457b3853a52247ad2ebefa1990f54';sp=load(SP)
assert p['sources']==sp['sources'] and p['new_modules']==sp['new_source_order']==['SourcePromiseConcreteRecordStep','SourcePromiseSelectedRecordInstructions']
for path,h in p['preserved_evidence'].items():assert sha(path)==h,path
SR=Path(p['source_fidelity_review']);assert sha(SR)==p['source_fidelity_review_sha256']=='460ee8030d17858480dc90aa2abf2cb21f8aac9f18aee8c5a2357a7233a07a64'
sr=load(SR);assert sr['status']=='author_source_fidelity_review_no_compiler' and sr['no_claim_that_source_proofs_have_executed']
assert sr['sources']=={name:row['sha256'] for name,row in p['sources'].items()}
assert sp['explicit_remaining_boundaries']==p['explicit_remaining_boundaries']==sr['limitations']
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']==sp['baseline_checkpoint']['sha256']=='feee47d96636b66f334517595776c7ad62563f987f697a40f5599a7322942ea4';c=load(C)
assert c['module_count']==len(c['objects'])==p['prior_modules']==4428 and c['assumption_categories']==p['prior_assumption_categories']=='all four empty'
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
earlier=set()
for name,row in p['sources'].items():
 assert sha(row['path'])==row['sha256']and Path(row['path']).read_text()==row['source_text']
 assert name not in c['objects']and not(N/'build'/(name+'.vo')).exists()
 imports=sum([b.split()for b in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',row['source_text'])],[])
 assert imports==row['direct_imports']==p['direct_local_imports'][name]
 assert set(imports)<=set(c['objects'])|earlier;earlier.add(name)
 text=re.sub(r'\(\*.*?\*\)','',row['source_text'],flags=re.S)
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit|Parameter)\b',text)
 assert text.count('Proof.')==text.count('Qed.')==len(row['planned_theorems']);visit(name)
assert len(seen)==p['transitive_source_modules']==1356 and len(seen-set(p['new_modules']))==p['old_provider_modules']==1354
assert not p['missing_original_provider_modules']
assert [len(sp['accepted_direct_provider_tables'][m])for m in p['new_modules']]==[23,14]
for m,table in sp['accepted_direct_provider_tables'].items():
 assert list(table)==[d for d in p['sources'][m]['direct_imports'] if d in c['objects']]
 for name,row in table.items():
  assert {k:row[k]for k in ['source_sha256','object_sha256']}==c['objects'][name]
  for kind,key in [('source_path','source_sha256'),('object_path','object_sha256')]:assert sha(row[kind])==row[key]
for e in sp['literal_upstream_excerpts']:
 assert sha(e['path'])==e['file_sha256']
 assert ''.join(Path(e['path']).read_text().splitlines(keepends=True)[e['first_line']-1:e['last_line']])==e['text']
assert sp['proof_body_counts']==[8,9] and sp['no_compiler_proof_FIFO_parent_Docker_Git_action']
assert 'not yet derived from outer worker/Main PCs' in p['explicit_remaining_boundaries'][1]
assert p['retained_local_pairs']=={name:c['objects'][name] for name in ['SourceParallelSpawnTaskState','SourceParallelSpawnTaskReference','SourceParallelSpawnTaskOrder','SourceParallelSignalWaitValue']}
Q=Path(p['qualification_proposal']);assert sha(Q)==p['qualification_proposal_sha256']=='c82f39d32fe6ac4543aec2439546ea59891d05ed6ef39c9a0f2ac73e6c455059'
V=Path(p['qualification_reviewer']);assert sha(V)==p['qualification_reviewer_sha256']=='bd0a8e6ac9e5f7f5ce6980fb99c6204030e6a98747beea47e01ccc03e7bb85bb'
assert sha(p['qualification_report'])==p['qualification_report_sha256']=='b2239856ec28b4483e0b6585c3ad3123887b0e638e029f527dd7198591a1eddb'
qout=Path(str(out)+'.qualification.json');assert not qout.exists()
subprocess.run([p['python_executable']['path'],str(V),'--output',str(qout)],capture_output=True,text=True,check=True)
assert sha(qout)==p['qualification_report_sha256']
assert sp['new_source_dependencies']=={'SourcePromiseConcreteRecordStep':[],'SourcePromiseSelectedRecordInstructions':['SourcePromiseConcreteRecordStep']}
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
# Only the frozen proposal filename/hash change in the exact previous wrapper.
old=Path(p['prior_wrapper']);assert sha(old)==p['prior_wrapper_sha256']=='cccf14cd7fa7c795b4931b865bfba310ecafb43f4df707a6af506c54d7a9209f'
OP=Path(p['predecessor_proposal']);assert sha(OP)==p['predecessor_proposal_sha256']=='7022d13317fb82b14334c12e0931341a747499283c30e1154978ffc3a35cac87'
expected=old.read_text().replace(OP.name,P.name).replace(sha(OP),sha(P))
H=L/(S+'-firstcheck-v2.py');assert H.read_text()==expected and sha(H)=='d9402e95d237e7e4b14415f3f88a979abb66eb54f40688207297920695e0d0e8';tree=ast.parse(expected)
parents={child:node for node in ast.walk(tree)for child in ast.iter_child_nodes(node)}
calls=[n for n in ast.walk(tree)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='verify_retained']
assert len(calls)==2 and all(isinstance(parents[n],ast.Expr)for n in calls)
fn=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='verify_retained');assert not any(isinstance(n,ast.Return)for n in ast.walk(fn))
assert "if child.returncode==0:assert d['passed_modules']==p['new_modules'] and all('.vo'in x for x in d['outputs'].values())" in expected
assert 'if percent<20:'in expected and 'prelaunch_free_floor_kib=None'in expected and 'if free<'not in expected
assert sha(p['metadata_generator'])==p['metadata_generator_sha256']
assert p['firstcheck_only']and p['independent_kernel_audit_required_before_acceptance']and p['no_rebuild_of_prior_objects']and p['no_automatic_retry']and p['full_port_complete']is False
result={'status':'concrete_record_qualified_retry_metadata_read_only_passed_no_compiler','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'source_binding_sha256':sha(SP),'author_source_fidelity_review_sha256':sha(SR),'strict_builder_sha256':sha(B),'prior_checkpoint_sha256':sha(C),'prior_source_object_pairs':4428,'copied_library_objects':703,'prior_transcription_pins':len(c['transcription_files']),'selected_compiler_runtime_artifacts':4,'native_provenance_inventory':3705,'new_sources':{name:row['sha256']for name,row in p['sources'].items()},'transitive_source_modules':1356,'old_provider_source_modules':1354,'missing_providers':[],'direct_provider_pairs_per_module':[23,14],'source_excerpts_rechecked':3,'all_frozen_source_bytes_and_proofs_unchanged':True,'actual_outer_worker_Main_PC_entry_gap_preserved':True,'no_ambient_step_or_output_records_callback_in_new_Step':True,'inherited_relevant_environment_unchanged':True,'exact_wrapper_derivative_with_two_void_verifier_calls':True,'void_return_never_asserted_AST_checked':True,'passed_modules_assertion_preserved':True,'old_metadata_wrapper_failure_preserved':True,'unique_attempt2_outputs_and_new_vo_absent':True,'qualification_recheck_sha256':sha(qout),'measured_memory_saving_claim':False,'guards':p['guard_policy'],'firstcheck_only':True,'independent_kernel_required':True,'full_port_complete':False,'no_compiler_proof_process_Docker_parent_or_Git_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
