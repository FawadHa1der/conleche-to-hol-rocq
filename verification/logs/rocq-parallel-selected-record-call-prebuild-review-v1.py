"""Read-only metadata admission. No compiler, version query, process, Git, Docker or HOL action."""
from pathlib import Path
import argparse,ast,hashlib,json,os,re
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-selected-record-call'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-firstcheck-proposal-v1.json');assert sha(P)=='d17a5900bed684ca32dd0fba41a4edc6c0c96caafc270e66a920e896bcbb1cc8';p=load(P)
SP=Path(p['source_proposal']);assert sha(SP)==p['source_proposal_sha256']=='bfc7629adc467ef3ec724974561bdb0b878eeb18c70246e8270661f3977c8e8b';sp=load(SP)
assert p['sources']==sp['sources'] and p['new_modules']==sp['new_source_order']==['SourcePromiseRecordReplyShape','SourcePromiseSelectedRecordCall']
for path,h in p['preserved_evidence'].items():assert sha(path)==h,path
SR=Path(p['source_fidelity_review']);assert sha(SR)==p['source_fidelity_review_sha256']=='4f7478707e63384305f538e3797430aaa6b51a8fde2c49e1fdae0ae6d0f30914'
sr=load(SR);assert sr['status']=='author_source_fidelity_review_no_compiler' and sr['no_claim_that_source_proofs_have_executed']
assert sr['sources']=={name:row['sha256'] for name,row in p['sources'].items()}
assert sp['explicit_remaining_boundaries']==p['explicit_remaining_boundaries']==sr['limitations']
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']==sp['baseline_checkpoint']['sha256']=='82c6719b8426d9deab5699a48d2fef1d61a21447dea1d390d5868e773efa9d9d';c=load(C)
assert c['module_count']==len(c['objects'])==p['prior_modules']==4430 and c['assumption_categories']==p['prior_assumption_categories']=='all four empty'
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
assert len(seen)==p['transitive_source_modules']==1607 and len(seen-set(p['new_modules']))==p['old_provider_modules']==1605
assert not p['missing_original_provider_modules']
assert [len(sp['accepted_direct_provider_tables'][m])for m in p['new_modules']]==[17,18]
for m,table in sp['accepted_direct_provider_tables'].items():
 assert list(table)==[d for d in p['sources'][m]['direct_imports'] if d in c['objects']]
 for name,row in table.items():
  assert {k:row[k]for k in ['source_sha256','object_sha256']}==c['objects'][name]
  for kind,key in [('source_path','source_sha256'),('object_path','object_sha256')]:assert sha(row[kind])==row[key]
for e in sp['literal_upstream_excerpts']:
 assert sha(e['path'])==e['file_sha256']
 assert ''.join(Path(e['path']).read_text().splitlines(keepends=True)[e['first_line']-1:e['last_line']])==e['text']
assert sp['proof_body_counts']==[7,7] and sp['no_compiler_proof_FIFO_parent_Docker_Git_action']
assert 'actual outer worker/main PC must enter Invoke' in p['explicit_remaining_boundaries'][1]
assert p['retained_local_pairs']=={name:c['objects'][name]for name in ['SourceParallelSpawnTaskState','SourceParallelSpawnTaskReference','SourceParallelSpawnTaskOrder','SourceParallelSignalWaitValue','SourcePromiseConcreteRecordStep','SourcePromiseSelectedRecordInstructions']}
Q=Path(sp['source_packet']);assert sha(Q)==sp['source_packet_sha256']=='4d7039610fb84b4762435011807e808afdea071fdb7d3108b6ead72d0211686b';q=load(Q)
Q1=Path(sp['original_packet']['path']);assert sha(Q1)==sp['original_packet']['sha256']=='1e265e213adacf821a37952604f0a300d7c51d061cee156f373c11060067e66b';q1=load(Q1)
assert sp['parameter_correction']==q['correction']
assert sp['new_source_dependencies']=={p['new_modules'][0]:[],p['new_modules'][1]:[p['new_modules'][0]]}
for name in p['new_modules']:
 assert q['sources'][name]['source_text']==p['sources'][name]['source_text']
 for packet in [q,q1]:
  row=packet['sources'][name];assert Path(row['immutable_archive']).read_text()==row['source_text']and sha(row['immutable_archive'])==row['archive_sha256']==row['sha256']
shape=p['sources'][p['new_modules'][0]]['source_text'];call=p['sources'][p['new_modules'][1]]['source_text'];original=q1['sources'][p['new_modules'][1]]['source_text']
assert shape==q1['sources'][p['new_modules'][0]]['source_text']
old_application='SourcePromiseSelectedRecordInstructions.Step mode fuel pins ds hash parts base gate jobs';new_application='SourcePromiseSelectedRecordInstructions.Step ds hash base gate jobs'
assert original.count(old_application)==8 and call==original.replace(old_application,new_application)
assert call.count(new_application)==8 and old_application not in call
assert sha(q['correction']['diff'])==q['correction']['diff_sha256']=='396c3637a8c6fc648f36a7ba79ad338ce06756d89b1c2b2380fb2111a0fd6301'
selected=(R/'rocq/SourcePromiseSelectedRecordInstructions.v').read_text();step=selected[selected.index('Inductive Step:'):selected.index('Theorem actual')]
assert all(not re.search(r'\b'+v+r'\b',step)for v in ['mode','fuel','pins','parts'])
assert all(re.search(r'\b'+v+r'\b',step)for v in ['ds','hash','base','gate','jobs'])
assert not re.search(r'^Module \w+:=',shape+'\n'+call,re.M)
interval=call[call.index('Inductive Interval('):call.index('Theorem interval')]
assert 'SourcePromiseSelectedRecordInstructions.Step ds hash base gate jobs s actor mid' in interval and 'SourcePromiseRecordCall.Runs'not in interval
assert 'SourcePromiseRecordReplyShape.returned command actor key' in call
assert 'Theorem worker_claim' in call and 'Theorem missing_claim' in call
assert 'SourceTypedRefThreadFrames.invoke_owner' in shape and 'SourceTypedRefThreadFrames.tick_other' in shape
assert 'SourcePromiseRecordCall.Runs' not in shape and 'SourceParallelReadWorkerProgram.Claim' not in shape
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
# Entire wrapper is the previously executed Concrete wrapper; only proposal and prior-checkpoint pins change.
old=Path(p['prior_wrapper']);assert sha(old)==p['prior_wrapper_sha256']=='cccf14cd7fa7c795b4931b865bfba310ecafb43f4df707a6af506c54d7a9209f'
OP=Path(p['predecessor_proposal']);assert sha(OP)==p['predecessor_proposal_sha256']=='7022d13317fb82b14334c12e0931341a747499283c30e1154978ffc3a35cac87'
expected=old.read_text().replace(OP.name,P.name).replace(sha(OP),sha(P)).replace('feee47d96636b66f334517595776c7ad62563f987f697a40f5599a7322942ea4',sha(C))
H=L/(S+'-firstcheck-v1.py');assert H.read_text()==expected and sha(H)=='fdbfc929d8fb7d0c8a64f5215274df3c2b57a33f37d4f11824d9c0f2180e8b5f';tree=ast.parse(expected)
parents={child:node for node in ast.walk(tree)for child in ast.iter_child_nodes(node)}
calls=[n for n in ast.walk(tree)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='verify_retained']
assert len(calls)==2 and all(isinstance(parents[n],ast.Expr)for n in calls)
fn=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='verify_retained');assert not any(isinstance(n,ast.Return)for n in ast.walk(fn))
assert "if child.returncode==0:assert d['passed_modules']==p['new_modules'] and all('.vo'in x for x in d['outputs'].values())" in expected
assert 'if percent<20:'in expected and 'prelaunch_free_floor_kib=None'in expected and 'if free<'not in expected
assert sha(p['metadata_generator'])==p['metadata_generator_sha256']
assert p['firstcheck_only']and p['independent_kernel_audit_required_before_acceptance']and p['no_rebuild_of_prior_objects']and p['no_automatic_retry']and p['full_port_complete']is False
result={'status':'selected_record_call_firstchecks_metadata_read_only_passed_no_compiler','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'source_binding_sha256':sha(SP),'author_source_fidelity_review_sha256':sha(SR),'strict_builder_sha256':sha(B),'prior_checkpoint_sha256':sha(C),'prior_source_object_pairs':4430,'copied_library_objects':703,'prior_transcription_pins':len(c['transcription_files']),'selected_compiler_runtime_artifacts':4,'native_provenance_inventory':3705,'new_sources':{name:row['sha256']for name,row in p['sources'].items()},'transitive_source_modules':1607,'old_provider_source_modules':1605,'missing_providers':[],'direct_provider_pairs_per_module':[17,18],'source_excerpts_rechecked':3,'all_frozen_source_bytes_and_proofs_unchanged':True,'actual_outer_worker_Main_PC_entry_gap_preserved':True,'eight_exact_Section_parameter_application_corrections_preserved':True,'new_interval_uses_selected_primitive_steps_not_target_RecordCall_history':True,'scheduled_lift_and_missing_record_branch_limits_preserved':True,'inherited_relevant_environment_unchanged':True,'exact_wrapper_derivative_with_two_void_verifier_calls':True,'void_return_never_asserted_AST_checked':True,'passed_modules_assertion_preserved':True,'old_metadata_wrapper_failure_preserved':True,'unique_attempt1_outputs_and_new_vo_absent':True,'guards':p['guard_policy'],'firstcheck_only':True,'independent_kernel_required':True,'full_port_complete':False,'no_compiler_proof_process_Docker_parent_or_Git_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
