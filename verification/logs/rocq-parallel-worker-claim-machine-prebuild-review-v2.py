"""Read-only metadata admission; no compiler, process, Git, Docker, FIFO or parent action.
This checks exact inputs and the unchanged guarded driver, not the Rocq proof bodies.
"""
from pathlib import Path
import argparse,ast,hashlib,json,os,re
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-worker-claim-machine'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-firstcheck-proposal-v2.json');assert sha(P)=='4aa6ee91a7f042ffc4518970fc4dbe13b1ddc7da3c79294dbb39f6dfe60c86ad';p=load(P)
SP=Path(p['source_proposal']);assert sha(SP)==p['source_proposal_sha256']=='ab277d6290b48817df7decad0d20b7c9e934dd1ea7e61163ce281d006c13c992';sp=load(SP)
mods=['SourcePromiseSelectedQueuePrimitives','SourcePromiseSelectedCursorPrimitives','SourceParallelWorkerClaimMachine','SourceParallelWorkerClaimAllocation','SourceParallelWorkerClaimObservation','SourceParallelWorkerCursorAlignment','SourceParallelWorkerRecordAvailability','SourceParallelWorkerCounterAvailability']
assert p['sources']==sp['sources']and p['new_modules']==sp['new_source_order']==list(p['sources'])==mods
for path,h in p['preserved_evidence'].items():assert sha(path)==h,path
SR=Path(p['source_fidelity_review']);assert sha(SR)==p['source_fidelity_review_sha256']=='50eead9ed0a49fe27fb9edec49dc3d4b6e99415292bb0f1aca7e6a26ba7a8575';sr=load(SR)
assert sr['status']=='author_source_fidelity_review_no_compiler'and sr['no_claim_that_source_proofs_have_executed']and sr['root_independent_prebuild_review_required']
assert sr['sources']=={n:r['sha256']for n,r in p['sources'].items()}
assert sr['proof_body_count']==85 and sr['source_binding']==sp['source_binding']
assert p['explicit_remaining_boundaries']==sp['explicit_remaining_boundaries']==sr['limitations']
assert p['resource_policy_clarification']==sp['resource_policy_clarification']==sr['resource_policy_clarification']
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']==sp['saved_base']['sha256']=='3a4fc36e6d7d9c6ca8f08adf9a8fc95060df5040152059c6b39628d75b5738f0';c=load(C)
assert C==Path(sp['saved_base']['path'])and c['module_count']==len(c['objects'])==p['prior_modules']==4432
assert c['assumption_categories']==p['prior_assumption_categories']=='all four empty'
assert c['compile_resource_limit_kib']==12582912 and c['compile_system_memory_free_percentage_floor']==20
assert c['full_port_complete']is False and c['final_recursive_audit_required']
for path,h in c['transcription_files'].items():assert sha(R/path)==h,path
for path,h in c['files'].items():assert sha(R/path)==h,path
for n,row in c['objects'].items():
 assert sha(R/'rocq'/(n+'.v'))==row['source_sha256'],n
 for ext,key in[('.v','source_sha256'),('.vo','object_sha256')]:assert sha(N/'build'/(n+ext))==row[key],(n,ext)
oldlib='/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/';assert len(c['installed_library_inventory'])==703
for path,h in c['installed_library_inventory'].items():assert path.startswith(oldlib)and sha(N/'linux-coqlib'/path[len(oldlib):])==h,path
seen=set()
def visit(n):
 if n in seen:return
 seen.add(n);path=R/'rocq'/(n+'.v')
 if n not in mods:assert n in c['objects']and sha(path)==c['objects'][n]['source_sha256'],n
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',path.read_text()):
  for dep in block.split():visit(dep)
earlier=set();counts=[]
for n,row in p['sources'].items():
 assert Path(row['path'])==R/'rocq'/(n+'.v')and sha(row['path'])==row['sha256']and Path(row['path']).read_text()==row['source_text']
 assert sha(row['immutable_archive'])==row['archive_sha256']==row['sha256']and Path(row['immutable_archive']).read_text()==row['source_text']
 assert n not in c['objects']and not(N/'build'/(n+'.vo')).exists(),n
 imports=sum([b.split()for b in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',row['source_text'])],[])
 assert imports==row['direct_imports']==p['direct_local_imports'][n]
 assert set(imports)<=set(c['objects'])|earlier and [d for d in imports if d in mods]==sp['fresh_dependency_order'][n];earlier.add(n)
 text=re.sub(r'\(\*.*?\*\)','',row['source_text'],flags=re.S)
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit|Parameter)\b',text)
 assert not re.search(r'^Module\s+\w+\s*:=',text,re.M)
 assert text.count('Proof.')==text.count('Qed.')==len(row['planned_theorems']);counts.append(len(row['planned_theorems']));visit(n)
assert counts==[4,4,14,15,3,18,6,21]and sum(counts)==85
assert len(seen)==p['transitive_source_modules']==1718 and len(seen-set(mods))==p['old_provider_modules']==1710 and not p['missing_original_provider_modules']
assert [len(sp['accepted_direct_provider_tables'][n])for n in mods]==[19,27,36,4,16,19,17,31]
direct=set()
for n,table in sp['accepted_direct_provider_tables'].items():
 assert list(table)==[d for d in p['sources'][n]['direct_imports']if d in c['objects']]
 for name,row in table.items():
  direct.add(name);assert {k:row[k]for k in['source_sha256','object_sha256']}==c['objects'][name]
  for kind,key in[('source_path','source_sha256'),('object_path','object_sha256')]:assert sha(row[kind])==row[key]
for e in sp['literal_upstream_excerpts']:
 assert sha(e['file']['path'])==e['file']['sha256']=='81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787'
 assert ''.join(Path(e['file']['path']).read_text().splitlines(keepends=True)[e['first_line']-1:e['last_line']])==e['text']
assert [(e['first_line'],e['last_line'])for e in sp['literal_upstream_excerpts']]==[(487,492),(520,528),(550,565),(670,686),(982,1001)]
# Previously reviewed v3/v4 source bytes remain immutable; the final two units are additive.
for key,h in[('preserved_v3','1e698ab8a593f4594a0b57ddbf5bcd01a61f5ec17b41f0f23bd1e2d32c3095a4'),('preserved_v4','c204e65d88cd7eba3742ea02809e94b53128e5925ea9abe2c9636864ac234e69')]:assert sha(sp[key]['path'])==sp[key]['sha256']==h
v3=load(sp['preserved_v3']['path']);v4=load(sp['preserved_v4']['path'])
assert set(v3['sources'])==set(mods[:5])
for n,row in v3['sources'].items():assert sha(row['immutable_archive']['path'])==row['immutable_archive']['sha256']==row['working_source']['sha256']==p['sources'][n]['sha256']
assert sha(v4['immutable_archive']['path'])==v4['immutable_archive']['sha256']==v4['new_source']['sha256']==p['sources'][mods[5]]['sha256']
assert v4['unchanged_v3_source_hashes']=={n:row['working_source']['sha256']for n,row in v3['sources'].items()}
assert sp['no_compiler_kernel_FIFO_parent_Docker_Git_or_shared_metadata_action']and sp['full_port_complete']is False
assert 'uncompiled/unsealed' in sp['explicit_remaining_boundaries'][0]
assert 'WaitBoundary' in sp['explicit_remaining_boundaries'][1]and 'InstallBoundary' in sp['explicit_remaining_boundaries'][2]
assert 'native allocation/address/shared-object/task/thread identity' in sp['explicit_remaining_boundaries'][4]
assert 'Finite observation intervals do not prove fairness or termination' in sp['explicit_remaining_boundaries'][5]
assert p['retained_local_pairs']=={n:c['objects'][n]for n in['SourceParallelSpawnTaskState','SourceParallelSpawnTaskReference','SourceParallelSpawnTaskOrder','SourceParallelSignalWaitValue','SourcePromiseConcreteRecordStep','SourcePromiseSelectedRecordInstructions','SourcePromiseRecordReplyShape','SourcePromiseSelectedRecordCall']}
B=Path(p['strict_builder']);assert sha(B)==p['strict_builder_sha256']=='5d5f4fc2fa0cb9830101d0e866c76fe90a46bf6a2cc88de13fc1774aae88d5cb';bs=B.read_text();ast.parse(bs)
assert 'rss_limit = 12 * 1024 * 1024'in bs and 'pressure_floor = 20'in bs and 'time.monotonic() - start > 300'in bs and "OCAMLRUNPARAM='o=1'"in bs
assert 'finally:'in bs and 'proc.wait()'in bs and 'cannot rebuild frozen object'in bs and bs.count('verify_inputs()')==3
assert 'start_new_session'not in bs and 'killpg'not in bs and 'str(proc.pid)'in bs
assert p['guard_policy']==sp['main_resource_policy']==sr['guards']==dict(per_compiler_seconds=300,compiler_rss_kib=12582912,system_memory_free_percentage_floor=20,actual_free_kib_admission_floor=None,OCAMLRUNPARAM='o=1')
assert p['command']==['python3',str(B),'--prior-checkpoint',p['prior_checkpoint'],'--log',p['log'],'--time']+mods
for key in['log','receipt','stdoutstderr']:assert not Path(p[key]).exists(),key
prov=Path(p['native_provenance']);assert sha(prov)==p['native_provenance_sha256']=='ed6731824795a69cc9aa684fd8aabb12a67aad855e0f83551a50248cea80fe3c';inventory=load(prov)['native_artifact_sha256'];assert len(inventory)==p['native_inventory_count']==3705
for path,h in p['selected_compiler_runtime_sha256'].items():assert sha(path)==h==inventory[path],path
assert len(p['selected_compiler_runtime_sha256'])==4 and sha(p['python_executable']['path'])==p['python_executable']['sha256']
for key,value in p['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,key
# The full executable wrapper remains the accepted wrapper with only proposal/checkpoint pin substitutions.
old=Path(p['prior_wrapper']);assert sha(old)==p['prior_wrapper_sha256']=='fdbfc929d8fb7d0c8a64f5215274df3c2b57a33f37d4f11824d9c0f2180e8b5f'
OP=Path(p['predecessor_proposal']);assert sha(OP)==p['predecessor_proposal_sha256']=='d17a5900bed684ca32dd0fba41a4edc6c0c96caafc270e66a920e896bcbb1cc8'
expected=old.read_text().replace(OP.name,P.name).replace(sha(OP),sha(P)).replace(load(OP)['prior_checkpoint_sha256'],sha(C))
H=L/(S+'-firstcheck-v2.py');assert H.read_text()==expected and sha(H)=='1bbe1259a444cf56afef4fd9135dbd93366696ebc81cd9b3da938fe53ca5ef32';tree=ast.parse(expected)
parents={child:node for node in ast.walk(tree)for child in ast.iter_child_nodes(node)}
calls=[n for n in ast.walk(tree)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='verify_retained']
assert len(calls)==2 and all(isinstance(parents[n],ast.Expr)for n in calls)
fn=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='verify_retained');assert not any(isinstance(n,ast.Return)for n in ast.walk(fn))
assert "if child.returncode==0:assert d['passed_modules']==p['new_modules'] and all('.vo'in x for x in d['outputs'].values())"in expected
assert 'if percent<20:'in expected and 'prelaunch_free_floor_kib=None'in expected and 'if free<'not in expected
assert sha(p['metadata_generator'])==p['metadata_generator_sha256']
cor=p['metadata_description_correction'];V1=Path(cor['preserved_v1_proposal']);H1=Path(cor['preserved_v1_helper'])
assert sha(V1)==cor['preserved_v1_proposal_sha256']=='f3e0599ac64852412f454b2664355176008d616f4bcca83484143061ddc0a79b'
assert sha(H1)==cor['preserved_v1_helper_sha256']=='6295cc005e4276984d7d646fbcb72771f492e1c726f9de5b6a2794e97f740937'
v1=load(V1);changed={k for k in set(v1)|set(p)if v1.get(k)!=p.get(k)};assert changed=={'runtime_checks','metadata_description_correction','preserved_evidence'}
assert {k:v for k,v in p['preserved_evidence'].items()if k not in[str(V1),str(H1)]}==v1['preserved_evidence']
assert H.read_text()==H1.read_text().replace(V1.name,P.name).replace(sha(V1),sha(P))
assert 'does not create or monitor a separate compiler process group' in p['runtime_checks']
assert p['firstcheck_only']and p['independent_kernel_audit_required_before_acceptance']and p['no_rebuild_of_prior_objects']and p['no_automatic_retry']and p['full_port_complete']is False
result={'status':'worker_machine_firstchecks_metadata_read_only_passed_no_compiler','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'source_packet_sha256':sha(SP),'author_source_fidelity_review_sha256':sha(SR),'strict_builder_sha256':sha(B),'prior_checkpoint_sha256':sha(C),'prior_source_object_pairs':4432,'copied_library_objects':703,'prior_transcription_pins':len(c['transcription_files']),'selected_compiler_runtime_artifacts':4,'native_provenance_inventory':3705,'new_sources':{n:r['sha256']for n,r in p['sources'].items()},'uncompiled_proof_bodies_per_module':counts,'uncompiled_proof_bodies':85,'transitive_source_modules':1718,'old_provider_source_modules':1710,'missing_providers':[],'direct_provider_pairs_per_module':[19,27,36,4,16,19,17,31],'unique_direct_providers':len(direct),'source_excerpts_rechecked':5,'v3_five_and_v4_alignment_bytes_unchanged':True,'new_availability_sources_frozen_only_not_proof_checked':True,'native_wait_install_and_full_Main_integration_still_open':True,'inherited_relevant_environment_unchanged':True,'exact_wrapper_derivative_with_two_void_verifier_calls':True,'void_return_never_asserted_AST_checked':True,'passed_modules_assertion_preserved':True,'old_metadata_wrapper_failure_preserved':True,'unique_attempt1_outputs_and_new_vo_absent':True,'direct_compiler_PID_monitor_not_group_monitor_description_corrected':True,'guards':p['guard_policy'],'firstcheck_only':True,'independent_kernel_required':True,'full_port_complete':False,'no_compiler_proof_process_Docker_parent_or_Git_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
