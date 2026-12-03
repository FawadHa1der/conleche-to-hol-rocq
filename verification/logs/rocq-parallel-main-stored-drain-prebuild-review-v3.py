"""Read-only metadata admission. No compiler, version query, process, Git, Docker or HOL action."""
from pathlib import Path
import argparse,ast,hashlib,json,os,re
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-main-stored-drain'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-firstcheck-proposal-v3.json');assert sha(P)=='add1f0e3d2a9cc3d0d5214d7c0336b764ba474342fbbdde1f2607b5dd5704a21';p=load(P)
SP=Path(p['source_proposal']);assert sha(SP)==p['source_proposal_sha256']=='a6f461f6db96726fa60ca7302d16d2a4f1b381aa9564b732631948135057f941';sp=load(SP)
assert p['sources']=={'SourceParallelMainStoredDrain':sp['sources']['SourceParallelMainStoredDrain']}and p['new_modules']==['SourceParallelMainStoredDrain']
assert sp['new_source_order']==['SourceTypedRefReadOnlyValue','SourceParallelMainStoredDrain']
for path,h in p['preserved_evidence'].items():assert sha(path)==h,path
SR=Path(p['root_source_review']);assert sha(SR)==p['root_source_review_sha256']==sha(p['independent_source_review'])==p['independent_source_review_sha256']=='6c0c4cc0f1c760ee459f904dc6812994a1263d7582f50c406515d214dcbc8be7'
original=load(L/(S+'-source-proposal-v1.json'));assert sha(L/(S+'-source-proposal-v1.json'))=='1a3a3e4b24e4970b0f7b8764b864a2a7ca584394438c1797f8b3255342a4584a'
sr=load(SR);assert sr['proposal_sha256']==sha(L/(S+'-source-proposal-v1.json'))and sr['proof_launches']==0 and sr['full_port_complete']is False
assert sr['source_hashes']=={n:r['sha256']for n,r in original['sources'].items()}and sr['remaining']==sp['explicit_remaining_boundaries']==p['explicit_remaining_boundaries']
assert 'not a full driver/heap refinement'in sr['semantic_review']
assert 'constructed successful-flush erasure witness, not a derived full driver trace'in p['scope']
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']==sp['baseline_checkpoint']['sha256']==sr['prior_checkpoint_sha256']=='6bbe9c7344b8feba7deae062e2daa1f27c4d9dcc874c7f8006eb7b1088bdbc0a';c=load(C)
assert c['module_count']==len(c['objects'])==p['prior_modules']==4422 and c['assumption_categories']==p['prior_assumption_categories']=='all four empty'
assert c['compile_resource_limit_kib']==12582912 and c['compile_system_memory_free_percentage_floor']==20
assert c['full_port_complete']is False and c['final_recursive_audit_required']
for path,h in c['transcription_files'].items():assert sha(R/path)==h,path
for path,h in c['files'].items():assert sha(R/path)==h,path
for name,row in c['objects'].items():
 assert sha(R/'rocq'/(name+'.v'))==row['source_sha256'],name
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(N/'build'/(name+ext))==row[key],(name,ext)
oldlib='/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/';assert len(c['installed_library_inventory'])==703
for path,h in c['installed_library_inventory'].items():assert path.startswith(oldlib)and sha(N/'linux-coqlib'/path[len(oldlib):])==h,path
# Exact passed pair remains a local input only; no rebuild or kernel acceptance.
assert set(p['retained_local_firstcheck_pairs'])=={'SourceTypedRefReadOnlyValue'}
receipt=Path(p['retained_local_firstcheck_receipt']);assert sha(receipt)==p['retained_local_firstcheck_receipt_sha256'];rr=load(receipt)
assert rr['helper_exit_code']==1 and rr['helper_exited_and_reaped']and rr['passed_modules']==['SourceTypedRefReadOnlyValue']
for name,pair in p['retained_local_firstcheck_pairs'].items():
 assert pair=={'source_sha256':rr['outputs'][name]['.v'],'object_sha256':rr['outputs'][name]['.vo']}
 assert sha(R/'rocq'/(name+'.v'))==pair['source_sha256']
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:
  assert sha(N/'build'/(name+ext))==pair[key]
  assert sha(N/'main-drain-readonly-attempt2-retained'/(name+ext))==pair[key]
before=original['sources']['SourceTypedRefReadOnlyValue']['source_text']
expected_readonly=before.replace('eapply W.invoked;[exact Safe|exact I|exact Invoke].','eapply (W.invoked V R None who H.Get s out);[exact Safe|exact I|exact Invoke].').replace('by(eapply W.invoked;[exact Safe|exact I|exact Invoke]).','by(eapply (W.invoked V R None who H.Get s mid);[exact Safe|exact I|exact Invoke]).')
assert (R/'rocq/SourceTypedRefReadOnlyValue.v').read_text()==expected_readonly==sp['sources']['SourceTypedRefReadOnlyValue']['source_text']
before_main=original['sources']['SourceParallelMainStoredDrain']['source_text']
assert sp['sources']['SourceParallelMainStoredDrain']['source_text']==before_main.replace('From Stdlib Require Import Lists.List.\n','From Stdlib Require Import Lists.List.\nFrom Stdlib Require Import Arith.PeanoNat.\n')
assert p['retained_local_firstchecks_are_not_kernel_accepted']
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name);path=R/'rocq'/(name+'.v')
 if name in p['retained_local_firstcheck_pairs']:assert sha(path)==p['retained_local_firstcheck_pairs'][name]['source_sha256']
 elif name not in p['new_modules']:assert name in c['objects']and sha(path)==c['objects'][name]['source_sha256'],name
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',path.read_text()):
  for dep in block.split():visit(dep)
for name,row in p['sources'].items():
 assert sha(row['path'])==row['sha256']and Path(row['path']).read_text()==row['source_text']
 assert name not in c['objects']and not(N/'build'/(name+'.vo')).exists()
 imports=sum([b.split()for b in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',row['source_text'])],[])
 assert imports==row['direct_imports']==p['direct_local_imports'][name]
 assert all(dep in c['objects']or dep in p['retained_local_firstcheck_pairs']or dep in p['new_modules'][:p['new_modules'].index(name)]for dep in imports)
 text=re.sub(r'\(\*.*?\*\)','',row['source_text'],flags=re.S)
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit|Parameter)\b',text)
 assert text.count('Proof.')==text.count('Qed.')==len(row['planned_theorems']);visit(name)
assert len(seen)==p['transitive_source_modules']==1726 and len(seen-set(p['new_modules'])-set(p['retained_local_firstcheck_pairs']))==p['old_provider_modules']==1724
assert not p['missing_original_provider_modules']
assert len(sp['accepted_direct_providers'])==sr['accepted_direct_providers']==19
for name,row in sp['accepted_direct_providers'].items():
 assert row['accepted_pair']==c['objects'][name]
 for kind,key in [('source','source_sha256'),('object','object_sha256')]:assert sha(row[kind]['path'])==row[kind]['sha256']==c['objects'][name][key]
excerpts=[]
def walk(value):
 if isinstance(value,dict):
  if set(['path','sha256','first_line','last_line','text']).issubset(value):excerpts.append(value)
  for child in value.values():walk(child)
 elif isinstance(value,list):
  for child in value:walk(child)
walk(sp['source_fidelity_map']);assert len(excerpts)==sr['matched_source_excerpts']==13
for e in excerpts:
 assert sha(e['path'])==e['sha256']
 assert '\n'.join(Path(e['path']).read_text().splitlines()[e['first_line']-1:e['last_line']])+'\n'==e['text']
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
# Entire accepted retained-pair wrapper unchanged except proposal name/hash and exact baseline.
old=Path(p['prior_wrapper']);assert sha(old)==p['prior_wrapper_sha256']=='f5abae75b6d1ea4a1fbef635087284c919b69de4bf7c730f6e9d77a034a88610'
expected=old.read_text().replace('rocq-parallel-worker-task-storage-firstcheck-proposal-v4.json',P.name).replace('57cae9aab65e9a65c487fed4953d4d0e58aaff5c476810b1718bb03c4dc55d9d',sha(P)).replace('0f44f34692cc89b8e5a511a2f5aee2fef3fe044c9ae320affb01fc36e6935c0c',sha(C))
H=L/(S+'-firstcheck-v3.py');assert H.read_text()==expected;ast.parse(expected)
assert 'if percent<20:'in expected and 'prelaunch_free_floor_kib=None'in expected and 'if free<'not in expected
assert p['firstcheck_only']and p['independent_kernel_audit_required_before_acceptance']and p['no_rebuild_of_prior_objects']and p['no_automatic_retry']and p['full_port_complete']is False
result={'status':'one_main_stored_drain_retry_metadata_read_only_passed_reuse_local_readonly_no_compiler','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'source_plan_sha256':sha(SP),'root_source_review_sha256':sha(SR),'strict_builder_sha256':sha(B),'prior_checkpoint_sha256':sha(C),'prior_source_object_pairs':4422,'copied_library_objects':703,'prior_transcription_pins':len(c['transcription_files']),'selected_compiler_runtime_artifacts':4,'native_provenance_inventory':3705,'new_sources':{name:row['sha256']for name,row in p['sources'].items()},'transitive_source_modules':1726,'old_provider_source_modules':1724,'missing_providers':[],'direct_provider_pairs':19,'source_excerpts_rechecked':13,'main_only_singleton_import_added_all_other_bytes_unchanged':True,'readonly_two_exact_proof_argument_instantiations_locally_passed':True,'retained_readonly_pair':p['retained_local_firstcheck_pairs'],'root_source_status_uncompiled_is_historical_readonly_local_compile_now_passed':True,'main_finish_is_constructed_successful_flush_erasure_not_full_driver_trace':True,'all_source_boundary_limitations_preserved':True,'inherited_relevant_environment_unchanged':True,'exact_wrapper_derivative_three_pin_substitutions_only':True,'unique_attempt3_outputs_and_main_vo_absent':True,'guards':p['guard_policy'],'firstcheck_only':True,'independent_kernel_required':True,'full_port_complete':False,'no_compiler_proof_process_Docker_parent_or_Git_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
