"""Read-only metadata admission. No compiler, version query, process, Git, Docker or HOL action."""
from pathlib import Path
import argparse,ast,hashlib,json,os,re
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-spawn-task'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-firstcheck-proposal-v1.json');assert sha(P)=='156c935ff624333bc421f4365af926c2e8231b77331cc9bf18449674ba182b7a';p=load(P)
SP=Path(p['source_proposal']);assert sha(SP)==p['source_proposal_sha256']=='4c62d228732f07f5de5f9f0bb5276f6a588fdae398e32ddd1f6e8b818a6df265';sp=load(SP)
assert p['sources']==sp['sources'] and p['new_modules']==sp['new_source_order']==['SourceParallelSpawnTaskState','SourceParallelSpawnTaskReference']
for path,h in p['preserved_evidence'].items():assert sha(path)==h,path
for path,h in sp['original_source_packets'].items():assert sha(path)==h,path
originals=[load(path)for path in sp['original_source_packets']]
for name,old in zip(p['new_modules'],originals):
 expected=dict(old['source']);expected['direct_imports']=p['direct_local_imports'][name]
 assert p['sources'][name]==expected,name
SR=Path(p['root_source_review']);assert sha(SR)==p['root_source_review_sha256']==sha(p['independent_source_review'])==p['independent_source_review_sha256']=='dd9ce0ae67e7b394bcca087abce2a38dcf6b0253484d4176972d5f260f6f6fda'
sr=load(SR);assert sr['full_port_complete'] is False and sr['status']=='Source-reviewed; both modules uncompiled'
assert sr['sources']=={name:row['sha256']for name,row in p['sources'].items()}
assert sr['remaining']==sp['explicit_remaining_boundaries']==p['explicit_remaining_boundaries']
assert sp['original_explicit_limits']==[originals[0]['explicit_limits'],originals[1]['remaining_frontier']]
assert not sp['new_semantic_claims_added_by_binding']
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']==sp['baseline_checkpoint']['sha256']==sr['accepted_checkpoint_sha256']=='809b6b6f7e6d398274303fb229d64e7286142ab737e56587764acfc457969602';c=load(C)
assert c['module_count']==len(c['objects'])==p['prior_modules']==4424 and c['assumption_categories']==p['prior_assumption_categories']=='all four empty'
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
 assert all(dep in c['objects']or dep in p['new_modules'][:p['new_modules'].index(name)]for dep in imports)
 text=re.sub(r'\(\*.*?\*\)','',row['source_text'],flags=re.S)
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit|Parameter)\b',text)
 assert text.count('Proof.')==text.count('Qed.')==len(row['planned_theorems']);visit(name)
assert len(seen)==p['transitive_source_modules']==1723 and len(seen-set(p['new_modules']))==p['old_provider_modules']==1721
assert not p['missing_original_provider_modules']
assert [len(table)for table in sp['accepted_direct_provider_tables']]==sr['direct_provider_pairs_checked']==[8,12]
assert sp['accepted_direct_provider_tables']==[old['accepted_direct_providers']for old in originals]
for table in sp['accepted_direct_provider_tables']:
 for name,row in table.items():
  assert {k:row[k]for k in ['source_sha256','object_sha256']}==c['objects'][name]
  for kind,key in [('source_path','source_sha256'),('object_path','object_sha256')]:assert sha(row[kind])==row[key]
assert sp['literal_upstream_excerpts']==originals[0]['literal_source']
assert len(sp['literal_upstream_excerpts'])==sr['literal_upstream_excerpts_checked']==3
for e in sp['literal_upstream_excerpts']:
 assert sha(e['path'])==e['sha256']
 assert '\n'.join(Path(e['path']).read_text().splitlines()[e['first_line']-1:e['last_line']])+'\n'==e['text']
assert 'noMark=true' in originals[0]['explicit_limits'][6] or any('noMark=true' in x for x in originals[0]['explicit_limits'])
assert 'Foreign primitive steps selected by stored worker PCs' in p['explicit_remaining_boundaries']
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
# Entire accepted wrapper unchanged except proposal name/hash and exact prior-checkpoint hash.
old=Path(p['prior_wrapper']);assert sha(old)==p['prior_wrapper_sha256']=='4e432c3c21ad15c03ecf92882a8b3918739843d521f1c1f54e5c6486c13799e6'
expected=old.read_text().replace('rocq-parallel-main-stored-drain-firstcheck-proposal-v1.json',P.name).replace('d7a0367e54e3d6da07e923d76c8a2365ca0fd1edb5aa394ea98f91cfd6bdab9b',sha(P)).replace('6bbe9c7344b8feba7deae062e2daa1f27c4d9dcc874c7f8006eb7b1088bdbc0a',sha(C))
H=L/(S+'-firstcheck-v1.py');assert H.read_text()==expected;ast.parse(expected)
assert 'if percent<20:'in expected and 'prelaunch_free_floor_kib=None'in expected and 'if free<'not in expected
assert p['firstcheck_only']and p['independent_kernel_audit_required_before_acceptance']and p['no_rebuild_of_prior_objects']and p['no_automatic_retry']and p['full_port_complete']is False
result={'status':'two_joint_spawn_task_firstchecks_metadata_read_only_passed_no_compiler','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'source_binding_sha256':sha(SP),'root_source_review_sha256':sha(SR),'strict_builder_sha256':sha(B),'prior_checkpoint_sha256':sha(C),'prior_source_object_pairs':4424,'copied_library_objects':703,'prior_transcription_pins':len(c['transcription_files']),'selected_compiler_runtime_artifacts':4,'native_provenance_inventory':3705,'new_sources':{name:row['sha256']for name,row in p['sources'].items()},'transitive_source_modules':1723,'old_provider_source_modules':1721,'missing_providers':[],'direct_provider_pairs_per_module':[8,12],'source_excerpts_rechecked':3,'all_original_source_bytes_and_proofs_unchanged':True,'original_limits_and_worker_PC_foreign_step_gap_preserved':True,'inherited_relevant_environment_unchanged':True,'exact_wrapper_derivative_three_pin_substitutions_only':True,'unique_attempt1_outputs_and_new_vo_absent':True,'guards':p['guard_policy'],'firstcheck_only':True,'independent_kernel_required':True,'full_port_complete':False,'no_compiler_proof_process_Docker_parent_or_Git_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
