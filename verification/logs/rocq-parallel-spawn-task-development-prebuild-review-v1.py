"""Read-only gate for root's bounded proof-body-only attempts2..4. No compiler or parent action."""
from pathlib import Path
import argparse,ast,hashlib,json,os,re
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-spawn-task'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--proposal',required=True);a.add_argument('--proposal-sha256',required=True);a.add_argument('--output',required=True);a=a.parse_args()
P=Path(a.proposal);assert sha(P)==a.proposal_sha256;p=load(P);out=Path(a.output);assert not out.exists()
assert p['attempt_number'] in [2,3,4] and p['proof_body_only_gate']
OP=Path(p['original_proposal']);assert sha(OP)==p['original_proposal_sha256']=='156c935ff624333bc421f4365af926c2e8231b77331cc9bf18449674ba182b7a';old=load(OP)
OS=Path(p['original_source_binding']);assert sha(OS)==p['original_source_binding_sha256']=='4c62d228732f07f5de5f9f0bb5276f6a588fdae398e32ddd1f6e8b818a6df265';original=load(OS)
assert p['full_cohort_order']==old['new_modules']==['SourceParallelSpawnTaskState','SourceParallelSpawnTaskReference']
for path,h in p['preserved_evidence'].items():assert sha(path)==h,path
SP=Path(p['source_proposal']);assert sha(SP)==p['source_proposal_sha256'];sp=load(SP)
assert sp['sources']==p['all_sources']
mask=lambda text:re.sub(r'Proof\..*?Qed\.','Proof. BODY Qed.',text,flags=re.S)
for name,row in p['all_sources'].items():
 text=Path(row['path']).read_text();assert sha(row['path'])==row['sha256'] and text==row['source_text']
 assert mask(text)==mask(original['sources'][name]['source_text']),name
 assert text.count('Proof.')==text.count('Qed.')==len(row['planned_theorems'])
 stripped=re.sub(r'\(\*.*?\*\)','',text,flags=re.S)
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit|Parameter)\b',stripped)
 assert row['direct_imports']==original['sources'][name]['direct_imports']
assert p['new_modules']==[name for name in p['full_cohort_order'] if name not in p['retained_local_pairs']]
assert p['sources']=={name:p['all_sources'][name] for name in p['new_modules']}
for name in p['new_modules']:assert not (N/'build'/(name+'.vo')).exists()
for name,row in p['retained_local_pairs'].items():
 assert sha(row['source_path'])==sha(row['build_source_path'])==row['source_sha256']
 assert sha(row['object_path'])==row['object_sha256']
 found=False
 for n in range(1,p['attempt_number']):
  q=load(L/(S+f'-firstcheck-attempt{n}-checkpoint.json'))
  if name in q['passed_modules']:
   assert q['helper_exited_and_reaped'] and q['outputs'][name]=={'.v':row['source_sha256'],'.vo':row['object_sha256']};found=True
 assert found
for n in range(1,p['attempt_number']):
 q=load(L/(S+f'-firstcheck-attempt{n}-checkpoint.json'));assert q['helper_exited_and_reaped']
 assert not re.search('RESOURCE STOP|MONITOR ERROR',(L/(S+f'-firstcheck-attempt{n}.log')).read_text())
 for name in p['full_cohort_order']:assert (L/(S+f'-attempt{n}-'+name+'.v')).exists()
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']==old['prior_checkpoint_sha256']=='809b6b6f7e6d398274303fb229d64e7286142ab737e56587764acfc457969602';c=load(C)
assert len(c['objects'])==c['module_count']==4424 and c['assumption_categories']=='all four empty'
for path,h in {**c['transcription_files'],**c['files']}.items():assert sha(R/path)==h,path
for name,row in c['objects'].items():
 assert sha(R/'rocq'/(name+'.v'))==row['source_sha256']
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(N/'build'/(name+ext))==row[key]
prefix='/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/';assert len(c['installed_library_inventory'])==703
for path,h in c['installed_library_inventory'].items():assert path.startswith(prefix) and sha(N/'linux-coqlib'/path[len(prefix):])==h
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name)
 if name not in p['full_cohort_order']:assert name in c['objects'],name
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',(R/'rocq'/(name+'.v')).read_text()):
  for dep in block.split():visit(dep)
for name in p['full_cohort_order']:visit(name)
assert len(seen)==p['transitive_source_modules']==1723
assert p['guard_policy']==old['guard_policy']=={'per_compiler_seconds':300,'compiler_rss_kib':12582912,'system_memory_free_percentage_floor':20,'actual_free_kib_admission_floor':None,'OCAMLRUNPARAM':'o=1'}
B=Path(p['strict_builder']);assert sha(B)==p['strict_builder_sha256']==old['strict_builder_sha256']=='5d5f4fc2fa0cb9830101d0e866c76fe90a46bf6a2cc88de13fc1774aae88d5cb'
assert p['command']==['python3',str(B),'--prior-checkpoint',p['prior_checkpoint'],'--log',p['log'],'--time']+p['new_modules']
for key in ['log','receipt','stdoutstderr']:assert not Path(p[key]).exists(),key
assert sha(p['native_provenance'])==p['native_provenance_sha256']==old['native_provenance_sha256']
inv=load(p['native_provenance'])['native_artifact_sha256'];assert len(inv)==3705
for path,h in p['selected_compiler_runtime_sha256'].items():assert sha(path)==h==inv[path]
assert sha(p['python_executable']['path'])==p['python_executable']['sha256']
for key,value in p['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,key
template=Path(p['wrapper_template']);assert sha(template)==p['wrapper_template_sha256']=='435acd8a323c0f91586e17c0ada91aff6cc2cb1ab154129512f4cf0990ddf656'
expected=template.read_text().replace(S+'-firstcheck-proposal-v1.json',P.name).replace(sha(OP),sha(P))
insert="""def verify_retained():
 for name,row in p['retained_local_pairs'].items():
  assert name not in p['new_modules']
  assert sha(row['source_path'])==sha(row['build_source_path'])==row['source_sha256']
  assert sha(row['object_path'])==row['object_sha256']
verify_retained()
"""
expected=expected.replace("log=Path(p['log']);",insert+"log=Path(p['log']);")
expected=expected.replace("d['passed_modules']=","verify_retained();d['retained_local_pairs_verified']=p['retained_local_pairs']\nd['passed_modules']=")
H=L/(S+f"-firstcheck-v{p['attempt_number']}.py");assert H.read_text()==expected;ast.parse(expected)
report={'status':'bounded_proof_only_development_metadata_passed','proposal_sha256':sha(P),'wrapper_sha256':sha(H),'reviewer_sha256':sha(__file__),'source_binding_sha256':sha(SP),'attempt':p['attempt_number'],'source_hashes':{name:row['sha256'] for name,row in p['all_sources'].items()},'new_modules':p['new_modules'],'retained_pairs':p['retained_local_pairs'],'strict_builder_sha256':sha(B),'prior_checkpoint_sha256':sha(C),'prior_pairs':4424,'libraries':703,'transcription_pins':len(c['transcription_files']),'transitive_modules':1723,'proof_bodies_only_no_statement_definition_import_changes':True,'whole_wrapper_exact_pin_and_retention_derivative':True,'guards':p['guard_policy'],'unique_outputs_absent':True,'firstcheck_only':True,'no_compiler_proof_Git_parent_action':True}
out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
