"""Read-only firstcheck admission; no compiler, version command, process, Git, Docker or HOL action."""
from pathlib import Path
import argparse,ast,hashlib,json,os,re,difflib
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-worker-task-storage'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-firstcheck-proposal-v1.json');assert sha(P)=='b44e03d6dc5230b758962b39b87f2f2149fee89417fc66c407c052aebcc7f876';p=load(P)
SP=Path(p['source_proposal']);assert sha(SP)==p['source_proposal_sha256']=='952333212dd095720bf62a1fd9c4a91722bb5727cf7575da6565610e59d54306';sp=load(SP)
assert p['sources']==sp['sources'] and p['new_modules']==sp['exact_source_order']==['SourceParallelWorkerTaskStore','SourceParallelStoredTaskEffects']
for path,h in p['preserved_evidence'].items():assert sha(path)==h,path
assert sha(p['independent_source_review'])==p['independent_source_review_sha256']==sha(p['root_source_review'])==p['root_source_review_sha256']=='51ef1db302e23c4a5a626478931eeed3b2842df9220670d58d700d06d288d4cd'
assert load(p['root_source_review'])['installed_requires_noMark_true'] and load(p['root_source_review'])['return_and_lost_allow_both_flags']
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']=='0f44f34692cc89b8e5a511a2f5aee2fef3fe044c9ae320affb01fc36e6935c0c';c=load(C)
assert c['module_count']==len(c['objects'])==p['prior_modules']==4420 and c['assumption_categories']==p['prior_assumption_categories']=='all four empty'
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
 seen.add(name);path=R/'rocq'/(name+'.v');assert sha(path)==sp['transitive_source_closure']['source_sha256'][name]
 if name not in p['new_modules']:assert sha(path)==c['objects'][name]['source_sha256']
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',path.read_text()):
  for dep in block.split():visit(dep)
for name,row in p['sources'].items():
 assert sha(row['path'])==row['sha256']and Path(row['path']).read_text()==row['source_text']
 assert name not in c['objects'] and not(N/'build'/(name+'.vo')).exists()
 imports=sum([b.split()for b in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',row['source_text'])],[])
 assert imports==row['direct_local_imports']==p['direct_local_imports'][name]
 assert all(dep in c['objects']or dep in p['new_modules'][:p['new_modules'].index(name)]for dep in imports)
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit)\b',re.sub(r'\(\*.*?\*\)','',row['source_text'],flags=re.S));visit(name)
assert len(seen)==p['transitive_source_modules']==1618 and len(seen-set(p['new_modules']))==p['old_provider_modules']==1616
assert seen==set(sp['transitive_source_closure']['source_sha256'])and not p['missing_original_provider_modules']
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
# Exact former wrapper plus renamed proposal/baseline pins and additional input-only gates.
old=Path(p['prior_wrapper']);assert sha(old)==p['prior_wrapper_sha256']=='30d5ab8562522905b2018d4d0d48ac247632aff68d7dea7875764174dc4f3c59'
expected=old.read_text().replace('rocq-parallel-install-spawn-prefix-firstcheck-proposal-v3.json',P.name).replace('eba025fd17f0c97fcb4cfcb62ca6232edb8a7acfab81591738aa1c8f051b086b',sha(P)).replace('b718a160f357edcee84e03e0bc3f3c0427d4984d1950b8839693347fb828b8cd',sha(C))
extra="""assert sha(sys.executable)==p['python_executable']['sha256']
for path,digest in p['preserved_evidence'].items():assert sha(path)==digest,path
for path,digest in p['selected_compiler_runtime_sha256'].items():assert sha(path)==digest,path
assert sha(p['native_provenance'])==p['native_provenance_sha256']
import os
for key,value in p['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,key
"""
expected=expected.replace("for name,row in p['sources'].items():\n",extra+"for name,row in p['sources'].items():\n")
H=L/(S+'-firstcheck-v1.py');assert H.read_text()==expected;ast.parse(expected)
assert 'if percent<20:'in expected and 'prelaunch_free_floor_kib=None'in expected and 'if free<'not in expected
assert p['firstcheck_only']and p['independent_kernel_audit_required_before_acceptance']and p['no_rebuild_of_prior_objects']and p['no_automatic_retry']and p['full_port_complete']is False
result={'status':'two_v2_task_storage_firstchecks_metadata_read_only_passed_no_compiler','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'source_plan_sha256':sha(SP),'root_source_review_sha256':sha(p['root_source_review']),'strict_builder_sha256':sha(B),'prior_checkpoint_sha256':sha(C),'prior_source_object_pairs':4420,'copied_library_objects':703,'prior_transcription_pins':len(c['transcription_files']),'selected_compiler_runtime_artifacts':4,'native_provenance_inventory':3705,'new_sources':{name:row['sha256']for name,row in p['sources'].items()},'transitive_source_modules':1618,'old_provider_source_modules':1616,'missing_providers':[],'v1_fidelity_failure_and_exact_sources_preserved':True,'stored_noMark_restriction_reviewed':True,'owner_assignment_remains_abstract':True,'inherited_relevant_environment_unchanged':True,'exact_wrapper_derivative_input_gates_only':True,'unique_attempt1_outputs_and_new_vo_absent':True,'guards':p['guard_policy'],'firstcheck_only':True,'independent_kernel_required':True,'full_port_complete':False,'no_compiler_proof_process_Docker_parent_or_Git_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
