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
P=L/(S+'-firstcheck-proposal-v6.json');assert sha(P)=='df2452a891f9b9078ba55b815d04d4f9603d992ddd31100bd953fd5c76a13c6b';p=load(P)
SP=Path(p['source_proposal']);assert sha(SP)==p['source_proposal_sha256']=='3d8d3be2b4b0c59491fd00a9a17161a9fea5de9b497c7300ec1f8ca243df56d9';sp=load(SP)
assert p['new_modules']==['SourceParallelStoredTaskEffects'] and sp['exact_source_order']==['SourceParallelWorkerTaskStore','SourceParallelStoredTaskEffects']
assert p['sources']=={name:sp['sources'][name]for name in p['new_modules']}
ar=sp['annotation_repair'];oldsp=load(ar['old_source_proposal']);oldtext=Path(ar['old_source']).read_text();newtext=Path(ar['new_source_snapshot']).read_text()
assert sha(ar['old_source_proposal'])==ar['old_source_proposal_sha256']=='952333212dd095720bf62a1fd9c4a91722bb5727cf7575da6565610e59d54306'
assert sha(ar['old_source'])==ar['old_source_sha256']=='c206eb5267a39254c92864bcbf6e9b0424378eff11336fa3ba7a196e24af4db9'
assert oldtext.count('Lemma pending_other table key origin reply target:')==1
assert newtext==oldtext.replace('Lemma pending_other table key origin reply target:','Lemma pending_other (table:Table) key origin reply target:')
assert Path(ar['new_source_snapshot']).read_text()==newtext and sha(ar['new_source_snapshot'])==ar['new_source_sha256']
assert Path(ar['exact_diff']).read_text()==''.join(difflib.unified_diff(oldtext.splitlines(True),newtext.splitlines(True),fromfile='v2/SourceParallelWorkerTaskStore.v',tofile='v3/SourceParallelWorkerTaskStore.v'))
assert sha(ar['exact_diff'])==ar['exact_diff_sha256']
assert sp['sources']['SourceParallelStoredTaskEffects']['theorem_statements']==oldsp['sources']['SourceParallelStoredTaskEffects']['theorem_statements']
assert sp['sources']['SourceParallelWorkerTaskStore']['theorem_statements']==[x.replace('pending_other table key','pending_other (table:Table) key')for x in oldsp['sources']['SourceParallelWorkerTaskStore']['theorem_statements']]
assert 'Definition Table:=nat->option Cell.'in oldtext and 'Definition put(table:Table)(key:nat)(value:Cell):Table:='in oldtext
assert re.findall(r'^(?:Lemma|Theorem) \w+[^:]*\btable\b[^:]*:',oldtext,re.M)==['Lemma put_same table key value:','Lemma put_other table key value other:','Lemma pending_other table key origin reply target:']
failure=load(ar['failure_receipt']);assert sha(ar['failure_receipt'])==ar['failure_receipt_sha256']=='8d748d233c7ecb77837c131183d4cda0767ad8abba72cc56ff1d0dea6f541406'
assert failure['helper_exit_code']==1 and failure['helper_exited_and_reaped'] and failure['passed_modules']==[]
assert failure['outputs']['SourceParallelWorkerTaskStore']=={'.v':ar['old_source_sha256']} and failure['outputs']['SourceParallelStoredTaskEffects']=={}
assert all('.vo'not in v for v in failure['outputs'].values())
pr=sp['publication_inference_repair'];assert sha(pr['old_source_proposal'])==pr['old_source_proposal_sha256']=='ddf7457b9790b6face94da2f7b658b1ec6900f149f2e86a152c85ee3b824f050'
assert sha(pr['old_source'])==pr['old_source_sha256']=='53242ce82a3fea8d6b40533d72355291bfbddfa5dfc72919ae285564f13ad47a'
prior=Path(pr['old_source']).read_text();current=sp['sources']['SourceParallelWorkerTaskStore']['source_text']
assert prior==newtext and prior.count(' - apply publish;exact At.')==1
assert current==prior.replace(' - apply publish;exact At.',' - eapply publish;exact At.')
assert Path(pr['new_source_snapshot']).read_text()==current and sha(pr['new_source_snapshot'])==pr['new_source_sha256']
assert Path(pr['diff']).read_text()==''.join(difflib.unified_diff(prior.splitlines(True),current.splitlines(True),fromfile='v3/SourceParallelWorkerTaskStore.v',tofile='v4/SourceParallelWorkerTaskStore.v'))
assert sha(pr['diff'])==pr['diff_sha256']
previous=load(pr['old_source_proposal']);assert sp['sources']['SourceParallelWorkerTaskStore']['theorem_statements']==previous['sources']['SourceParallelWorkerTaskStore']['theorem_statements']
assert sp['sources']['SourceParallelStoredTaskEffects']['theorem_statements']==previous['sources']['SourceParallelStoredTaskEffects']['theorem_statements']
failure2=load(pr['failure_receipt']);assert sha(pr['failure_receipt'])==pr['failure_receipt_sha256']=='d320d88c388a934415a3937d264524274f7b827fa20d7b5097b6ce7ce324a1b1'
assert failure2['helper_exit_code']==1 and failure2['helper_exited_and_reaped'] and failure2['passed_modules']==[]
assert failure2['outputs']['SourceParallelWorkerTaskStore']=={'.v':pr['old_source_sha256']} and failure2['outputs']['SourceParallelStoredTaskEffects']=={}
ir=sp['direct_import_repair'];assert sha(ir['old_source_proposal'])==ir['old_source_proposal_sha256']=='22dcb4b072c606b382bdc025137b94f5b409bb2e42b5aed4339f48591cc85dac'
oldpacket=load(ir['old_source_proposal']);old_effects=Path(ir['old_effects_source']).read_text();new_effects=Path(ir['new_snapshot']).read_text()
assert sha(ir['old_effects_source'])==ir['old_effects_sha256']=='da5b56924eace8ff15672b08ce33bb044bd976134582682a224ce06ea48320ec'
assert old_effects.count(ir['before_line'])==1 and ir['inserted_line']not in old_effects
assert new_effects==old_effects.replace(ir['before_line'],ir['inserted_line']+ir['before_line'])
assert Path(ir['new_snapshot']).read_text()==new_effects and sha(ir['new_snapshot'])==ir['new_source_sha256']
assert Path(ir['diff']).read_text()==''.join(difflib.unified_diff(old_effects.splitlines(True),new_effects.splitlines(True),fromfile='attempt3/SourceParallelStoredTaskEffects.v',tofile='attempt4/SourceParallelStoredTaskEffects.v'))
assert sha(ir['diff'])==ir['diff_sha256']
assert sp['sources']['SourceParallelStoredTaskEffects']['theorem_statements']==oldpacket['sources']['SourceParallelStoredTaskEffects']['theorem_statements']
assert sp['sources']['SourceParallelWorkerTaskStore']['source_text']==oldpacket['sources']['SourceParallelWorkerTaskStore']['source_text']
assert p['retained_local_firstcheck_pairs']=={'SourceParallelWorkerTaskStore':ir['local_firstcheck_pair']}
failure3=load(ir['local_firstcheck_receipt']);assert sha(ir['local_firstcheck_receipt'])==ir['local_firstcheck_receipt_sha256']=='4e10213eb22ea7d1c6dbdf7d12794a7fff98222c125aa3e1e1cb93a219d9700a'
assert failure3['helper_exit_code']==1 and failure3['helper_exited_and_reaped'] and failure3['passed_modules']==['SourceParallelWorkerTaskStore']
assert failure3['outputs']['SourceParallelWorkerTaskStore']=={'.v':ir['local_firstcheck_pair']['source_sha256'],'.vo':ir['local_firstcheck_pair']['object_sha256']}
assert failure3['outputs']['SourceParallelStoredTaskEffects']=={'.v':ir['old_effects_sha256']}
for name,pair in p['retained_local_firstcheck_pairs'].items():
 assert name not in p['new_modules'] and sha(R/'rocq'/(name+'.v'))==pair['source_sha256']
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:
  assert sha(N/'build'/(name+ext))==sha(Path(ir['retained_copy_directory'])/(name+ext))==pair[key]
assert p['local_input_not_kernel_accepted'] and ir['retained_pair_has_no_independent_kernel_acceptance']
sr=sp['stable_wait_repair'];assert sha(sr['old_source_proposal'])==sr['old_source_proposal_sha256']=='8faf49c7e98c3e14a7e7af8dc96e1ccbc8de1a3f1d6b7d3a7a732f3ebad230fa'
assert sha(sr['old_source_snapshot'])==sr['old_source_sha256']=='beee4b933d5d8b7d6362c36c0c89c1bcf764a0a332f0ff64ec4deda3ccdfb007'
prior_effects=Path(sr['old_source_snapshot']).read_text();current_effects=Path(sr['new_source_snapshot']).read_text()
assert prior_effects==new_effects and prior_effects.count(' exists rest;split;assumption.')==1
assert current_effects==prior_effects.replace(' exists rest;split;assumption.',' exists rest;split;[reflexivity|exact Tail].')
assert Path(sr['new_source_snapshot']).read_text()==current_effects and sha(sr['new_source_snapshot'])==sr['new_source_sha256']
assert Path(sr['diff']).read_text()==''.join(difflib.unified_diff(prior_effects.splitlines(True),current_effects.splitlines(True),fromfile='attempt4/SourceParallelStoredTaskEffects.v',tofile='attempt5/SourceParallelStoredTaskEffects.v'))
assert sha(sr['diff'])==sr['diff_sha256']
prior_packet=load(sr['old_source_proposal']);assert sp['sources']['SourceParallelStoredTaskEffects']['theorem_statements']==prior_packet['sources']['SourceParallelStoredTaskEffects']['theorem_statements']
assert sp['sources']['SourceParallelWorkerTaskStore']==prior_packet['sources']['SourceParallelWorkerTaskStore']
failure4=load(sr['failure_receipt']);assert sha(sr['failure_receipt'])==sr['failure_receipt_sha256']=='c59d297387fba6b487f0e22e429c9fccaf027e00d56d714a7fef11401cbe5409'
assert failure4['helper_exit_code']==1 and failure4['helper_exited_and_reaped'] and failure4['passed_modules']==[]
assert failure4['outputs']=={'SourceParallelStoredTaskEffects':{'.v':sr['old_source_sha256']}}
ss=sp['string_scope_repair'];assert sha(ss['old_source_proposal'])==ss['old_source_proposal_sha256']=='a7dc67f2ae69bfcdd061e8c15c0f73f9d2d1b717234d0c02f497e80e25fc4791'
assert sha(ss['old_source_snapshot'])==ss['old_source_sha256']=='0324787b381c22924c6d58a4c4f4454167d0d0ddbbd7705add11d8d314e20c86'
prior_string=Path(ss['old_source_snapshot']).read_text();current_string=sp['sources']['SourceParallelStoredTaskEffects']['source_text']
assert prior_string==current_effects and prior_string.count('From Stdlib Require Import Lists.List.\n')==1
assert 'From Stdlib Require Import Strings.String.'not in prior_string
assert current_string==prior_string.replace('From Stdlib Require Import Lists.List.\n','From Stdlib Require Import Lists.List.\nFrom Stdlib Require Import Strings.String.\n')
assert Path(ss['new_source_snapshot']).read_text()==current_string and sha(ss['new_source_snapshot'])==ss['new_source_sha256']
assert Path(ss['diff']).read_text()==''.join(difflib.unified_diff(prior_string.splitlines(True),current_string.splitlines(True),fromfile='attempt5/SourceParallelStoredTaskEffects.v',tofile='attempt6/SourceParallelStoredTaskEffects.v'))
assert sha(ss['diff'])==ss['diff_sha256']
prior_string_packet=load(ss['old_source_proposal']);assert sp['sources']['SourceParallelStoredTaskEffects']['theorem_statements']==prior_string_packet['sources']['SourceParallelStoredTaskEffects']['theorem_statements']
assert sp['sources']['SourceParallelWorkerTaskStore']==prior_string_packet['sources']['SourceParallelWorkerTaskStore']
failure5=load(ss['failure_receipt']);assert sha(ss['failure_receipt'])==ss['failure_receipt_sha256']=='acd51605f5d5c0afb4cb7007a76b3bee84700dabc22f6287f99b3686991872ef'
assert failure5['helper_exit_code']==1 and failure5['helper_exited_and_reaped'] and failure5['passed_modules']==[]
assert failure5['outputs']=={'SourceParallelStoredTaskEffects':{'.v':ss['old_source_sha256']}}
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
string_providers=[path for path in c['installed_library_inventory']if path.endswith('/Strings/String.vo')];assert len(string_providers)==1
assert 'From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.'in(R/'rocq/SourceParallelTaskReport.v').read_text()
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name);path=R/'rocq'/(name+'.v');assert sha(path)==sp['transitive_source_closure']['source_sha256'][name]
 if name not in p['new_modules']and name not in p['retained_local_firstcheck_pairs']:assert sha(path)==c['objects'][name]['source_sha256']
 if name in p['retained_local_firstcheck_pairs']:assert sha(path)==p['retained_local_firstcheck_pairs'][name]['source_sha256']
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',path.read_text()):
  for dep in block.split():visit(dep)
for name,row in p['sources'].items():
 assert sha(row['path'])==row['sha256']and Path(row['path']).read_text()==row['source_text']
 assert name not in c['objects'] and not(N/'build'/(name+'.vo')).exists()
 imports=sum([b.split()for b in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',row['source_text'])],[])
 assert imports==row['direct_local_imports']==p['direct_local_imports'][name]
 assert all(dep in c['objects']or dep in p['retained_local_firstcheck_pairs']or dep in p['new_modules'][:p['new_modules'].index(name)]for dep in imports)
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit)\b',re.sub(r'\(\*.*?\*\)','',row['source_text'],flags=re.S));visit(name)
assert len(seen)==p['transitive_source_modules']==1618 and len(seen-set(p['new_modules'])-set(p['retained_local_firstcheck_pairs']))==p['old_provider_modules']==1616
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
local_extra="def verify_local_firstcheck_inputs():\n for name,pair in p['retained_local_firstcheck_pairs'].items():\n  assert name not in p['new_modules']\n  assert sha(R/'rocq'/(name+'.v'))==pair['source_sha256']\n  for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(W/'.proof-native/build'/(name+ext))==pair[key]\nverify_local_firstcheck_inputs()\n"
expected=expected.replace("for name,row in p['sources'].items():\n",local_extra+"for name,row in p['sources'].items():\n")
expected=expected.replace("d['helper_exit_code']=child.returncode;","verify_local_firstcheck_inputs()\n"+"d['helper_exit_code']=child.returncode;")
H=L/(S+'-firstcheck-v6.py');assert H.read_text()==expected;ast.parse(expected)
assert 'if percent<20:'in expected and 'prelaunch_free_floor_kib=None'in expected and 'if free<'not in expected
assert p['firstcheck_only']and p['independent_kernel_audit_required_before_acceptance']and p['no_rebuild_of_prior_objects']and p['no_automatic_retry']and p['full_port_complete']is False
result={'status':'v7_string_scope_import_one_target_attempt6_metadata_read_only_passed_no_compiler','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'source_plan_sha256':sha(SP),'root_source_review_sha256':sha(p['root_source_review']),'strict_builder_sha256':sha(B),'prior_checkpoint_sha256':sha(C),'prior_source_object_pairs':4420,'copied_library_objects':703,'prior_transcription_pins':len(c['transcription_files']),'selected_compiler_runtime_artifacts':4,'native_provenance_inventory':3705,'new_sources':{name:row['sha256']for name,row in p['sources'].items()},'transitive_source_modules':1618,'old_provider_source_modules':1616,'missing_providers':[],'v1_fidelity_failure_and_exact_sources_preserved':True,'stored_noMark_restriction_reviewed':True,'prior_table_annotation_retained':True,'prior_exact_publish_tactic_delta_retained':True,'prior_singleton_import_effects_delta_retained':True,'prior_exact_stable_wait_tactic_repair_retained':True,'exact_singleton_string_import_all_other_bytes_unchanged':True,'string_provider_in_accepted_library_inventory':string_providers[0],'attempt5_ordinary_failure_preserved':True,'all_effects_statements_and_store_bytes_unchanged':True,'attempt4_ordinary_failure_preserved':True,'reused_local_firstcheck_inputs':p['retained_local_firstcheck_pairs'],'local_pair_not_kernel_accepted':True,'no_rebuild_of_passed_store':True,'all_theorem_statements_unchanged_from_attempt2':True,'attempt2_ordinary_failure_preserved':True,'attempt1_ordinary_failure_and_all_evidence_preserved':True,'owner_assignment_remains_abstract':True,'inherited_relevant_environment_unchanged':True,'exact_wrapper_derivative_input_gates_only':True,'unique_attempt6_outputs_and_target_vo_absent':True,'guards':p['guard_policy'],'firstcheck_only':True,'independent_kernel_required':True,'full_port_complete':False,'no_compiler_proof_process_Docker_parent_or_Git_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
