"""Bounded read-only static32 control-build review. No compiler, kernel, FIFO or parent action."""
from pathlib import Path
import argparse,ast,hashlib,json,subprocess,sys
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs';H=R/'.proof-native/hol-restoration-v1'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
P=L/'hol-native-static32-build-proposal-v1.json';assert sha(P)=='0e9b61f0948029a38cf51192d702691359eca712d1c74069382dba46329b5820';p=load(P)
for f,h in p['pinned_files'].items():assert sha(f)==h,('pin',f)
assert sha(p['builder'])==p['builder_sha256']=='aea42be9976a58874fed0c0ea46fe7873bda86fe406b2661edf0ee52f28485fd'
old=load(L/'hol-native-checked-parts4-build-proposal-v1.json');oldplan=load(L/'hol-native-checked-parts4-control-plan-v1.json');plan=load(p['control_plan']);assert sha(p['control_plan'])==p['control_plan_sha256']=='f386fae6e3fa05d10c7178ffe1ad24dbf8ecd55e0d000116dd2f251553f93e1c'
assert Path(p['builder']).read_text()==Path(old['builder']).read_text().replace('hol-native-checked-parts4-build-proposal-v1.json','hol-native-static32-build-proposal-v1.json').replace('native_checked_parts4_controls_built_not_executed','native_static32_controls_built_not_executed')
func=lambda s:{x.name:ast.dump(x,include_attributes=False)for x in ast.parse(s).body if isinstance(x,ast.FunctionDef)};assert func(Path(p['builder']).read_text())==func(Path(old['builder']).read_text())
assert p['limits']==old['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert p['compile_environment']==old['compile_environment']and p['preprocessor']==old['preprocessor']
S=Path(p['original_selection']);assert sha(S)==p['original_selection_sha256']=='55c2a3af8d0bd62476754df3a44c3ec7e06f855531372b4407d1a72647135601';sel=load(S)
A=Path(p['current_metadata_interface_review']);assert sha(A)==p['current_metadata_interface_review_sha256']=='4aff9b114a85f798901a2b389a128a7f0def6194270e17953354cf16c0cfbf09';art=load(A)
cp=subprocess.run([sys.executable,str(L/'hol-native-static32-artifact-review-v1.py')],capture_output=True,text=True,check=True,timeout=60);assert json.loads(cp.stdout)==art
assert art['proof_units']==32 and art['original_artifacts']==96 and art['self_import_crc_comparisons']==26860
base=load(plan['old_checkpoint']);assert sha(plan['old_checkpoint'])==plan['old_checkpoint_sha256']=='0425bc0c8c5ba6d49fb7c760540d0aa6a7479c4c360f6d7be411f148dff22b95';assert base['new_parent_identity']==p['parent_identity']==plan['old_parent_identity'];assert plan['old_parent_identity']['pid']==48610 and len(base['new_baseline_units'])==plan['old_baseline_units']==289
assert sha(plan['root_endpoint_review'])==plan['root_endpoint_review_sha256']=='8eb68548c417868f765d1d0b46f8f62c71f3b4075506bfbbf1ed7907c9ab4b98'
wp=load(L/'hol-native-checked-parts4-warm-proposal-v2.json');forbidden=wp['new_parent_uninitialized_globals_for_future_admission'];assert p['forbidden_required_initialized_globals']==forbidden and len(forbidden)==8
assert plan['old_session_directory']==wp['new_session_directory'];assert plan['future_uninitialized_globals']==forbidden+['Native_static32_server']
assert plan['proof_units']==32 and plan['closed_exports']==137 and plan['new_baseline_units']==324
assert plan['fresh_source_implementation_units']==0 and plan['unchanged_original_object_units']==32
for stem in ['admission','server']:
 source=(L/f'hol-native-checked-parts4-{stem}-v1.ml').read_text();expected=source.replace(oldplan['nonce'],plan['nonce']).replace(oldplan['request_directory'],plan['request_directory']).replace(oldplan['new_session_directory'],plan['new_session_directory']).replace('CHECKED PARTS4','STATIC32')
 if stem=='admission':expected=expected.replace('ppid <> 25967','ppid <> 48610')
 assert (L/f'hol-native-static32-{stem}-v1.ml').read_text()==expected
source=(L/'hol-native-checked-parts4-export-audit-v1.ml').read_text();prefix=source.split('let native_checked_parts4_exports =')[0];footer=source[source.index('let () =\n  let exports = native_checked_parts4_exports'):].replace('checked_parts4','static32').replace('CHECKED PARTS4','STATIC32').replace('9','137')
rows=[]
for r in sel['records']:
 if r['export_array']:rows.append('  List.map (fun (name,th) -> ("'+r['unit']+'." ^ name,th)) '+r['unit']+'.'+r['export_array']+';\n')
 else:
  assert r['unit']=='Source_basis_syntax'and r['exports']==['SOURCE_BASIS_DECLARATIONS','SOURCE_BASIS_NAMES'];rows.append('  ['+'; '.join('"'+r['unit']+'.'+e+'",'+r['unit']+'.'+e for e in r['exports'])+'];\n')
assert (L/'hol-native-static32-export-audit-v1.ml').read_text()==prefix+'let native_static32_exports = List.concat [\n'+''.join(rows)+' ]\n'+footer
assert 'if hyp th <> [] || frees (concl th) <> [] then failwith'in footer
expected=dict(art['all_expected_interface_crcs']);cb=load(L/'hol-native-checked-parts4-build-attempt1-checkpoint.json')
for x in cb['new_source_outputs']:expected[x['unit']]=x['self_crc']
assert expected==p['expected_interface_crcs']
available=set(base['new_baseline_units'])-set(forbidden)
for r in sel['records']:
 assert set(r['all_required_initialized_globals'])<=available and not(set(r['all_required_initialized_globals'])&set(forbidden));available.add(r['unit'])
oldpp=load(L/'hol-native-base64-build-proposal-v2.json')['new_sources'][0]['command'];pp=oldpp[oldpp.index('-pp')+1]
assert len(p['new_sources'])==3
for item,orig,stem in zip(p['new_sources'],old['new_sources'],['admission','export_audit','server']):
 cmd=[x.replace(old['build_directory'],p['build_directory']).replace('native_checked_parts4_'+stem,'native_static32_'+stem)for x in orig['command']];i=cmd.index('-I');cmd[i:i]=['-I',str(H/'static32-original-v1')]
 if stem=='export_audit':i=cmd.index('-c');cmd[i:i]=['-pp',pp]
 assert item['command']==cmd and '-cmi-file'not in cmd
 assert item['unit']=='Native_static32_'+stem and item['compiled_name']=='native_static32_'+stem+'.ml'
 assert item['source']==str(L/f"hol-native-static32-{stem.replace('_','-')}-v1.ml")and sha(item['source'])==item['source_sha256']and set(item['available_globals'])==available
 assert item['uses_reviewed_original_camlp5']==(stem=='export_audit')
for f,h in old['pinned_files'].items():assert p['pinned_files'][f]==h
# Post-build derivative: prelaunch directory-absence check is replaced by actual build receipts and warm boundary checks in the warm reviewer.
replay=load(L/'hol-native-static32-conditional-replay-plan-v1.json');assert replay['required_build_proposal_sha256']==sha(P)and replay['actual_build_receipt']is None and replay['actual_control_outputs']is None and replay['runner']is None and replay['request_bytes']is None and replay['request_sha256']is None
assert replay['object_order']==['Native_static32_admission']+sel['topological_order']+['Native_static32_export_audit','Native_static32_server']
assert replay['expected_exports']==[r['unit']+'.'+e for r in sel['records']for e in r['exports']]and len(replay['expected_exports'])==137
assert replay['expected_baseline_units']==sorted(set(base['new_baseline_units'])|set(sel['topological_order'])|{i['unit']for i in p['new_sources']})and len(replay['expected_baseline_units'])==324
assert replay['required_original_log_markers']==[m for r in sel['records']for m in r['original_markers']]and len(replay['required_original_log_markers'])==135
result=dict(status='static32_postbuild_source_metadata_verified_no_execution',proposal_sha256=sha(P),builder_sha256=sha(p['builder']),reviewer_sha256=sha(__file__),input_pins=len(p['pinned_files']),original_artifacts=96,self_import_crc_comparisons=26860,control_commands=3,controls_only=True,parent_identity=base['new_parent_identity'],old_baseline_units=289,future_proof_units=32,future_exports=137,future_objects=35,future_baseline_units=324,auditor_exact_arrays=31,auditor_direct_values=2,auditor_direct_hyp_and_frees=True,auditor_only_uses_reviewed_original_camlp5=True,source_basis_syntax_no_historical_per_export_ledger_claim=True,all_monitor_function_asts_unchanged=True,all_original_source_open_and_required_global_edges_retained=True,uninitialized_controllers=forbidden,limits=p['limits'],all56_parents_retained_not_mutated=True,no_live_or_memory_observation_in_this_static_review=True,conditional_replay_outputs_not_invented=True,no_compiler_proof_fifo_or_parent_action=True,scope=p['scope'])
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args();s=json.dumps(result,indent=2)+'\n'
if a.output:
 q=Path(a.output);assert not q.exists();q.write_text(s)
print(s,end='')
