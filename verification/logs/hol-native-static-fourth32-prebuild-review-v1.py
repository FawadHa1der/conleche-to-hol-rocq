"""Read-only fourth32 source/artifact/ABI/parent admission; no compilation or replay."""
from pathlib import Path
import argparse,ast,hashlib,json,subprocess,sys
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs';H=R/'.proof-native/hol-restoration-v1'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--skip-live-parent-readback',action='store_true');ap.add_argument('--output');a=ap.parse_args()
P=L/'hol-native-static-fourth32-build-proposal-v1.json';assert sha(P)=='bc68f2ccc97ecb9af274bc641b22d4e21d918688412cb41b42512580096b3168';p=load(P)
for f,h in p['pinned_files'].items():assert sha(f)==h,('changed pin',f)
assert sha(p['builder'])==p['builder_sha256']=='3482546d0aba351b30ae1bc0247c6cac2e7acae55b05488ac926a8f626496b23'
old=load(L/'hol-native-static-third32-build-proposal-v1.json');oldplan=load(L/'hol-native-static-third32-control-plan-v1.json');plan=load(p['control_plan']);assert sha(p['control_plan'])==p['control_plan_sha256']=='dbabe559ecf4f37bcf29d110a1b81a1c416ec9d15149a627b832d5dc21551b79'
assert Path(p['builder']).read_text()==Path(old['builder']).read_text().replace('hol-native-static-third32-build-proposal-v1.json','hol-native-static-fourth32-build-proposal-v1.json').replace('native_static_third32_controls_built_not_executed','native_static_fourth32_controls_built_not_executed')
func=lambda s:{x.name:ast.dump(x,include_attributes=False)for x in ast.parse(s).body if isinstance(x,ast.FunctionDef)}
assert func(Path(p['builder']).read_text())==func(Path(old['builder']).read_text())
assert p['limits']==old['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert p['compile_environment']==old['compile_environment']and p['preprocessor']==old['preprocessor']
for f,h in old['pinned_files'].items():assert p['pinned_files'][f]==h
S=Path(p['original_selection']);assert sha(S)==p['original_selection_sha256']=='91ed03e893c55fccb1fc45a1aa0df3557726051d03a98671ba3c43681b2c9515';sel=load(S)
A=Path(p['current_metadata_interface_review']);assert sha(A)==p['current_metadata_interface_review_sha256']=='86ff4b21f8feed85601f4a882ebd20444d395696433f64866e88498b91e1ec10';art=load(A)
r=subprocess.run([sys.executable,str(L/'hol-native-static-fourth32-artifact-review-v1.py')],capture_output=True,text=True,check=True,timeout=90);assert json.loads(r.stdout)==art
assert art['proof_units']==32 and art['original_artifacts']==96 and art['self_import_crc_comparisons']==14060 and art['new_interface_only_constraints']=={}
base=load(plan['old_checkpoint']);assert sha(plan['old_checkpoint'])==plan['old_checkpoint_sha256']=='7f772bfbb7a36ed9d49ff80787e34f54684e845ffc61bc0e6d18f6250159fd19'
assert base['new_parent_identity']==p['parent_identity']==plan['old_parent_identity']and p['parent_identity']['pid']==93467 and len(base['new_baseline_units'])==plan['old_baseline_units']==394
assert base['child_actual_exit_verified']and base['new_parent_retained']and base['guard_stop']is None and base['exception']is None and base['cleanup']==[]
assert sha(plan['root_endpoint_review'])==plan['root_endpoint_review_sha256']=='3d2bff6021c48c9c2055e2558cd1a0b7a1c00555363f5292260edcce9be462ce'
rr=load(plan['root_endpoint_review']);assert rr['new_parent_identity']==base['new_parent_identity']and rr['baseline_units']==394 and rr['ordered_closed_exports']==166 and rr['source_axioms']==3 and plan['root_save_commit']=='4fab402f'
wp=load(L/'hol-native-static-third32-warm-proposal-v1.json');assert base['proposal_sha256']==sha(L/'hol-native-static-third32-warm-proposal-v1.json')and base['new_baseline_units']==wp['expected_baseline_units']
forbidden=wp['new_parent_uninitialized_globals_for_future_admission'];assert p['forbidden_required_initialized_globals']==forbidden and len(forbidden)==11
assert plan['old_session_directory']==wp['new_session_directory']and plan['future_uninitialized_globals']==forbidden+['Native_static_fourth32_server']
assert plan['proof_units']==32 and plan['closed_exports']==171 and plan['new_baseline_units']==429 and plan['fresh_source_implementation_units']==0 and plan['unchanged_original_object_units']==32 and plan['direct_value_exports']==[]
for stem in ['admission','server']:
 expected=(L/f'hol-native-static-third32-{stem}-v1.ml').read_text().replace(oldplan['nonce'],plan['nonce']).replace(oldplan['request_directory'],plan['request_directory']).replace(oldplan['new_session_directory'],plan['new_session_directory']).replace('STATIC THIRD32','STATIC FOURTH32')
 if stem=='admission':expected=expected.replace('ppid <> 74134','ppid <> 93467')
 assert (L/f'hol-native-static-fourth32-{stem}-v1.ml').read_text()==expected
source=(L/'hol-native-static-third32-export-audit-v1.ml').read_text();prefix=source.split('let native_static_third32_exports =')[0];footer=source[source.index('let () =\n  let exports = native_static_third32_exports'):].replace('native_static_third32','native_static_fourth32').replace('STATIC THIRD32','STATIC FOURTH32').replace('166','171')
assert all(row['export_array']for row in sel['records']);arrays='let native_static_fourth32_exports = List.concat [\n'+''.join('  List.map (fun (name,th) -> ("'+row['unit']+'." ^ name,th)) '+row['unit']+'.'+row['export_array']+';\n'for row in sel['records'])+' ]\n'
assert (L/'hol-native-static-fourth32-export-audit-v1.ml').read_text()==prefix+arrays+footer
assert 'if hyp th <> [] || frees (concl th) <> [] then failwith'in footer
assert p['expected_interface_crcs']==art['all_expected_interface_crcs']
for name,h in old['expected_interface_crcs'].items():assert p['expected_interface_crcs'][name]==h
available=set(base['new_baseline_units'])-set(forbidden);assert not set(sel['topological_order']).intersection(base['new_baseline_units']);provider_order=[]
for row in sel['records']:
 needed=set(row['all_required_initialized_globals']);assert needed<=available and not needed.intersection(forbidden)
 provider_order.append(dict(unit=row['unit'],required_initialized_globals=sorted(needed)));available.add(row['unit'])
assert len(p['new_sources'])==3
for item,orig,stem in zip(p['new_sources'],old['new_sources'],['admission','export_audit','server']):
 cmd=[x.replace(old['build_directory'],p['build_directory']).replace('native_static_third32_'+stem,'native_static_fourth32_'+stem)for x in orig['command']];i=cmd.index('-I');cmd[i:i]=['-I',str(H/'static-fourth32-original-v1')]
 assert item['command']==cmd and '-cmi-file'not in cmd and '-pp'not in cmd and not item['uses_reviewed_original_camlp5']
 assert item['unit']=='Native_static_fourth32_'+stem and item['compiled_name']=='native_static_fourth32_'+stem+'.ml'
 assert item['source']==str(L/f"hol-native-static-fourth32-{stem.replace('_','-')}-v1.ml")and sha(item['source'])==item['source_sha256']and set(item['available_globals'])==available
for directory in [p['build_directory'],plan['request_directory'],plan['new_session_directory']]:assert not Path(directory).exists()
replay=load(L/'hol-native-static-fourth32-bound-replay-plan-v1.json');assert replay['required_build_proposal_sha256']==sha(P)and replay['actual_build_receipt']is None and replay['actual_control_outputs']is None and replay['runner']is None and replay['request_bytes']is None and replay['request_sha256']is None
assert replay['object_order']==['Native_static_fourth32_admission']+sel['topological_order']+['Native_static_fourth32_export_audit','Native_static_fourth32_server']
assert replay['expected_exports']==[row['unit']+'.'+e for row in sel['records']for e in row['exports']]and len(replay['expected_exports'])==171
assert replay['expected_baseline_units']==sorted(set(base['new_baseline_units'])|set(sel['topological_order'])|{item['unit']for item in p['new_sources']})and len(replay['expected_baseline_units'])==429
assert replay['required_original_log_markers']==[m for row in sel['records']for m in row['original_markers']]and len(replay['required_original_log_markers'])==171
idle=parents=None
if not a.skip_live_parent_readback:
 r=subprocess.run([sys.executable,str(L/'hol-native-static-third32-idle-v1.py'),'--checkpoint',plan['old_checkpoint'],'--checkpoint-sha256',plan['old_checkpoint_sha256']],capture_output=True,text=True,check=True,timeout=60);idle=json.loads(r.stdout);assert idle['new_parent']==plan['old_parent_identity']and idle['baseline_units']==394
 r=subprocess.run([sys.executable,str(L/'hol-native-static-third32-retained-parents-review-v1.py')],capture_output=True,text=True,check=True,timeout=120);parents=json.loads(r.stdout);assert parents==load(L/'hol-native-static-third32-retained-parents-review-v1.json')
result=dict(status='static_fourth32_control_build_metadata_verified_no_execution',proposal_sha256=sha(P),builder_sha256=sha(p['builder']),reviewer_sha256=sha(__file__),input_pins=len(p['pinned_files']),original_artifacts=96,self_import_crc_comparisons=14060,control_commands=3,controls_only=True,parent_identity=base['new_parent_identity'],old_baseline_units=394,future_proof_units=32,future_exports=171,future_objects=35,future_baseline_units=429,auditor_exact_arrays=32,auditor_direct_values=0,auditor_direct_hyp_and_frees=True,all_three_compiles_plain_ocaml=True,all_monitor_function_asts_unchanged=True,all_original_source_open_and_required_global_edges_retained=True,provider_order=provider_order,uninitialized_controllers=forbidden,limits=p['limits'],accepted_parent_idle=idle,all59_retained_parents=parents,live_parent_readback_skipped=a.skip_live_parent_readback,no_memory_observation_or_launch_in_this_static_review=True,conditional_replay_outputs_not_invented=True,no_compiler_proof_fifo_or_parent_action=True,scope=p['scope'])
s=json.dumps(result,indent=2)+'\n'
if a.output:
 out=Path(a.output);assert not out.exists();out.write_text(s)
print(s,end='')
