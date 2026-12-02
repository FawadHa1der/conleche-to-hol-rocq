"""Read-only admission of next32 controls at the exact accepted static32 endpoint.
No compiler, theorem initializer, FIFO, signal or parent command is executed.
"""
from pathlib import Path
import argparse,ast,hashlib,json,subprocess,sys
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs';H=R/'.proof-native/hol-restoration-v1'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--skip-live-parent-readback',action='store_true');ap.add_argument('--output');args=ap.parse_args()
P=L/'hol-native-static-next32-build-proposal-v1.json';assert sha(P)=='5558b0640b69d3ee704fe1f6a2b2f5809120fc4f5b5eb7ebdedbdd7a3b3af2f1';p=load(P)
for path,h in p['pinned_files'].items():assert sha(path)==h,('pin',path)
assert sha(p['builder'])==p['builder_sha256']=='5702f720161656d72cd4e801acefd8853f3a8a4321f69f167c2651573c9ccf3d'
old=load(L/'hol-native-static32-build-proposal-v1.json');oldplan=load(L/'hol-native-static32-control-plan-v1.json');plan=load(p['control_plan']);assert sha(p['control_plan'])==p['control_plan_sha256']=='b0249787518e888eabd9779f6d69bb554b1137e03cc4a32ad3b2e87bd2b5cbe4'
assert Path(p['builder']).read_text()==Path(old['builder']).read_text().replace('hol-native-static32-build-proposal-v1.json','hol-native-static-next32-build-proposal-v1.json').replace('native_static32_controls_built_not_executed','native_static_next32_controls_built_not_executed')
func=lambda s:{x.name:ast.dump(x,include_attributes=False)for x in ast.parse(s).body if isinstance(x,ast.FunctionDef)};assert func(Path(p['builder']).read_text())==func(Path(old['builder']).read_text())
assert p['limits']==old['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert p['compile_environment']==old['compile_environment']and p['preprocessor']==old['preprocessor']
for f,h in old['pinned_files'].items():assert p['pinned_files'][f]==h
S=Path(p['original_selection']);assert sha(S)==p['original_selection_sha256']=='7fbec6d5dbab3b1e4f2c905b41f965ddba4c91db3d30820ce2bd1675ec1c8da4';sel=load(S)
A=Path(p['current_metadata_interface_review']);assert sha(A)==p['current_metadata_interface_review_sha256']=='c2288e25621b20e2944179d0ec77b2083cf2b3b515aa0b3577b7b1d6a81f8c46';art=load(A)
r=subprocess.run([sys.executable,str(L/'hol-native-static-next32-artifact-review-v1.py')],capture_output=True,text=True,check=True,timeout=90);assert json.loads(r.stdout)==art
assert art['proof_units']==32 and art['original_artifacts']==96 and art['self_import_crc_comparisons']==33430 and art['new_interface_only_constraints']=={}
base=load(plan['old_checkpoint']);assert sha(plan['old_checkpoint'])==plan['old_checkpoint_sha256']=='943659953099847df9351326fae33e1621436f9d36dc79c0772b508126b2f94e';assert base['new_parent_identity']==p['parent_identity']==plan['old_parent_identity'];assert plan['old_parent_identity']['pid']==56530 and len(base['new_baseline_units'])==plan['old_baseline_units']==324
assert base['status']=='native_static32_warm_ready_pending_independent_review'and base['child_actual_exit_verified']and base['new_parent_retained']and base['guard_stop']is None and base['exception']is None and base['cleanup']==[]
rr=load(plan['root_endpoint_review']);assert sha(plan['root_endpoint_review'])==plan['root_endpoint_review_sha256']=='5f8584559e73f7201771843f9351e545970b2a4caa67758658d14f19529b9646';assert rr['new_parent_identity']==base['new_parent_identity']and rr['baseline_units']==324 and rr['ordered_closed_exports']==137 and rr['source_axioms']==3 and plan['root_save_commit']=='8b0e70e3'
wp=load(L/'hol-native-static32-warm-proposal-v1.json');assert base['proposal_sha256']==sha(L/'hol-native-static32-warm-proposal-v1.json')and base['new_baseline_units']==wp['expected_baseline_units']
forbidden=wp['new_parent_uninitialized_globals_for_future_admission'];assert p['forbidden_required_initialized_globals']==forbidden and len(forbidden)==9
assert plan['old_session_directory']==wp['new_session_directory']and plan['future_uninitialized_globals']==forbidden+['Native_static_next32_server']
assert plan['proof_units']==32 and plan['closed_exports']==134 and plan['new_baseline_units']==359 and plan['fresh_source_implementation_units']==0 and plan['unchanged_original_object_units']==32 and plan['direct_value_exports']==[]
conditional=load(plan['conditional_template']);assert sha(plan['conditional_template'])==plan['conditional_template_sha256']=='56a805ff8808580fbaeabb3b18dbe20204d9c4478ff8d84ab187a8a2c2602923'
for f,h in conditional['pinned_files'].items():assert sha(f)==h
r=subprocess.run([sys.executable,str(L/'hol-native-static-next32-conditional-controls-review-v1.py')],capture_output=True,text=True,check=True,timeout=30);assert json.loads(r.stdout)==load(L/'hol-native-static-next32-conditional-controls-review-v1.json')
substitutions={conditional['unbound_tokens']['parent_pid']:'56530',conditional['unbound_tokens']['nonce']:plan['nonce'],conditional['unbound_tokens']['request_directory']:plan['request_directory'],conditional['unbound_tokens']['new_session_directory']:plan['new_session_directory']};assert substitutions==plan['template_substitutions']
for stem in ['admission','server']:
 expected=(L/f'hol-native-static-next32-{stem}-v1.ml.in').read_text()
 for key,value in substitutions.items():expected=expected.replace(key,value)
 assert '@@'not in expected and (L/f'hol-native-static-next32-{stem}-v1.ml').read_text()==expected
source=(L/'hol-native-static32-export-audit-v1.ml').read_text();prefix=source.split('let native_static32_exports =')[0];footer=source[source.index('let () =\n  let exports = native_static32_exports'):].replace('native_static32','native_static_next32').replace('STATIC32','STATIC NEXT32').replace('137','134')
assert all(r['export_array']for r in sel['records']);arrays='let native_static_next32_exports = List.concat [\n'+''.join('  List.map (fun (name,th) -> ("'+r['unit']+'." ^ name,th)) '+r['unit']+'.'+r['export_array']+';\n'for r in sel['records'])+' ]\n'
assert (L/'hol-native-static-next32-export-audit-v1.ml').read_text()==prefix+arrays+footer
assert 'if hyp th <> [] || frees (concl th) <> [] then failwith'in footer
expected=dict(old['expected_interface_crcs'])
for name,h in art['all_expected_interface_crcs'].items():
 if name in expected:assert expected[name]==h
 expected[name]=h
cb=load(L/'hol-native-static32-build-attempt1-checkpoint.json');assert sha(L/'hol-native-static32-build-attempt1-checkpoint.json')=='55b04f2d5270595fbf4326e5b11c2d4c7a1471887269a8a620384db11c872ec6'
for x in cb['new_source_outputs']:
 for key in ['cmo','cmi']:assert sha(x[key])==x[key+'_sha256']
 expected[x['unit']]=x['self_crc']
assert expected==p['expected_interface_crcs']
available=set(base['new_baseline_units'])-set(forbidden);assert not(set(sel['topological_order'])&set(base['new_baseline_units']))
provider_order=[]
for row in sel['records']:
 required=set(row['all_required_initialized_globals']);assert required<=available and not(required&set(forbidden));provider_order.append(dict(unit=row['unit'],required_initialized_globals=sorted(required)));available.add(row['unit'])
assert len(p['new_sources'])==3
for item,orig,stem in zip(p['new_sources'],old['new_sources'],['admission','export_audit','server']):
 cmd=[x.replace(old['build_directory'],p['build_directory']).replace('native_static32_'+stem,'native_static_next32_'+stem)for x in orig['command']];pos=cmd.index('-I');cmd[pos:pos]=['-I',str(H/'static-next32-original-v1')]
 if stem=='export_audit':pos=cmd.index('-pp');del cmd[pos:pos+2]
 assert item['command']==cmd and '-cmi-file'not in cmd and '-pp'not in cmd and not item['uses_reviewed_original_camlp5']
 assert item['unit']=='Native_static_next32_'+stem and item['compiled_name']=='native_static_next32_'+stem+'.ml'
 assert item['source']==str(L/f"hol-native-static-next32-{stem.replace('_','-')}-v1.ml")and sha(item['source'])==item['source_sha256']and set(item['available_globals'])==available
for directory in [p['build_directory'],plan['request_directory'],plan['new_session_directory']]:assert not Path(directory).exists()
replay=load(L/'hol-native-static-next32-bound-replay-plan-v1.json');assert replay['required_build_proposal_sha256']==sha(P)and replay['actual_build_receipt']is None and replay['actual_control_outputs']is None and replay['runner']is None and replay['request_bytes']is None and replay['request_sha256']is None
assert replay['object_order']==['Native_static_next32_admission']+sel['topological_order']+['Native_static_next32_export_audit','Native_static_next32_server']
assert replay['expected_exports']==[r['unit']+'.'+e for r in sel['records']for e in r['exports']]and len(replay['expected_exports'])==134
assert replay['expected_baseline_units']==sorted(set(base['new_baseline_units'])|set(sel['topological_order'])|{i['unit']for i in p['new_sources']})and len(replay['expected_baseline_units'])==359
assert replay['required_original_log_markers']==[m for r in sel['records']for m in r['original_markers']]and len(replay['required_original_log_markers'])==134
idle=parents=None
if not args.skip_live_parent_readback:
 r=subprocess.run([sys.executable,str(L/'hol-native-static32-idle-v1.py'),'--checkpoint',plan['old_checkpoint'],'--checkpoint-sha256',plan['old_checkpoint_sha256']],capture_output=True,text=True,check=True,timeout=60);idle=json.loads(r.stdout);assert idle['new_parent']==plan['old_parent_identity']and idle['baseline_units']==324
 r=subprocess.run([sys.executable,str(L/'hol-native-static32-retained-parents-review-v1.py')],capture_output=True,text=True,check=True,timeout=120);parents=json.loads(r.stdout);assert parents==load(L/'hol-native-static32-retained-parents-review-v1.json')
result=dict(status='static_next32_control_build_metadata_verified_no_execution',proposal_sha256=sha(P),builder_sha256=sha(p['builder']),reviewer_sha256=sha(__file__),input_pins=len(p['pinned_files']),original_artifacts=96,self_import_crc_comparisons=33430,control_commands=3,controls_only=True,parent_identity=base['new_parent_identity'],old_baseline_units=324,future_proof_units=32,future_exports=134,future_objects=35,future_baseline_units=359,auditor_exact_arrays=32,auditor_direct_values=0,auditor_direct_hyp_and_frees=True,all_three_compiles_plain_ocaml=True,all_monitor_function_asts_unchanged=True,all_original_source_open_and_required_global_edges_retained=True,provider_order=provider_order,uninitialized_controllers=forbidden,limits=p['limits'],accepted_parent_idle=idle,all57_retained_parents=parents,live_parent_readback_skipped=args.skip_live_parent_readback,no_memory_observation_or_launch_in_this_static_review=True,conditional_replay_outputs_not_invented=True,no_compiler_proof_fifo_or_parent_action=True,scope=p['scope'])
s=json.dumps(result,indent=2)+'\n'
if args.output:
 q=Path(args.output);assert not q.exists();q.write_text(s)
print(s,end='')
