"""Read-only exact checked-parts4 control-build review. No compiler, proof, FIFO, or parent operation."""
from pathlib import Path
import argparse,ast,hashlib,json,subprocess,sys
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args()
P=L/'hol-native-checked-parts4-build-proposal-v1.json';assert sha(P)=='92b63878560c1b18479ae9e4a92dbf6beedd99152848bbebde871f3b9cb2929d';p=load(P)
for f,h in p['pinned_files'].items():assert sha(f)==h,('input',f)
assert sha(p['builder'])==p['builder_sha256']=='8ae655291f42526244ea2768e6f4a5948af5434e5b02f1aeb4074a278c18b730'
S=Path(p['original_selection']);assert sha(S)==p['original_selection_sha256']=='08c58752dadb868e3de4f8f4478ad638268d713245ae448a275934f785c3d095';sel=load(S)
verified=subprocess.check_output([sys.executable,str(L/'hol-native-checked-parts4-selection-review-v1.py')],text=True,timeout=60);assert json.loads(verified)==sel
old=load(L/'hol-native-checked-parts56-build-proposal-v1.json');oldplan=load(L/'hol-native-checked-parts56-control-plan-v1.json');plan=load(p['control_plan']);assert sha(p['control_plan'])==p['control_plan_sha256']
newhelper=Path(p['builder']).read_text();oldhelper=Path(old['builder']).read_text();assert newhelper==oldhelper.replace('hol-native-checked-parts56-build-proposal-v1.json','hol-native-checked-parts4-build-proposal-v1.json').replace('native_checked_parts56_controls_built_not_executed','native_checked_parts4_controls_built_not_executed')
func=lambda s:{x.name:ast.dump(x,include_attributes=False)for x in ast.parse(s).body if isinstance(x,ast.FunctionDef)};assert func(newhelper)==func(oldhelper)
assert p['limits']==old['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert p['compile_environment']==old['compile_environment']and p['preprocessor']==old['preprocessor']
assert p['expected_interface_crcs']==sel['all_expected_interface_crcs'];assert p['forbidden_required_initialized_globals']==sel['uninitialized_controllers']==oldplan['future_uninitialized_globals']
base=load(sel['native_parent_receipt']);assert sha(sel['native_parent_receipt'])==sel['native_parent_receipt_sha256'];assert p['parent_identity']==plan['old_parent_identity']==base['new_parent_identity']
assert plan['old_checkpoint']==sel['native_parent_receipt']and plan['old_checkpoint_sha256']==sel['native_parent_receipt_sha256'];assert plan['old_session_directory']==str(R/'.proof-native/hol-restoration-v1/checked-parts56-session-v1');assert plan['future_uninitialized_globals']==sel['uninitialized_controllers']+['Native_checked_parts4_server']
assert plan['proof_units']==4 and plan['closed_exports']==9 and plan['new_baseline_units']==len(base['new_baseline_units'])+4+3==289
assert plan['fresh_source_implementation_units']==3 and plan['unchanged_original_object_units']==1
for stem in ['admission','server']:
 original=(L/f'hol-native-checked-parts56-{stem}-v1.ml').read_text();expected=original.replace(oldplan['nonce'],plan['nonce']).replace(oldplan['request_directory'],plan['request_directory']).replace(oldplan['new_session_directory'],plan['new_session_directory']).replace('CHECKED PARTS56','CHECKED PARTS4')
 if stem=='admission':expected=expected.replace('ppid <> 87910','ppid <> 25967')
 assert (L/f'hol-native-checked-parts4-{stem}-v1.ml').read_text()==expected
oldsource=(L/'hol-native-checked-parts56-export-audit-v1.ml').read_text();prefix=oldsource.split('let native_checked_parts56_exports =')[0];footer=oldsource[oldsource.index('let () =\n  let exports = native_checked_parts56_exports'):].replace('checked_parts56','checked_parts4').replace('CHECKED PARTS56','CHECKED PARTS4').replace('250','9')
array='let native_checked_parts4_exports = List.concat [\n'+''.join('  List.map (fun (name,th) -> ("'+r['unit']+'." ^ name,th)) '+r['unit']+'.'+r['export_array']+';\n'for r in sel['records'])+' ]\n';assert (L/'hol-native-checked-parts4-export-audit-v1.ml').read_text()==prefix+array+footer
assert 'if hyp th <> [] || frees (concl th) <> [] then failwith'in footer
available=set(base['new_baseline_units'])-set(sel['uninitialized_controllers'])
for r in sel['records']:
 assert set(r['descriptor']['required_initializers']+r['descriptor']['relocation_get_compunits']+r['source_open_dependencies'])<=available;available.add(r['unit'])
assert len(p['new_sources'])==3
for item,orig,stem in zip(p['new_sources'],old['new_sources'],['admission','export_audit','server']):
 olddir=str(Path(orig['command'][-1]).parent);B=p['build_directory'];cmd=[x.replace(olddir,B).replace('native_checked_parts56_'+stem,'native_checked_parts4_'+stem)for x in orig['command']]
 idx=cmd.index('-c');cmd[idx:idx]=['-I',str(R/'.proof-native/hol-restoration-v1/checked-parts3-source-build-v1'),'-I',str(R/'.proof-native/hol-restoration-v1/checked-parts1-original-v1')]
 assert cmd==item['command']and '-pp'not in cmd and '-cmi-file'not in cmd
 assert item['unit']=='Native_checked_parts4_'+stem and item['compiled_name']=='native_checked_parts4_'+stem+'.ml'
 assert item['source']==str(L/f"hol-native-checked-parts4-{stem.replace('_','-')}-v1.ml")and sha(item['source'])==item['source_sha256'];assert set(item['available_globals'])==available
 assert item['uses_reviewed_original_camlp5']is False
for f,h in old['pinned_files'].items():assert p['pinned_files'][f]==h
for f,h in load(L/'hol-native-checked-parts3-source-build-proposal-v1.json')['pinned_files'].items():assert p['pinned_files'][f]==h
for path in [p['build_directory'],plan['request_directory'],plan['new_session_directory']]:assert not Path(path).exists()
result=dict(status='checked_parts4_control_build_metadata_verified_no_execution',proposal_sha256=sha(P),builder_sha256=sha(p['builder']),reviewer_sha256=sha(__file__),input_pins=len(p['pinned_files']),selection_sha256=sha(S),selection_reexecuted_exactly=True,source_build_receipt_sha256=sel['build_receipt_sha256'],all_actual_fresh3_artifacts_and_exact_original_triple_verified=True,self_import_crc_comparisons=sel['self_import_crc_comparisons'],control_commands=3,controls_only=True,future_proof_units=4,future_exports=9,future_objects=7,future_baseline_units=289,parent_identity=base['new_parent_identity'],expected_old_baseline_units=282,whole_builder_delta_verified=True,all_monitor_function_asts_unchanged=True,control_source_nonce_path_parent_marker_delta_only=True,auditor_four_exact_arrays_direct_hyp_and_frees=True,expected_three_axioms_unchanged=True,uninitialized_controller_globals=sel['uninitialized_controllers'],limits=p['limits'],limitations='No compile or proof replay is performed. The retained seven native and48 Linux parents are neither inspected nor mutated by this static reviewer; fresh independent idle/identity admission remains required by the future replay runner. Fresh3 current ABI CMIs have no historical byte-identity claim. Native proof timing is unmeasured; no partial endpoint can be accepted.',no_compiler_kernel_fifo_or_parent_action=True)
text=json.dumps(result,indent=2)+'\n'
if a.output:
 out=Path(a.output);assert not out.exists();out.write_text(text)
print(text,end='')
