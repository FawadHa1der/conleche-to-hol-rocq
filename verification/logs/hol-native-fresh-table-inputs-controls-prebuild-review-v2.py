"""Read-only review of actual fresh source objects and three proposed controls.
Does not compile, initialize proofs, open control FIFOs or mutate any parent."""
from pathlib import Path
import argparse,ast,hashlib,importlib.util,json,re,subprocess,sys
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
def checked(cmd,timeout=90):return subprocess.check_output(cmd,text=True,timeout=timeout)
ap=argparse.ArgumentParser();ap.add_argument('--output');ap.add_argument('--skip-live-parent-readback',action='store_true');a=ap.parse_args()
P=L/'hol-native-fresh-table-inputs-controls-build-proposal-v1.json';assert sha(P)=='0fbf6410ff48305836c2ae374cc95b52ade2e60d55e86cffaa5ef144b4e01a04';p=load(P)
for f,h in p['pinned_files'].items():assert sha(f)==h,('changed pin',f)
plan=load(p['control_plan']);assert sha(p['control_plan'])==p['control_plan_sha256']=='5c2a38d2baa52a219666622f99d21ff7d8908eb1a70551593d42f8d29d455efa'
freshpath=L/'hol-native-fresh-table-inputs-build-proposal-v2.json';fresh=load(freshpath);assert sha(freshpath)=='8b45ee0763118d5b10d7cdf98b450868f9d814497497d12819a7df0c84386753'
for f,h in fresh['pinned_files'].items():assert p['pinned_files'][f]==h
# Reexecute source/provider/interface constraints, with only the actual build
# directory now allowed. Preserve the original prebuild reviewer unchanged.
original=(L/'hol-native-fresh-table-inputs-prebuild-review-v1.py').read_text()
expected=original.replace('Read-only fresh table-input compilation proposal review.','Read-only retrospective fresh table-input compilation artifact constraints.').replace("B=Path(p['build_directory']);assert not B.exists()","B=Path(p['build_directory']);assert B.is_dir()").replace("all(not(d/(name+'.cmi')).exists()for d in dirs)","all(not(d/(name+'.cmi')).exists()for d in dirs if d!=B)").replace('assert not B.exists()','assert B.is_dir()').replace("status='fresh_table_inputs_build_metadata_verified_no_compiler'","status='fresh_table_inputs_build_source_constraints_rechecked_retrospectively'").replace('Actual compiler outputs, required initialized globals and fresh self interfaces do not exist until reviewed build; no theorem proof or historical fresh interface identity is claimed.','Actual output validation is performed by the separate controls prebuild reviewer. No theorem proof or historical fresh interface identity is claimed.')
artifact=L/'hol-native-fresh-table-inputs-source-artifact-review-v1.py';assert artifact.read_text()==expected and sha(artifact)=='7f034203cfef9c6d518d28f90e6cf1cd060147b6cbe2bd171da9e22854fa5a63'
sourcecheck=json.loads(checked([sys.executable,str(artifact),'--skip-live-parent-readback'],120));assert sourcecheck['original_provider_restorations']==0 and sourcecheck['expected_fresh_theorem_exports']==1
receipt=load(p['actual_fresh_source_build']);assert sha(p['actual_fresh_source_build'])==p['actual_fresh_source_build_sha256']=='780a9edbe51322b9bde2e24b8d7e0a4bed29d2a6946db7c44055e9cd54dcfd89'
assert receipt['status']=='native_fresh_table_inputs_sources_built_not_executed' and receipt['proposal_sha256']==sha(freshpath)
assert receipt['kernel_or_session_not_executed'] and receipt['old_foundation_proofs_not_recompiled'] and receipt['linux_parents_untouched']
for f,h in receipt['artifacts'].items():assert sha(f)==h and p['pinned_files'][f]==h
assert len(receipt['commands'])==len(receipt['new_source_outputs'])==2
base=load(plan['old_checkpoint']);assert sha(plan['old_checkpoint'])==plan['old_checkpoint_sha256']=='b9667be87b2fc69c9add99c25fc9d99431543abb82c26df36bd27118b76fc2a9'
assert base['new_parent_identity']==plan['old_parent_identity']==p['parent_identity'] and p['parent_identity']['pid']==3731 and len(base['new_baseline_units'])==429
assert sha(plan['root_endpoint_review'])==plan['root_endpoint_review_sha256']=='ea0d434596157fadb4e4102d10790bdc425f144075a467590b5f7d1a669330c6';root=load(plan['root_endpoint_review']);assert root['new_parent_identity']==p['parent_identity'] and root['baseline_units']==429
warm=load(L/'hol-native-static-fourth32-warm-proposal-v2.json');forbidden=warm['new_parent_uninitialized_globals_for_future_admission'];assert p['forbidden_required_initialized_globals']==forbidden and len(forbidden)==12
available=set(base['new_baseline_units'])-set(forbidden);expectedcrcs=dict(fresh['expected_interface_crcs']);crc_count=0;outputrows=[]
spec=importlib.util.spec_from_file_location('metadata_reader',p['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
for item,row,command in zip(fresh['new_sources'],receipt['new_source_outputs'],receipt['commands']):
 assert command['command']==item['command'] and command['passed'] and command['exit_code']==0 and command['remaining_group']==[] and command['cleanup']==[] and command['guard_stop']is None and command['exception']is None
 assert command['deadline_seconds']==30 and command['group_rss_cap_kib']==1048576 and command['prelaunch_free_floor_kib']==6291456
 assert command['seconds']<=30 and command['peak_group_rss_kib']<=1048576 and command['minimum_free_kib']>=2097152 and command['minimum_free_percent']>=20
 assert sha(command['log'])==command['log_sha256'];assert row['source']==item['source'] and row['source_sha256']==item['source_sha256']
 for k in ['source','cmo','cmi']:assert sha(row[k])==row[k+'_sha256']
 assert Path(row['compiled_source']).read_bytes()==Path(item['source']).read_bytes()
 raw=Path(row['cmo']).read_bytes();offset=int.from_bytes(raw[12:16],'big');desc=reader.unit(reader.Decoder(raw[offset:]).decode());assert desc==row['descriptor'] and desc['name']==item['unit'] and desc['provided_compunits']==[item['unit']]
 needed=set(desc['required_initializers'])|set(desc['relocation_get_compunits'])|set(item['source_open_dependencies']);assert needed<=available and not needed.intersection(forbidden)
 expectedcrcs[item['unit']]=row['self_crc']
 for kind in ['cmo','cmi']:
  objtext=checked([p['ocamlobjinfo'],row[kind]],15);imports={n:h for h,n in pat.findall(objtext)};assert imports[item['unit']]==row['self_crc']
  if kind=='cmo':assert imports==row['imports']
  for n,h in imports.items():assert expectedcrcs[n]==h,(item['unit'],n);crc_count+=1
 outputrows.append(dict(unit=item['unit'],source_sha256=row['source_sha256'],cmo_sha256=row['cmo_sha256'],cmi_sha256=row['cmi_sha256'],self_crc=row['self_crc'],required_initialized_globals=sorted(needed),compiler_pid=command['pid'],compiler_exit=0,remaining_group=[],seconds=command['seconds'],peak_group_rss_kib=command['peak_group_rss_kib'],minimum_free_kib=command['minimum_free_kib']))
 available.add(item['unit'])
assert p['expected_interface_crcs']==expectedcrcs and plan['fresh_source_outputs']==receipt['new_source_outputs']
helper=Path(receipt['new_source_outputs'][0]['source']).read_text();assert not re.search(r'\b(?:new_definition|new_axiom|new_type|prove)\b',re.sub(r'\(\*.*?\*\)','',helper,flags=re.S))
target=Path(receipt['new_source_outputs'][1]['source']).read_text();exports=re.findall(r'"(SOURCE_[A-Z0-9_]+)",\s*(SOURCE_[A-Z0-9_]+)',target.split('let source_projection_accepted_table_entries_exact_theorems=')[1].split(';;')[0]);assert exports==[('SOURCE_ACCEPTED_TABLE_ENTRY_INPUTS_EXACT','SOURCE_ACCEPTED_TABLE_ENTRY_INPUTS_EXACT')]
assert 'hyp th<>[] || frees(concl th)<>[]'in target and plan['historical_verified_markers']==[]
assert plan['expected_fresh_log_markers']==['[SOURCE ACCEPTED TABLE ENTRY INPUTS VERIFIED] SOURCE_ACCEPTED_TABLE_ENTRY_INPUTS_EXACT\n']
old=load(L/'hol-native-static-fourth32-build-proposal-v1.json');oldplan=load(L/'hol-native-static-fourth32-control-plan-v1.json')
buildertext=Path(old['builder']).read_text().replace('hol-native-static-fourth32-build-proposal-v1.json',P.name).replace('native_static_fourth32_controls_built_not_executed','native_fresh_table_inputs_controls_built_not_executed')
assert Path(p['builder']).read_text()==buildertext and sha(p['builder'])==p['builder_sha256']=='17faba86dda185344beafdae0553312d5d686927c85affa6cc2f98efa216d10e'
func=lambda s:{x.name:ast.dump(x,include_attributes=False)for x in ast.parse(s).body if isinstance(x,ast.FunctionDef)}
assert func(buildertext)==func(Path(old['builder']).read_text())
assert p['limits']==old['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert p['compile_environment']==old['compile_environment']and p['preprocessor']==old['preprocessor']
for stem in ['admission','server']:
 text=(L/f'hol-native-static-fourth32-{stem}-v1.ml').read_text().replace(oldplan['nonce'],plan['nonce']).replace(oldplan['request_directory'],plan['request_directory']).replace(oldplan['new_session_directory'],plan['new_session_directory']).replace('STATIC FOURTH32','FRESH TABLE INPUTS')
 if stem=='admission':text=text.replace('ppid <> 93467','ppid <> 3731')
 assert (L/f'hol-native-fresh-table-inputs-{stem}-v1.ml').read_text()==text
s=(L/'hol-native-static-fourth32-export-audit-v1.ml').read_text();prefix=s.split('let native_static_fourth32_exports =')[0].replace('Exact original source arrays','Exact freshly compiled source array');footer=s[s.index('let () =\n  let exports = native_static_fourth32_exports'):].replace('native_static_fourth32','native_fresh_table_inputs').replace('STATIC FOURTH32','FRESH TABLE INPUTS').replace('171','1')
arrays='let native_fresh_table_inputs_exports = List.concat [\n  List.map (fun (name,th) -> ("Source_projection_accepted_table_entries_exact." ^ name,th)) Source_projection_accepted_table_entries_exact.source_projection_accepted_table_entries_exact_theorems;\n ]\n'
assert (L/'hol-native-fresh-table-inputs-export-audit-v1.ml').read_text()==prefix+arrays+footer
assert 'if hyp th <> [] || frees (concl th) <> [] then failwith'in footer
for item,orig,stem in zip(p['new_sources'],old['new_sources'],['admission','export_audit','server']):
 cmd=[x.replace(old['build_directory'],p['build_directory']).replace('native_static_fourth32_'+stem,'native_fresh_table_inputs_'+stem)for x in orig['command']];i=cmd.index('-I');cmd[i:i]=['-I',fresh['build_directory']]
 assert item['command']==cmd and '-pp'not in cmd and '-cmi-file'not in cmd and not item['uses_reviewed_original_camlp5']
 assert item['unit']=='Native_fresh_table_inputs_'+stem and item['compiled_name']=='native_fresh_table_inputs_'+stem+'.ml' and sha(item['source'])==item['source_sha256']and set(item['available_globals'])==available
assert len(p['new_sources'])==3 and plan['proof_units']==plan['helper_units']==plan['closed_exports']==1 and plan['new_baseline_units']==434 and plan['old_baseline_units']==429
assert plan['future_uninitialized_globals']==forbidden+['Native_fresh_table_inputs_server']
for d in [p['build_directory'],plan['request_directory'],plan['new_session_directory']]:assert not Path(d).exists()
idle=parents=None
if not a.skip_live_parent_readback:
 idle=json.loads(checked([sys.executable,str(L/'hol-native-static-fourth32-idle-v1.py'),'--checkpoint',plan['old_checkpoint'],'--checkpoint-sha256',plan['old_checkpoint_sha256']],60));assert idle['new_parent']==plan['old_parent_identity']and idle['baseline_units']==429
 parents=json.loads(checked([sys.executable,str(L/'hol-native-static-fourth32-retained-parents-review-v1.py')],120));assert parents==load(L/'hol-native-static-fourth32-retained-parents-review-v1.json')
result=dict(status='actual_two_fresh_source_build_and_three_controls_metadata_passed',proposal_sha256=sha(P),builder_sha256=sha(p['builder']),reviewer_sha256=sha(__file__),pins=len(p['pinned_files']),source_artifact_constraints=sourcecheck,actual_fresh_build_receipt_sha256=sha(p['actual_fresh_source_build']),actual_fresh_source_outputs=outputrows,actual_output_crc_comparisons=crc_count,controls=3,controls_plain_ocaml=True,control_monitor_function_asts_unchanged=True,auditor_direct_hyp_frees_and_three_axioms=True,future_fresh_proof_exports=1,historical_fresh_proof_markers_claimed=0,proof_not_initialized=True,future_objects=5,future_baseline_units=434,old_parent=p['parent_identity'],old_baseline_units=429,accepted_old_parent_idle=idle,all60_retained_parents=parents,live_parent_readback_skipped=a.skip_live_parent_readback,limits=p['limits'],source_and_output_provenance='Exact preserved sources were actually compiled by the reviewed native compiler against isolated original interfaces; fresh inferred CMI identities and actual CMO import CRCs were redecoded. No proof execution yet.',no_compiler_proof_fifo_or_parent_mutation=True)
s=json.dumps(result,indent=2)+'\n'
if a.output:q=Path(a.output);assert not q.exists();q.write_text(s)
print(s,end='')
