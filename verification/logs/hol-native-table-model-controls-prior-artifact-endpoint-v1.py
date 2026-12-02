"""Read-only table-model actual-source output and three-control admission review."""
from pathlib import Path
import argparse,ast,hashlib,importlib.util,json,re,subprocess,sys
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
def checked(cmd,timeout=120):return subprocess.check_output(cmd,text=True,timeout=timeout)
ap=argparse.ArgumentParser();ap.add_argument('--output');ap.add_argument('--skip-live-parent-readback',action='store_true');a=ap.parse_args()
P=L/'hol-native-table-model-controls-build-proposal-v1.json';assert sha(P)=='275fbc159b56e07d58c4b1141816f71ce33874edb0b35be62dd46e377d804068';p=load(P)
for f,h in p['pinned_files'].items():assert sha(f)==h,('changed pin',f)
spfile=L/'hol-native-table-model-source-build-proposal-v1.json';assert sha(spfile)=='1879f7668d22eecede98a6c3225645229f4c2c99cc0b85da529e2df05d92b7e7';sp=load(spfile);sourceplan=load(sp['source_plan'])
for f,h in sp['pinned_files'].items():assert p['pinned_files'][f]==h
artifact=L/'hol-native-table-model-source-artifact-review-v1.py';assert sha(artifact)=='684c0ef47f00c50fb909d1a138690b061bfc3adbff8efd79c255e950c23326d9'
expected=(L/'hol-native-table-model-source-prebuild-review-v1.py').read_text().replace('assert not B.exists()','assert B.is_dir()').replace("all(not(d/'source_projection_table_model.cmi').exists()for d in dirs)","all(not(d/'source_projection_table_model.cmi').exists()for d in dirs if d!=B)").replace('one_fresh_table_model_source_build_metadata_passed_no_compiler','one_fresh_table_model_source_constraints_rechecked_after_compile');assert artifact.read_text()==expected
sr=json.loads(checked([sys.executable,str(artifact),'--skip-live-parent-readback']));assert sr['source_units']==1 and sr['prospective_theorem_exports']==3 and sr['missing_original_provider_units']==0 and sr['provider_crc_comparisons']==1914
C=Path(p['actual_source_build']);assert sha(C)==p['actual_source_build_sha256']=='8ccc513749e380db989c5b9561999b742a548964689405f24b1c62753afcdd6a';c=load(C);assert c['status']=='native_table_model_source_built_not_executed'and c['proposal_sha256']==sha(spfile)
assert c['kernel_or_session_not_executed']and c['old_foundation_proofs_not_recompiled']and c['linux_parents_untouched']and len(c['commands'])==len(c['new_source_outputs'])==1
for f,h in c['artifacts'].items():assert sha(f)==h and p['pinned_files'][f]==h
command=c['commands'][0];item=sp['new_sources'][0];row=c['new_source_outputs'][0]
assert command['command']==item['command']and command['passed']and command['exit_code']==0 and command['remaining_group']==command['cleanup']==[]and command['guard_stop']is None and command['exception']is None
assert command['deadline_seconds']==30 and command['group_rss_cap_kib']==1048576 and command['prelaunch_free_floor_kib']==6291456 and command['seconds']<=30 and command['peak_group_rss_kib']<=1048576 and command['minimum_free_kib']>=2097152 and command['minimum_free_percent']>=20
assert sha(command['log'])==command['log_sha256']and row['source']==item['source']and row['source_sha256']==item['source_sha256']
for k in ['source','cmo','cmi']:assert sha(row[k])==row[k+'_sha256']
assert Path(row['compiled_source']).read_bytes()==Path(row['source']).read_bytes()
cp=load(p['control_plan']);assert sha(p['control_plan'])==p['control_plan_sha256']=='da405e1ce9e86aa41f3b80a48afd2ffa548f913a5a5ac639cc61c50c4bf411ce'
base=load(cp['old_checkpoint']);assert sha(cp['old_checkpoint'])==cp['old_checkpoint_sha256']=='2570e9c9b30e9c4f100504758f45327d30db04b8ffb44c0d7d8546091bfc231e'
assert base['new_parent_identity']==p['parent_identity']==cp['old_parent_identity']and p['parent_identity']['pid']==20636 and len(base['new_baseline_units'])==434
assert sha(cp['root_endpoint_review'])==cp['root_endpoint_review_sha256'];rr=load(cp['root_endpoint_review']);assert rr['new_parent_identity']==p['parent_identity']and rr['proof_receipt_sha256']==sha(cp['old_checkpoint'])and rr['baseline_units']==434
wp=load(L/'hol-native-fresh-table-inputs-proof-proposal-v1.json');forbidden=wp['new_parent_uninitialized_globals_for_future_admission'];assert forbidden==p['forbidden_required_initialized_globals']and len(forbidden)==13
available=set(base['new_baseline_units'])-set(forbidden);expectedcrcs=dict(sp['expected_interface_crcs']);assert row['unit']not in available and row['unit']not in expectedcrcs
spec=importlib.util.spec_from_file_location('reader',p['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader);raw=Path(row['cmo']).read_bytes();desc=reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode());assert desc==row['descriptor']and desc['name']==row['unit']=='Source_projection_table_model'and desc['provided_compunits']==[row['unit']]
required=set(desc['required_initializers']+desc['relocation_get_compunits'])|set(item['source_open_dependencies']);assert required<=available and not(required&set(forbidden))
expectedcrcs[row['unit']]=row['self_crc'];pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);comparisons=0
for ext in ['cmo','cmi']:
 text=checked([p['ocamlobjinfo'],row[ext]],15);imps={n:h for h,n in pat.findall(text)};assert imps[row['unit']]==row['self_crc']=='b28d65574d0a7923b33a0671bb3445e4'
 if ext=='cmo':assert imps==row['imports']
 for n,h in imps.items():assert expectedcrcs[n]==h,(row['unit'],n);comparisons+=1
assert p['expected_interface_crcs']==expectedcrcs and cp['source_outputs']==c['new_source_outputs'];available.add(row['unit'])
old=load(L/'hol-native-fresh-table-inputs-controls-build-proposal-v2.json');op=load(old['control_plan']);builder=Path(p['builder']);assert sha(builder)==p['builder_sha256']=='5275b06b37faa94a84fce9cc224be364ec71a56518c7ef091a5f747a5c03080c'
assert builder.read_text()==Path(old['builder']).read_text().replace('hol-native-fresh-table-inputs-controls-build-proposal-v2.json',P.name).replace('native_fresh_table_inputs_controls_built_not_executed','native_table_model_controls_built_not_executed')
func=lambda s:{x.name:ast.dump(x,include_attributes=False)for x in ast.parse(s).body if isinstance(x,ast.FunctionDef)};assert func(builder.read_text())==func(Path(old['builder']).read_text())
assert p['limits']==old['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)and p['compile_environment']==old['compile_environment']and p['preprocessor']==old['preprocessor']
for stem in ['admission','server']:
 s=(L/f'hol-native-fresh-table-inputs-{stem}-v1.ml').read_text().replace(op['nonce'],cp['nonce']).replace(op['request_directory'],cp['request_directory']).replace(op['new_session_directory'],cp['new_session_directory']).replace('FRESH TABLE INPUTS','TABLE MODEL')
 if stem=='admission':s=s.replace('ppid <> 3731','ppid <> 20636')
 assert (L/f'hol-native-table-model-{stem}-v1.ml').read_text()==s
s=(L/'hol-native-fresh-table-inputs-export-audit-v1.ml').read_text();prefix=s.split('let native_fresh_table_inputs_exports =')[0];footer=s[s.index('let () =\n  let exports = native_fresh_table_inputs_exports'):].replace('native_fresh_table_inputs','native_table_model').replace('FRESH TABLE INPUTS','TABLE MODEL').replace('<> 1','<> 3').replace('closed_exports=1','closed_exports=3');array='let native_table_model_exports = List.concat [\n  List.map (fun (name,th) -> ("Source_projection_table_model." ^ name,th)) Source_projection_table_model.source_projection_table_model_theorems;\n ]\n'
assert (L/'hol-native-table-model-export-audit-v1.ml').read_text()==prefix+array+footer and 'hyp th <> [] || frees (concl th) <> []'in footer
assert cp['expected_export_names']==['Source_projection_table_model.'+n for n in sourceplan['fresh_export_names']]and cp['expected_fresh_log_markers']==['[SOURCE PROJECTION TABLE MODEL VERIFIED] '+n+'\n'for n in sourceplan['fresh_export_names']]and cp['historical_fresh_markers']==[]
assert cp['proof_units']==1 and cp['closed_exports']==3 and cp['old_baseline_units']==434 and cp['new_baseline_units']==438 and cp['future_uninitialized_globals']==forbidden+['Native_table_model_server']
assert len(p['new_sources'])==3
for n,orig,stem in zip(p['new_sources'],old['new_sources'],['admission','export_audit','server']):
 cmd=[x.replace(old['build_directory'],p['build_directory']).replace('native_fresh_table_inputs_'+stem,'native_table_model_'+stem)for x in orig['command']];i=cmd.index('-I');cmd[i:i]=['-I',sp['build_directory']]
 assert n['command']==cmd and '-pp'not in cmd and '-cmi-file'not in cmd and not n['uses_reviewed_original_camlp5']and n['unit']=='Native_table_model_'+stem and n['compiled_name']=='native_table_model_'+stem+'.ml'and set(n['available_globals'])==available and sha(n['source'])==n['source_sha256']
assert not Path(p['build_directory']).exists()
# Actual table request/session presence is verified by the separate endpoint verifier.
endpoint=parents=None
if not a.skip_live_parent_readback:
 endpoint=json.loads(checked([sys.executable,str(L/'hol-native-fresh-table-inputs-endpoint-review-v1.py'),'--checkpoint',cp['old_checkpoint'],'--checkpoint-sha256',cp['old_checkpoint_sha256']],240));assert endpoint==load(L/'hol-native-fresh-table-inputs-endpoint-review-v1.json')
 parents=json.loads(checked([sys.executable,str(L/'hol-native-fresh-table-inputs-retained-parents-review-v1.py')]));assert parents==load(L/'hol-native-fresh-table-inputs-retained-parents-review-v1.json')
result=dict(status='table_model_actual_source_output_and_three_controls_metadata_passed',proposal_sha256=sha(P),reviewer_sha256=sha(__file__),builder_sha256=sha(builder),pins=len(p['pinned_files']),source_constraints_recheck=sr,actual_source_build_receipt_sha256=sha(C),actual_source_output={k:row[k]for k in ['unit','source_sha256','cmo_sha256','cmi_sha256','self_crc']},source_required_initialized_globals=sorted(required),actual_output_crc_comparisons=comparisons,actual_source_compiler_exit_and_reap_verified=True,actual_compiler_resources={k:command[k]for k in ['pid','seconds','peak_group_rss_kib','minimum_free_kib','minimum_free_percent']},three_controls_plain_ocaml=True,controls_monitor_ast_unchanged=True,three_fresh_export_audit_hyp_frees_and_exact3axioms=True,future_objects=4,future_baseline_units=438,old_parent=p['parent_identity'],old_baseline_units=434,old_endpoint=endpoint,all61_retained_parents=parents,live_readback_skipped=a.skip_live_parent_readback,limits=p['limits'],no_theorem_initialized=True,no_compile_proof_fifo_or_parent_action=True)
s=json.dumps(result,indent=2)+'\n'
if a.output:q=Path(a.output);assert not q.exists();q.write_text(s)
print(s,end='')
