"""Read-only admission of one fresh HOL theorem: no compiler, proof or FIFO."""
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
P=L/'hol-native-fresh-table-inputs-proof-proposal-v1.json';assert sha(P)=='ffba0f8ce1b290e5801f362567c6327a28011923754c102c8c80b3860bd14b63';p=load(P)
for f,h in p['pinned_files'].items():assert sha(f)==h,('changed pin',f)
oldp=load(L/'hol-native-static-fourth32-warm-proposal-v2.json');runner=Path(p['runner']);assert sha(runner)==p['runner_sha256']=='ceb7fc3ff6c3690b9af90848f3ab95fe729ed791412020cf93b0ffa5c4e2962f'
expectedrunner=Path(oldp['runner']).read_text().replace('Review-gated exact static-fourth32 warm replay.','Review-gated first fresh table-input theorem execution.').replace('native_static_fourth32_warm','native_fresh_table_inputs_proof').replace('hol-native-static-fourth32-warm-proposal-v2.json',P.name).replace('STATIC FOURTH32','FRESH TABLE INPUTS').replace('STATIC THIRD32','STATIC FOURTH32').replace('closed_exports=171','closed_exports=1').replace("d['required_old_log_markers']","d['required_fresh_log_markers']")
assert runner.read_text()==expectedrunner and ast.dump(ast.parse(runner.read_text()),include_attributes=False)==ast.dump(ast.parse(expectedrunner),include_attributes=False)
assert p['limits']==oldp['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert p['complete_writer_source']==oldp['complete_writer_source']and p['complete_writer_sha256']==oldp['complete_writer_sha256']and p['cleanup_boundary']==oldp['cleanup_boundary']
wrapper=Path(p['queue_boundary_verifier']);assert sha(wrapper)=='01cdc21553ce0bdc6ca128282212b6036515ec5f1d65a5c700ce3dcc9c8fd62a'
assert wrapper.read_text()==(L/'hol-native-static-third32-accepted-boundary-v1.py').read_text().replace('hol-native-static-third32-endpoint-review-v1.py','hol-native-static-fourth32-endpoint-review-v1.py').replace('hol-native-static-third32-warm-attempt1-checkpoint.json','hol-native-static-fourth32-warm-attempt1-checkpoint.json').replace('e14770a9f56c749ab95793b5c9ec0aecfc2e6c7e2b308b63976c98fb4e59aad5','1bcd3252d4b053efb6ac01d4b55125a8124828f79b05f04d4e86125a40822ecc').replace('7f772bfbb7a36ed9d49ff80787e34f54684e845ffc61bc0e6d18f6250159fd19','b9667be87b2fc69c9add99c25fc9d99431543abb82c26df36bd27118b76fc2a9')
artifact=L/'hol-native-fresh-table-inputs-controls-artifact-review-v1.py';pre=(L/'hol-native-fresh-table-inputs-controls-prebuild-review-v3.py').read_text();line="for d in [p['build_directory'],plan['request_directory'],plan['new_session_directory']]:assert not Path(d).exists()"
assert sha(artifact)=='1c6f9b98d28d31445e4759cbe78d1d3cdde21c59fca5b5d4e6214346a6ff111f'and artifact.read_text()==pre.replace(line,"assert Path(p['build_directory']).is_dir()\nfor d in [plan['request_directory'],plan['new_session_directory']]:assert not Path(d).exists()")
ar=json.loads(checked([p['python'],str(artifact),'--skip-live-parent-readback']));assert ar['pins']==3190 and ar['actual_output_crc_comparisons']==1782 and ar['incorrect_original_annotation_preserved_and_superseded']
BP=Path(p['controls_build_proposal']);assert sha(BP)==p['controls_build_proposal_sha256']=='b922dbdb28bf11b879c9c1796cd61b51c896e727f1f62e67a55fa514a69cacb4';bp=load(BP);plan=load(bp['control_plan']);fresh=load(p['fresh_source_build_receipt']);assert sha(p['fresh_source_build_receipt'])==p['fresh_source_build_receipt_sha256']=='780a9edbe51322b9bde2e24b8d7e0a4bed29d2a6946db7c44055e9cd54dcfd89'
assert p['provider_correction']==bp['provider_provenance_correction']and p['provider_correction_sha256']==bp['provider_provenance_correction_sha256']
C=Path(p['build_receipt']);assert sha(C)==p['build_receipt_sha256']=='97eaef640a09137d7e8a669c7439c5837250e39b4a861d149bb2b6fc4368ed8d';c=load(C)
assert c['status']=='native_fresh_table_inputs_controls_built_not_executed'and c['proposal_sha256']==sha(BP)and c['kernel_or_session_not_executed']and c['linux_parents_untouched']
for f,h in bp['pinned_files'].items():assert p['pinned_files'][f]==h
for f,h in c['artifacts'].items():assert sha(f)==h and p['pinned_files'][f]==h
assert len(c['commands'])==len(c['new_source_outputs'])==3
for x,n in zip(c['commands'],bp['new_sources']):
 assert x['command']==n['command']and '-pp'not in x['command']and x['passed']and x['exit_code']==0 and x['remaining_group']==x['cleanup']==[] and x['guard_stop']is None and x['exception']is None
 assert x['group_rss_cap_kib']==1048576 and x['prelaunch_free_floor_kib']==6291456 and x['deadline_seconds']==30
 assert x['seconds']<=30 and x['peak_group_rss_kib']<=1048576 and x['minimum_free_kib']>=2097152 and x['minimum_free_percent']>=20 and sha(x['log'])==x['log_sha256']
expected=dict(bp['expected_interface_crcs']);built={};spec=importlib.util.spec_from_file_location('reader',bp['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
def desc(path):
 raw=Path(path).read_bytes();return reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode())
for x,n in zip(c['new_source_outputs'],bp['new_sources']):
 assert x['unit']==n['unit']and x['source']==n['source']and x['source_sha256']==n['source_sha256']
 for k in ['source','cmo','cmi']:assert sha(x[k])==x[k+'_sha256']
 assert sha(x['compiled_source'])==x['source_sha256']and desc(x['cmo'])==x['descriptor']and x['unit']not in expected
 expected[x['unit']]=x['self_crc'];built[x['unit']]=x
old=load(p['old_checkpoint']);assert sha(p['old_checkpoint'])==p['old_checkpoint_sha256']==plan['old_checkpoint_sha256'];assert old['new_parent_identity']==p['old_parent_identity']==plan['old_parent_identity']and p['old_parent_identity']['pid']==3731 and len(old['new_baseline_units'])==429
for k in ['old_session_directory','request_directory','new_session_directory','nonce']:assert p[k]==plan[k]
B=Path(bp['build_directory']);objects=[str(B/'native_fresh_table_inputs_admission.cmo')]+[x['cmo']for x in fresh['new_source_outputs']]+[str(B/'native_fresh_table_inputs_export_audit.cmo'),str(B/'native_fresh_table_inputs_server.cmo')];assert p['load_objects']==objects and len(objects)==5
assert p['expected_exports']==['Source_projection_accepted_table_entries_exact.SOURCE_ACCEPTED_TABLE_ENTRY_INPUTS_EXACT']and p['required_fresh_log_markers']==plan['expected_fresh_log_markers']and p['historical_fresh_log_markers']==[]and 'required_old_log_markers'not in p
assert p['preserved_proof_attempts']==[]and p['future_new_parent_not_yet_created']
req='\t'.join(objects)+'\n';assert len(req.encode())==p['request_bytes']==848 and hashlib.sha256(req.encode()).hexdigest()==p['request_sha256']and req.count('\n')==1
forbidden=set(p['uninitialized_globals_excluded_from_load_requirements']);assert forbidden==set(bp['forbidden_required_initialized_globals'])and len(forbidden)==12
available=set(old['new_baseline_units'])-forbidden;pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);freshmap={x['unit']:x for x in fresh['new_source_outputs']};sourceplan=load(L/'hol-native-fresh-table-inputs-build-proposal-v2.json');opens={x['unit']:x['source_open_dependencies']for x in sourceplan['new_sources']};comparisons=0;loaded=[];details=[]
for f in objects:
 path=Path(f);d=desc(path);u=d['name'];required=set(d['required_initializers']+d['relocation_get_compunits'])|set(opens.get(u,[]))
 assert required<=available and not(required&forbidden),(u,sorted(required-available));imps={}
 for ext,pp in [('cmo',path),('cmi',path.with_suffix('.cmi'))]:
  text=checked([bp['ocamlobjinfo'],str(pp)],15);imps[ext]={name:h for h,name in pat.findall(text)}
  for name,h in imps[ext].items():assert expected[name]==h,(u,name);comparisons+=1
 assert imps['cmo'][u]==imps['cmi'][u]and not(forbidden&set(imps['cmo']))
 row=(built|freshmap)[u];assert imps['cmo']==row['imports']and imps['cmo'][u]==row['self_crc']and d==row['descriptor']and sha(path)==row['cmo_sha256']and sha(path.with_suffix('.cmi'))==row['cmi_sha256']
 available.add(u);loaded.append(u);details.append(dict(unit=u,self_crc=imps['cmo'][u],required_initialized_units=sorted(required),cmo_sha256=sha(path),cmi_sha256=sha(path.with_suffix('.cmi'))))
assert sorted(available|forbidden)==p['expected_baseline_units']and len(p['expected_baseline_units'])==434
assert p['new_parent_uninitialized_globals_for_future_admission']==plan['future_uninitialized_globals']and len(plan['future_uninitialized_globals'])==13
endpoint=parents=None
if not a.skip_live_parent_readback:
 endpoint=json.loads(checked([p['python'],p['queue_boundary_verifier']]));assert endpoint['baseline_units']==429 and endpoint['source_axioms']==3 and endpoint['idle']['new_parent']==p['old_parent_identity']
 parents=json.loads(checked([p['python'],p['retained_parents_verifier']]));assert parents==load(L/'hol-native-static-fourth32-retained-parents-review-v1.json')
for directory in [p['request_directory'],p['new_session_directory']]:assert not Path(directory).exists()
result=dict(status='first_fresh_table_input_proof_static_review_passed_no_request',proposal_sha256=sha(P),reviewer_sha256=sha(__file__),pins=len(p['pinned_files']),fresh_source_proof_units=1,fresh_tactic_helper_units=1,objects=5,units_loaded_in_order=loaded,object_details=details,expected_exports=1,required_fresh_source_markers=1,historical_fresh_markers=0,prospective_baseline_units=434,request_bytes=848,self_import_crc_comparisons=comparisons,direct_hypotheses_and_frees_audit=True,exact_three_axiom_audit=True,three_control_compiler_exits_and_reaps_verified=True,build_receipt_sha256=sha(C),source_build_receipt_sha256=sha(p['fresh_source_build_receipt']),exact_old_parent=p['old_parent_identity'],old_endpoint=endpoint,all60_retained_parents=parents,live_parent_readback_skipped=a.skip_live_parent_readback,source_and_control_artifact_recheck_passed=True,explicit_con_leche_provenance_correction_verified=True,limits=p['limits'],entire_runner_and_monitor_match_after_exact_labels_status_key_count_substitution=True,readiness='No memory sample or proof runner invoked. Fresh6GiB admission after all metadata/endpoint reads remains authoritative in a separately granted attempt.',no_compile_proof_fifo_or_parent_mutation=True,scope=p['scope'],timing=p['timing'])
s=json.dumps(result,indent=2)+'\n'
if a.output:q=Path(a.output);assert not q.exists();q.write_text(s)
print(s,end='')
