"""Read-only third32 actual control outputs/warm admission. No compiler, runner or FIFO."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,importlib.util,sys
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output');ap.add_argument('--skip-live-parent-readback',action='store_true');a=ap.parse_args()
P=L/'hol-native-static-third32-warm-proposal-v1.json';assert sha(P)=='f65fc62e5ffcafa477b455ead68b51febf725dbda7a7d82c3513051ecccf08b6';p=load(P)
for f,h in p['pinned_files'].items():assert sha(f)==h,('pin',f)
oldp=load(L/'hol-native-static-next32-warm-proposal-v1.json');oldrunner=Path(oldp['runner']).read_text();runner=Path(p['runner']);assert sha(runner)==p['runner_sha256']=='20d3369e914988fa241a6cd5d909272e6f6ca709c3a03fe3a526cc53e44e958f'
expectedrunner=oldrunner.replace('exact static-next32','exact static-third32').replace('native_static_next32','native_static_third32').replace('hol-native-static-next32-warm-proposal-v1.json','hol-native-static-third32-warm-proposal-v1.json').replace('STATIC NEXT32','STATIC THIRD32').replace('STATIC32','STATIC NEXT32').replace('closed_exports=134','closed_exports=166');assert runner.read_text()==expectedrunner
assert ast.dump(ast.parse(runner.read_text()),include_attributes=False)==ast.dump(ast.parse(expectedrunner),include_attributes=False)
assert p['limits']==oldp['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
wrapper=Path(p['queue_boundary_verifier']);assert sha(wrapper)=='ac983228eda713cb6d0cbb2c3a69c26dff76a631bd75e750896e93fddf42577d'
assert wrapper.read_text()==(L/'hol-native-static32-accepted-boundary-v1.py').read_text().replace('hol-native-static32-endpoint-review-v2.py','hol-native-static-next32-endpoint-review-v1.py').replace('hol-native-static32-warm-attempt1-checkpoint.json','hol-native-static-next32-warm-attempt1-checkpoint.json').replace('521b43f07d407eb8cd485a85e7ba2046d8abeb5a963af3c735d768db60c3707c','97c0bca2c9568dafbcb33ee89b4a4c8ee44d88649bea1a198bd897ada3ac5c1c').replace('943659953099847df9351326fae33e1621436f9d36dc79c0772b508126b2f94e','a120ae0556741e4b08e783ae949fffd53b31c911d4bd88e16f1eaef1a29c2be4')
artifact=L/'hol-native-static-third32-build-artifact-review-v1.py';pre=(L/'hol-native-static-third32-prebuild-review-v1.py').read_text();line="for directory in [p['build_directory'],plan['request_directory'],plan['new_session_directory']]:assert not Path(directory).exists()\n"
assert sha(artifact)=='50e1ccbeb7607366c402b2b9735392f868c0469e24f5965df48661b51a716c04'
assert artifact.read_text()==pre.replace(line,'# Retrospective build derivative: actual receipts and fresh warm boundary are checked separately.\n').replace("status='static_third32_control_build_metadata_verified_no_execution'","status='static_third32_postbuild_source_metadata_verified_no_execution'")
r=subprocess.run([p['python'],str(artifact),'--skip-live-parent-readback'],capture_output=True,text=True,check=True,timeout=120);ar=json.loads(r.stdout);assert ar['input_pins']==2868 and ar['original_artifacts']==96 and ar['future_exports']==166
BP=L/'hol-native-static-third32-build-proposal-v1.json';assert sha(BP)=='7e7c5c3f4a629244076136317da874a6c7fe5d68e002c1b2f5c73879c0288f65';bp=load(BP);plan=load(bp['control_plan']);sel=load(L/'hol-native-static-third32-selection-v1.json');source_art=load(L/'hol-native-static-third32-artifact-review-v1.json')
C=Path(p['build_receipt']);assert sha(C)==p['build_receipt_sha256']=='e00271aa2fd1904371267f3fdea13042b354e0b96e43c785c3488f77a63f15d7';c=load(C);assert c['status']=='native_static_third32_controls_built_not_executed'and c['proposal_sha256']==sha(BP);assert len(c['commands'])==len(c['new_source_outputs'])==3
for f,h in bp['pinned_files'].items():assert p['pinned_files'][f]==h
for f,h in c['artifacts'].items():assert sha(f)==h and p['pinned_files'][f]==h
for x,n in zip(c['commands'],bp['new_sources']):
 assert x['command']==n['command']and '-pp'not in x['command']
 assert x['passed']and x['exit_code']==0 and x['remaining_group']==x['cleanup']==[] and x['guard_stop']is None and x['exception']is None
 assert x['group_rss_cap_kib']==1048576 and x['prelaunch_free_floor_kib']==6291456 and x['deadline_seconds']==30
 assert x['seconds']<=30 and x['peak_group_rss_kib']<=1048576 and x['minimum_free_kib']>=2097152 and x['minimum_free_percent']>=20
 assert sha(x['log'])==x['log_sha256']
expected=dict(bp['expected_interface_crcs']);built={};spec=importlib.util.spec_from_file_location('reader',bp['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
def desc(path):
 raw=Path(path).read_bytes();return reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode())
for x,n in zip(c['new_source_outputs'],bp['new_sources']):
 assert x['unit']==n['unit']and x['source']==n['source']and x['source_sha256']==n['source_sha256']
 for k in ['source','cmo','cmi']:assert sha(x[k])==x[k+'_sha256']
 assert sha(x['compiled_source'])==x['source_sha256']and desc(x['cmo'])==x['descriptor'];assert x['unit']not in expected;expected[x['unit']]=x['self_crc'];built[x['unit']]=x
old=load(p['old_checkpoint']);assert sha(p['old_checkpoint'])==p['old_checkpoint_sha256']==plan['old_checkpoint_sha256'];assert old['new_parent_identity']==p['old_parent_identity']==plan['old_parent_identity'];assert p['old_parent_identity']['pid']==74134 and len(old['new_baseline_units'])==359
for k in ['old_session_directory','request_directory','new_session_directory','nonce']:assert p[k]==plan[k]
B=Path(bp['build_directory']);objects=[str(B/'native_static_third32_admission.cmo')]+[x['cmo']for x in source_art['records']]+[str(B/'native_static_third32_export_audit.cmo'),str(B/'native_static_third32_server.cmo')];assert p['load_objects']==objects and len(objects)==35
assert p['expected_exports']==[x['unit']+'.'+e for x in sel['records']for e in x['exports']]and len(p['expected_exports'])==len(set(p['expected_exports']))==166
assert p['required_old_log_markers']==[m for x in sel['records']for m in x['original_markers']]and len(p['required_old_log_markers'])==166
assert p['direct_value_original_provenance']is None and all(x['export_array']for x in sel['records'])
req='\t'.join(objects)+'\n';assert len(req.encode())==p['request_bytes']==5239 and hashlib.sha256(req.encode()).hexdigest()==p['request_sha256']and req.count('\n')==1
forbidden=set(p['uninitialized_globals_excluded_from_load_requirements']);assert forbidden==set(bp['forbidden_required_initialized_globals'])and len(forbidden)==10
available=set(old['new_baseline_units'])-forbidden;pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);proofs={x['unit']:x for x in source_art['records']};comparisons=0;loaded=[];details=[]
for f in objects:
 path=Path(f);d=desc(path);u=d['name'];required=set(d['required_initializers']+d['relocation_get_compunits'])
 if u in proofs:required|=set(proofs[u]['source_open_dependencies']);assert d==proofs[u]['descriptor']
 assert required<=available and not(required&forbidden),(u,sorted(required-available));imps={}
 for ext,pp in [('cmo',path),('cmi',path.with_suffix('.cmi'))]:
  text=subprocess.check_output([bp['ocamlobjinfo'],str(pp)],text=True,timeout=15);imps[ext]={name:h for h,name in pat.findall(text)}
  for name,h in imps[ext].items():assert expected[name]==h,(u,name);comparisons+=1
 assert imps['cmo'][u]==imps['cmi'][u]and not(forbidden&set(imps['cmo']))
 if u in built:assert imps['cmo']==built[u]['imports']and imps['cmo'][u]==built[u]['self_crc']
 if u in proofs:assert imps['cmo']==proofs[u]['imports']and sha(path)==proofs[u]['cmo_sha256']and sha(path.with_suffix('.cmi'))==proofs[u]['cmi_sha256']
 available.add(u);loaded.append(u);details.append(dict(unit=u,self_crc=imps['cmo'][u],required_initialized_units=sorted(required),cmo_sha256=sha(path),cmi_sha256=sha(path.with_suffix('.cmi'))))
assert sorted(available|forbidden)==p['expected_baseline_units']and len(p['expected_baseline_units'])==394
assert p['new_parent_uninitialized_globals_for_future_admission']==plan['future_uninitialized_globals']and len(plan['future_uninitialized_globals'])==11
endpoint=None;parents=None
if not a.skip_live_parent_readback:
 r=subprocess.run([p['python'],p['queue_boundary_verifier']],capture_output=True,text=True,check=True,timeout=120);endpoint=json.loads(r.stdout);assert endpoint['baseline_units']==359 and endpoint['source_axioms']==3 and endpoint['idle']['new_parent']==p['old_parent_identity']
 r=subprocess.run([p['python'],p['retained_parents_verifier']],capture_output=True,text=True,check=True,timeout=120);parents=json.loads(r.stdout);assert parents==load(L/'hol-native-static-next32-retained-parents-review-v1.json')
for directory in [p['request_directory'],p['new_session_directory']]:assert not Path(directory).exists()
result=dict(status='static_third32_warm_static_metadata_verified_no_request',proposal_sha256=sha(P),reviewer_sha256=sha(__file__),pins=len(p['pinned_files']),original_proof_units=32,original_artifacts=96,objects=35,units_loaded_in_order=loaded,object_details=details,expected_exports=166,original_per_export_markers=166,direct_basis_values=0,no_invented_historical_basis_markers=True,prospective_baseline_units=394,request_bytes=5239,self_import_crc_comparisons=comparisons,direct_hypotheses_and_frees_audit=True,exact_three_axiom_audit=True,three_control_compiler_exits_and_reaps_verified=True,build_receipt_sha256=sha(C),exact_old_parent=p['old_parent_identity'],old_endpoint=endpoint,all58_retained_parents=parents,live_parent_readback_skipped=a.skip_live_parent_readback,source_artifact_recheck_passed=True,limits=p['limits'],entire_runner_and_monitor_functions_match_after_exact_label_substitution=True,readiness='No memory sample or warm runner invoked. Fresh6GiB admission after all metadata/endpoint reads remains authoritative in a separately granted attempt.',no_compile_proof_fifo_or_parent_mutation=True,scope=p['scope'],timing=p['timing'])
s=json.dumps(result,indent=2)+'\n'
if a.output:
 q=Path(a.output);assert not q.exists();q.write_text(s)
print(s,end='')
