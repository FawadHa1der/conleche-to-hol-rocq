"""Read-only next32 actual control outputs/warm admission. No compiler, runner or FIFO."""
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
P=L/'hol-native-static-next32-warm-proposal-v1.json';assert sha(P)=='2a98d44efa22c91334d0c0eeb0bed291b55e8a8b254c481bb9ce9dd5d6315fad';p=load(P)
for f,h in p['pinned_files'].items():assert sha(f)==h,('pin',f)
oldp=load(L/'hol-native-static32-warm-proposal-v1.json');oldrunner=Path(oldp['runner']).read_text();runner=Path(p['runner']);assert sha(runner)==p['runner_sha256']=='910ed1d5eea148324fca5e58d2ea3217323368b5d5a5dcb92a87f56e96cc9af3'
expectedrunner=oldrunner.replace('exact static32','exact static-next32').replace('native_static32','native_static_next32').replace('hol-native-static32-warm-proposal-v1.json','hol-native-static-next32-warm-proposal-v1.json').replace('STATIC32','STATIC NEXT32').replace('CHECKED PARTS4','STATIC32').replace('closed_exports=137','closed_exports=134');assert runner.read_text()==expectedrunner
assert ast.dump(ast.parse(runner.read_text()),include_attributes=False)==ast.dump(ast.parse(expectedrunner),include_attributes=False)
assert p['limits']==oldp['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
wrapper=Path(p['queue_boundary_verifier']);assert sha(wrapper)=='afaa90d338bd73b1d133c8cb795165314eb9b030090acf5354ac3032bc2bfc39'
assert wrapper.read_text()==(L/'hol-native-checked-parts4-accepted-boundary-v1.py').read_text().replace('hol-native-checked-parts4-endpoint-review-v1.py','hol-native-static32-endpoint-review-v2.py').replace('hol-native-checked-parts4-warm-attempt2-checkpoint.json','hol-native-static32-warm-attempt1-checkpoint.json').replace('dc960e84fc57a8181f07fbe99bd1973f25bf6ac60abf2a832dc238668ce3b712','521b43f07d407eb8cd485a85e7ba2046d8abeb5a963af3c735d768db60c3707c').replace('0425bc0c8c5ba6d49fb7c760540d0aa6a7479c4c360f6d7be411f148dff22b95','943659953099847df9351326fae33e1621436f9d36dc79c0772b508126b2f94e')
artifact=L/'hol-native-static-next32-build-artifact-review-v1.py';pre=(L/'hol-native-static-next32-prebuild-review-v1.py').read_text();line="for directory in [p['build_directory'],plan['request_directory'],plan['new_session_directory']]:assert not Path(directory).exists()\n"
assert sha(artifact)=='33d779b35f03e169449a0c744db8f02991e85890fc0436c87ce61e0167e6e2ad'
assert artifact.read_text()==pre.replace(line,'# Retrospective build derivative: actual receipts and fresh warm boundary are checked separately.\n').replace("status='static_next32_control_build_metadata_verified_no_execution'","status='static_next32_postbuild_source_metadata_verified_no_execution'")
r=subprocess.run([p['python'],str(artifact),'--skip-live-parent-readback'],capture_output=True,text=True,check=True,timeout=120);ar=json.loads(r.stdout);assert ar['input_pins']==2636 and ar['original_artifacts']==96 and ar['future_exports']==134
BP=L/'hol-native-static-next32-build-proposal-v1.json';assert sha(BP)=='5558b0640b69d3ee704fe1f6a2b2f5809120fc4f5b5eb7ebdedbdd7a3b3af2f1';bp=load(BP);plan=load(bp['control_plan']);sel=load(L/'hol-native-static-next32-selection-v1.json');source_art=load(L/'hol-native-static-next32-artifact-review-v1.json')
C=Path(p['build_receipt']);assert sha(C)==p['build_receipt_sha256']=='fc91b5001e4458d83181f6313baa1d859e881f6bb2ed76149baebff2f085fb9f';c=load(C);assert c['status']=='native_static_next32_controls_built_not_executed'and c['proposal_sha256']==sha(BP);assert len(c['commands'])==len(c['new_source_outputs'])==3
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
old=load(p['old_checkpoint']);assert sha(p['old_checkpoint'])==p['old_checkpoint_sha256']==plan['old_checkpoint_sha256'];assert old['new_parent_identity']==p['old_parent_identity']==plan['old_parent_identity'];assert p['old_parent_identity']['pid']==56530 and len(old['new_baseline_units'])==324
for k in ['old_session_directory','request_directory','new_session_directory','nonce']:assert p[k]==plan[k]
B=Path(bp['build_directory']);objects=[str(B/'native_static_next32_admission.cmo')]+[x['cmo']for x in source_art['records']]+[str(B/'native_static_next32_export_audit.cmo'),str(B/'native_static_next32_server.cmo')];assert p['load_objects']==objects and len(objects)==35
assert p['expected_exports']==[x['unit']+'.'+e for x in sel['records']for e in x['exports']]and len(p['expected_exports'])==len(set(p['expected_exports']))==134
assert p['required_old_log_markers']==[m for x in sel['records']for m in x['original_markers']]and len(p['required_old_log_markers'])==134
assert p['direct_value_original_provenance']is None and all(x['export_array']for x in sel['records'])
req='\t'.join(objects)+'\n';assert len(req.encode())==p['request_bytes']==5279 and hashlib.sha256(req.encode()).hexdigest()==p['request_sha256']and req.count('\n')==1
forbidden=set(p['uninitialized_globals_excluded_from_load_requirements']);assert forbidden==set(bp['forbidden_required_initialized_globals'])and len(forbidden)==9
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
assert sorted(available|forbidden)==p['expected_baseline_units']and len(p['expected_baseline_units'])==359
assert p['new_parent_uninitialized_globals_for_future_admission']==plan['future_uninitialized_globals']and len(plan['future_uninitialized_globals'])==10
endpoint=None;parents=None
if not a.skip_live_parent_readback:
 r=subprocess.run([p['python'],p['queue_boundary_verifier']],capture_output=True,text=True,check=True,timeout=120);endpoint=json.loads(r.stdout);assert endpoint['baseline_units']==324 and endpoint['source_axioms']==3 and endpoint['idle']['new_parent']==p['old_parent_identity']
 r=subprocess.run([p['python'],p['retained_parents_verifier']],capture_output=True,text=True,check=True,timeout=120);parents=json.loads(r.stdout);assert parents==load(L/'hol-native-static32-retained-parents-review-v1.json')
for directory in [p['request_directory'],p['new_session_directory']]:assert not Path(directory).exists()
result=dict(status='static_next32_warm_static_metadata_verified_no_request',proposal_sha256=sha(P),reviewer_sha256=sha(__file__),pins=len(p['pinned_files']),original_proof_units=32,original_artifacts=96,objects=35,units_loaded_in_order=loaded,object_details=details,expected_exports=134,original_per_export_markers=134,direct_basis_values=0,no_invented_historical_basis_markers=True,prospective_baseline_units=359,request_bytes=5279,self_import_crc_comparisons=comparisons,direct_hypotheses_and_frees_audit=True,exact_three_axiom_audit=True,three_control_compiler_exits_and_reaps_verified=True,build_receipt_sha256=sha(C),exact_old_parent=p['old_parent_identity'],old_endpoint=endpoint,all57_retained_parents=parents,live_parent_readback_skipped=a.skip_live_parent_readback,source_artifact_recheck_passed=True,limits=p['limits'],entire_runner_and_monitor_functions_match_after_exact_label_substitution=True,readiness='No memory sample or warm runner invoked. Fresh6GiB admission after all metadata/endpoint reads remains authoritative in a separately granted attempt.',no_compile_proof_fifo_or_parent_mutation=True,scope=p['scope'],timing=p['timing'])
s=json.dumps(result,indent=2)+'\n'
if a.output:
 q=Path(a.output);assert not q.exists();q.write_text(s)
print(s,end='')
