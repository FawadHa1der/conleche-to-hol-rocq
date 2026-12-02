"""Read-only fourth32 actual control outputs/warm admission. No compiler, runner or FIFO."""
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
P=L/'hol-native-static-fourth32-warm-proposal-v2.json';assert sha(P)=='3984a27164bfb0f47848c9c30b6879383a2897a751f3e159566ebe3520808a7b';p=load(P)
oldmeta=load(L/'hol-native-static-fourth32-warm-proposal-v1.json'); expectedmeta=dict(oldmeta); expectedmeta['scope']=oldmeta['scope'].replace('166','171').replace('394','429')
for k in ['runner','runner_sha256','pinned_files','metadata_correction']:expectedmeta[k]=p[k]
assert p==expectedmeta and p['scope'].count('171')==2 and '35objects/429units' in p['scope']
for f,h in oldmeta['pinned_files'].items():assert p['pinned_files'][f]==h
for f,h in p['pinned_files'].items():assert sha(f)==h,('pin',f)
oldp=load(L/'hol-native-static-third32-warm-proposal-v1.json');oldrunner=Path(oldp['runner']).read_text();runner=Path(p['runner']);assert sha(runner)==p['runner_sha256']=='ffb5111d18d18aa6c0a50e545f5d9bfa56d73d41c79af92c00eb62a192f7886a'
expectedrunner=oldrunner.replace('exact static-third32','exact static-fourth32').replace('native_static_third32','native_static_fourth32').replace('hol-native-static-third32-warm-proposal-v1.json','hol-native-static-fourth32-warm-proposal-v2.json').replace('STATIC THIRD32','STATIC FOURTH32').replace('STATIC NEXT32','STATIC THIRD32').replace('closed_exports=166','closed_exports=171');assert runner.read_text()==expectedrunner
assert ast.dump(ast.parse(runner.read_text()),include_attributes=False)==ast.dump(ast.parse(expectedrunner),include_attributes=False)
assert p['limits']==oldp['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
wrapper=Path(p['queue_boundary_verifier']);assert sha(wrapper)=='e8d9f7bf618a35991ab870c311a540a9af55f8753b1e868e20885d26cb05b042'
assert wrapper.read_text()==(L/'hol-native-static-next32-accepted-boundary-v1.py').read_text().replace('hol-native-static-next32-endpoint-review-v1.py','hol-native-static-third32-endpoint-review-v1.py').replace('hol-native-static-next32-warm-attempt1-checkpoint.json','hol-native-static-third32-warm-attempt1-checkpoint.json').replace('97c0bca2c9568dafbcb33ee89b4a4c8ee44d88649bea1a198bd897ada3ac5c1c','e14770a9f56c749ab95793b5c9ec0aecfc2e6c7e2b308b63976c98fb4e59aad5').replace('a120ae0556741e4b08e783ae949fffd53b31c911d4bd88e16f1eaef1a29c2be4','7f772bfbb7a36ed9d49ff80787e34f54684e845ffc61bc0e6d18f6250159fd19')
artifact=L/'hol-native-static-fourth32-build-artifact-review-v1.py';pre=(L/'hol-native-static-fourth32-prebuild-review-v1.py').read_text();line="for directory in [p['build_directory'],plan['request_directory'],plan['new_session_directory']]:assert not Path(directory).exists()\n"
assert sha(artifact)=='0e41c955ef3e06a856e2803ff1a712129cd589037288d0fc300d3ac2cd9005e0'
assert artifact.read_text()==pre.replace(line,'# Retrospective build derivative: actual receipts and fresh warm boundary are checked separately.\n').replace("status='static_fourth32_control_build_metadata_verified_no_execution'","status='static_fourth32_postbuild_source_metadata_verified_no_execution'")
r=subprocess.run([p['python'],str(artifact),'--skip-live-parent-readback'],capture_output=True,text=True,check=True,timeout=120);ar=json.loads(r.stdout);assert ar['input_pins']==3100 and ar['original_artifacts']==96 and ar['future_exports']==171
BP=L/'hol-native-static-fourth32-build-proposal-v1.json';assert sha(BP)=='bc68f2ccc97ecb9af274bc641b22d4e21d918688412cb41b42512580096b3168';bp=load(BP);plan=load(bp['control_plan']);sel=load(L/'hol-native-static-fourth32-selection-v1.json');source_art=load(L/'hol-native-static-fourth32-artifact-review-v1.json')
C=Path(p['build_receipt']);assert sha(C)==p['build_receipt_sha256']=='232116401b68f938968aefc95192960fe090a4183fa68dcac48c00e40572bbfc';c=load(C);assert c['status']=='native_static_fourth32_controls_built_not_executed'and c['proposal_sha256']==sha(BP);assert len(c['commands'])==len(c['new_source_outputs'])==3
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
old=load(p['old_checkpoint']);assert sha(p['old_checkpoint'])==p['old_checkpoint_sha256']==plan['old_checkpoint_sha256'];assert old['new_parent_identity']==p['old_parent_identity']==plan['old_parent_identity'];assert p['old_parent_identity']['pid']==93467 and len(old['new_baseline_units'])==394
for k in ['old_session_directory','request_directory','new_session_directory','nonce']:assert p[k]==plan[k]
B=Path(bp['build_directory']);objects=[str(B/'native_static_fourth32_admission.cmo')]+[x['cmo']for x in source_art['records']]+[str(B/'native_static_fourth32_export_audit.cmo'),str(B/'native_static_fourth32_server.cmo')];assert p['load_objects']==objects and len(objects)==35
assert p['expected_exports']==[x['unit']+'.'+e for x in sel['records']for e in x['exports']]and len(p['expected_exports'])==len(set(p['expected_exports']))==171
assert p['required_old_log_markers']==[m for x in sel['records']for m in x['original_markers']]and len(p['required_old_log_markers'])==171
assert p['direct_value_original_provenance']is None and all(x['export_array']for x in sel['records'])
req='\t'.join(objects)+'\n';assert len(req.encode())==p['request_bytes']==5292 and hashlib.sha256(req.encode()).hexdigest()==p['request_sha256']and req.count('\n')==1
forbidden=set(p['uninitialized_globals_excluded_from_load_requirements']);assert forbidden==set(bp['forbidden_required_initialized_globals'])and len(forbidden)==11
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
assert sorted(available|forbidden)==p['expected_baseline_units']and len(p['expected_baseline_units'])==429
assert p['new_parent_uninitialized_globals_for_future_admission']==plan['future_uninitialized_globals']and len(plan['future_uninitialized_globals'])==12
endpoint=None;parents=None
if not a.skip_live_parent_readback:
 r=subprocess.run([p['python'],p['queue_boundary_verifier']],capture_output=True,text=True,check=True,timeout=120);endpoint=json.loads(r.stdout);assert endpoint['baseline_units']==394 and endpoint['source_axioms']==3 and endpoint['idle']['new_parent']==p['old_parent_identity']
 r=subprocess.run([p['python'],p['retained_parents_verifier']],capture_output=True,text=True,check=True,timeout=120);parents=json.loads(r.stdout);assert parents==load(L/'hol-native-static-third32-retained-parents-review-v1.json')
for directory in [p['request_directory'],p['new_session_directory']]:assert not Path(directory).exists()
result=dict(status='static_fourth32_warm_static_metadata_verified_no_request',proposal_sha256=sha(P),reviewer_sha256=sha(__file__),pins=len(p['pinned_files']),original_proof_units=32,original_artifacts=96,objects=35,units_loaded_in_order=loaded,object_details=details,expected_exports=171,original_per_export_markers=171,direct_basis_values=0,no_invented_historical_basis_markers=True,prospective_baseline_units=429,request_bytes=5292,self_import_crc_comparisons=comparisons,direct_hypotheses_and_frees_audit=True,exact_three_axiom_audit=True,three_control_compiler_exits_and_reaps_verified=True,build_receipt_sha256=sha(C),exact_old_parent=p['old_parent_identity'],old_endpoint=endpoint,all59_retained_parents=parents,live_parent_readback_skipped=a.skip_live_parent_readback,source_artifact_recheck_passed=True,limits=p['limits'],entire_runner_and_monitor_functions_match_after_exact_label_substitution=True,readiness='No memory sample or warm runner invoked. Fresh6GiB admission after all metadata/endpoint reads remains authoritative in a separately granted attempt.',no_compile_proof_fifo_or_parent_mutation=True,scope=p['scope'],timing=p['timing'])
s=json.dumps(result,indent=2)+'\n'
if a.output:
 q=Path(a.output);assert not q.exists();q.write_text(s)
print(s,end='')
