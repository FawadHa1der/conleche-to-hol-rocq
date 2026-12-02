"""Read-only static32 build/warm admission review. Never invokes compiler, warm runner or FIFO."""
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
P=L/'hol-native-static32-warm-proposal-v1.json';assert sha(P)=='a29b573f094de9d46725977c922e4585a6e8438e3319a1d761cadc7ad7c63670';p=load(P)
for f,h in p['pinned_files'].items():assert sha(f)==h,('pin',f)
oldp=load(L/'hol-native-checked-parts4-warm-proposal-v2.json');oldrunner=Path(oldp['runner']).read_text();runner=Path(p['runner']);assert sha(runner)==p['runner_sha256']=='e107da82817b2d7592d3b3f75152146062870f85535f0258880bf6fabd04e3c8'
expectedrunner=oldrunner.replace('checked_parts4','static32').replace('hol-native-checked-parts4-warm-proposal-v2.json','hol-native-static32-warm-proposal-v1.json').replace('CHECKED PARTS4','STATIC32').replace('CHECKED PARTS56','CHECKED PARTS4').replace('closed_exports=9','closed_exports=137');assert runner.read_text()==expectedrunner
assert ast.dump(ast.parse(runner.read_text()),include_attributes=False)==ast.dump(ast.parse(expectedrunner),include_attributes=False)
assert p['limits']==oldp['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
wrapper=Path(p['queue_boundary_verifier']);assert sha(wrapper)=='cf5b078e164198277a0128f817371bfd86007b9f1e5465b22830ec67bafbbafc';assert wrapper.read_text()==(L/'hol-native-checked-parts56-accepted-boundary-v1.py').read_text().replace('checked-parts56','checked-parts4').replace('e261abb1d17d82a7d0ff01a5eb2e34558ac53024967496f2cbcbbc30dee637b0','dc960e84fc57a8181f07fbe99bd1973f25bf6ac60abf2a832dc238668ce3b712').replace('052d77acd182d932559abcbf8f24467dea85f1f1887ae43c397d423f9fb3f197','0425bc0c8c5ba6d49fb7c760540d0aa6a7479c4c360f6d7be411f148dff22b95')
artifact=L/'hol-native-static32-build-artifact-review-v1.py';pre=(L/'hol-native-static32-prebuild-review-v1.py').read_text();line="for directory in [p['build_directory'],plan['request_directory'],plan['new_session_directory']]:assert not Path(directory).exists()\n"
assert artifact.read_text()==pre.replace(line,'# Post-build derivative: prelaunch directory-absence check is replaced by actual build receipts and warm boundary checks in the warm reviewer.\n').replace("status='static32_control_build_metadata_verified_no_execution'","status='static32_postbuild_source_metadata_verified_no_execution'")
r=subprocess.run([p['python'],str(artifact)],capture_output=True,text=True,check=True,timeout=60);ar=json.loads(r.stdout);assert ar['input_pins']==2400 and ar['original_artifacts']==96 and ar['future_exports']==137
BP=L/'hol-native-static32-build-proposal-v1.json';assert sha(BP)=='0e9b61f0948029a38cf51192d702691359eca712d1c74069382dba46329b5820';bp=load(BP);plan=load(bp['control_plan']);sel=load(L/'hol-native-static32-selection-v1.json');source_art=load(L/'hol-native-static32-artifact-review-v1.json')
C=Path(p['build_receipt']);assert sha(C)==p['build_receipt_sha256']=='55b04f2d5270595fbf4326e5b11c2d4c7a1471887269a8a620384db11c872ec6';c=load(C);assert c['status']=='native_static32_controls_built_not_executed'and c['proposal_sha256']==sha(BP);assert len(c['commands'])==len(c['new_source_outputs'])==3
for f,h in bp['pinned_files'].items():assert p['pinned_files'][f]==h
for f,h in c['artifacts'].items():assert sha(f)==h and p['pinned_files'][f]==h
for x,n in zip(c['commands'],bp['new_sources']):
 assert x['command']==n['command']and ('-pp'in x['command'])==(n['unit']=='Native_static32_export_audit')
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
old=load(p['old_checkpoint']);assert sha(p['old_checkpoint'])==p['old_checkpoint_sha256']==plan['old_checkpoint_sha256'];assert old['new_parent_identity']==p['old_parent_identity']==plan['old_parent_identity'];assert p['old_parent_identity']['pid']==48610 and len(old['new_baseline_units'])==289
for k in ['old_session_directory','request_directory','new_session_directory','nonce']:assert p[k]==plan[k]
B=Path(bp['build_directory']);objects=[str(B/'native_static32_admission.cmo')]+[x['cmo']for x in source_art['records']]+[str(B/'native_static32_export_audit.cmo'),str(B/'native_static32_server.cmo')];assert p['load_objects']==objects and len(objects)==35
assert p['expected_exports']==[x['unit']+'.'+e for x in sel['records']for e in x['exports']]and len(p['expected_exports'])==len(set(p['expected_exports']))==137
assert p['required_old_log_markers']==[m for x in sel['records']for m in x['original_markers']]and len(p['required_old_log_markers'])==135
assert p['direct_value_original_provenance']['original_per_export_markers']==[]and p['direct_value_original_provenance']['values']==['SOURCE_BASIS_DECLARATIONS','SOURCE_BASIS_NAMES']and p['direct_value_original_provenance']['requires_fresh_hyp_frees_audit']
req='\t'.join(objects)+'\n';assert len(req.encode())==p['request_bytes']==5055 and hashlib.sha256(req.encode()).hexdigest()==p['request_sha256']and req.count('\n')==1
forbidden=set(p['uninitialized_globals_excluded_from_load_requirements']);assert forbidden==set(bp['forbidden_required_initialized_globals'])and len(forbidden)==8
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
assert sorted(available|forbidden)==p['expected_baseline_units']and len(p['expected_baseline_units'])==324
assert p['new_parent_uninitialized_globals_for_future_admission']==plan['future_uninitialized_globals']and len(plan['future_uninitialized_globals'])==9
endpoint=None;parents=None
if not a.skip_live_parent_readback:
 r=subprocess.run([p['python'],p['queue_boundary_verifier']],capture_output=True,text=True,check=True,timeout=120);endpoint=json.loads(r.stdout);assert endpoint['baseline_units']==289 and endpoint['source_axioms']==3 and endpoint['idle']['new_parent']==p['old_parent_identity']
 r=subprocess.run([p['python'],p['retained_parents_verifier']],capture_output=True,text=True,check=True,timeout=120);parents=json.loads(r.stdout);assert parents==load(L/'hol-native-checked-parts4-retained-parents-review-v1.json')
# Retrospective artifact derivative: actual successful directories are checked by the exact receipt/idle verifier, not by the preserved prelaunch absence assertion.
result=dict(status='static32_warm_retrospective_artifact_review_passed',proposal_sha256=sha(P),reviewer_sha256=sha(__file__),pins=len(p['pinned_files']),original_proof_units=32,original_artifacts=96,objects=35,units_loaded_in_order=loaded,object_details=details,expected_exports=137,original_per_export_markers=135,direct_basis_values=2,no_invented_historical_basis_markers=True,prospective_baseline_units=324,request_bytes=5055,self_import_crc_comparisons=comparisons,direct_hypotheses_and_frees_audit=True,exact_three_axiom_audit=True,three_control_compiler_exits_and_reaps_verified=True,build_receipt_sha256=sha(C),exact_old_parent=p['old_parent_identity'],old_endpoint=endpoint,all56_retained_parents=parents,live_parent_readback_skipped=a.skip_live_parent_readback,source_artifact_recheck_passed=True,limits=p['limits'],entire_runner_and_monitor_functions_match_after_exact_label_substitution=True,readiness='No memory sample or warm runner invoked. Fresh6GiB admission after all metadata/endpoint reads remains authoritative in a separately granted attempt.',no_compile_proof_fifo_or_parent_mutation=True,scope=p['scope'],timing=p['timing'])
s=json.dumps(result,indent=2)+'\n'
if a.output:
 q=Path(a.output);assert not q.exists();q.write_text(s)
print(s,end='')
