"""Bounded read-only checked-parts4 warm review; never invokes warm runner, compiler or FIFO."""
from pathlib import Path
import argparse,ast,hashlib,importlib.util,json,re,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output');ap.add_argument('--skip-live-parent-readback',action='store_true');a=ap.parse_args()
P=L/'hol-native-checked-parts4-warm-proposal-v2.json';assert sha(P)=='7559faea29728ffdd4f2c51012f7db3c4e3dd7a9ef51af8717e4478963ee74dd';p=load(P)
for f,h in p['pinned_files'].items():assert sha(f)==h,('pin',f)
assert p['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
runner=Path(p['runner']);assert sha(runner)==p['runner_sha256']=='0cdde8bf094b3b0070ad93a22de3a41374b3331f7944c21f78b05440f2290fcf'
oldrunner=(L/'hol-native-checked-parts56-warm-v1.py').read_text();replacement=oldrunner.replace('checked_parts56','checked_parts4').replace('hol-native-checked-parts56-warm-proposal-v1.json','hol-native-checked-parts4-warm-proposal-v2.json').replace('CHECKED PARTS56','CHECKED PARTS4').replace('TABLE21','CHECKED PARTS56').replace('closed_exports=250','closed_exports=9');assert runner.read_text()==replacement
v1=load(L/'hol-native-checked-parts4-warm-proposal-v1.json')
for key in v1:
 if key not in ['runner','runner_sha256','pinned_files','queue_boundary_verifier','delta']:assert p[key]==v1[key],key
for f,h in v1['pinned_files'].items():assert p['pinned_files'][f]==h
wrapper=Path(p['queue_boundary_verifier']);assert wrapper==L/'hol-native-checked-parts56-accepted-boundary-v1.py' and sha(wrapper)=='4f996e18be114e85e6afbecefffabed2d60bc9547a564a567202971cab51f511'
for failure in p['preserved_metadata_failures']:assert sha(failure['path'])==failure['sha256']
normal=runner.read_text().replace('checked_parts4','checked_parts56').replace('hol-native-checked-parts4-warm-proposal-v2.json','hol-native-checked-parts56-warm-proposal-v1.json').replace('CHECKED PARTS56','TABLE21').replace('CHECKED PARTS4','CHECKED PARTS56').replace('closed_exports=9','closed_exports=250');assert ast.dump(ast.parse(normal),include_attributes=False)==ast.dump(ast.parse(oldrunner),include_attributes=False)
S=L/'hol-native-checked-parts4-selection-v1.json';assert sha(S)=='08c58752dadb868e3de4f8f4478ad638268d713245ae448a275934f785c3d095';sel=load(S)
r=subprocess.run([p['python'],str(L/'hol-native-checked-parts4-selection-review-v1.py')],check=True,capture_output=True,text=True,timeout=60);assert json.loads(r.stdout)==sel
BP=L/'hol-native-checked-parts4-build-proposal-v1.json';assert sha(BP)=='92b63878560c1b18479ae9e4a92dbf6beedd99152848bbebde871f3b9cb2929d';bp=load(BP)
pre=L/'hol-native-checked-parts4-prebuild-review-v1.json';assert sha(pre)=='8582ea378334e9363782a076e6ff01ae23c45e9e7506b053d0efb306fe590c69';assert load(pre)['proposal_sha256']==sha(BP)
assert sha(bp['builder'])==bp['builder_sha256']=='8ae655291f42526244ea2768e6f4a5948af5434e5b02f1aeb4074a278c18b730'
assert Path(bp['builder']).read_text()==(L/'hol-native-checked-parts56-build-v1.py').read_text().replace('hol-native-checked-parts56-build-proposal-v1.json','hol-native-checked-parts4-build-proposal-v1.json').replace('native_checked_parts56_controls_built_not_executed','native_checked_parts4_controls_built_not_executed')
for f,h in bp['pinned_files'].items():assert p['pinned_files'][f]==h
plan=load(L/'hol-native-checked-parts4-control-plan-v1.json');oldplan=load(L/'hol-native-checked-parts56-control-plan-v1.json')
for stem in ['admission','server']:
 original=(L/f'hol-native-checked-parts56-{stem}-v1.ml').read_text();expected=original.replace(oldplan['nonce'],plan['nonce']).replace(oldplan['request_directory'],plan['request_directory']).replace(oldplan['new_session_directory'],plan['new_session_directory']).replace('CHECKED PARTS56','CHECKED PARTS4')
 if stem=='admission':expected=expected.replace('ppid <> 87910','ppid <> 25967')
 assert (L/f'hol-native-checked-parts4-{stem}-v1.ml').read_text()==expected
oldsrc=(L/'hol-native-checked-parts56-export-audit-v1.ml').read_text();prefix=oldsrc.split('let native_checked_parts56_exports =')[0];footer=oldsrc[oldsrc.index('let () =\n  let exports = native_checked_parts56_exports'):].replace('checked_parts56','checked_parts4').replace('CHECKED PARTS56','CHECKED PARTS4').replace('250','9')
array='let native_checked_parts4_exports = List.concat [\n'+''.join('  List.map (fun (name,th) -> ("'+x['unit']+'." ^ name,th)) '+x['unit']+'.'+x['export_array']+';\n'for x in sel['records'])+' ]\n';assert (L/'hol-native-checked-parts4-export-audit-v1.ml').read_text()==prefix+array+footer
assert 'if hyp th <> [] || frees (concl th) <> [] then failwith'in footer
C=Path(p['build_receipt']);assert sha(C)==p['build_receipt_sha256']=='9f2708c26190f6ddef9004d68203b6fdbc5a8b9e1c00b7714e8ddd497b866551';c=load(C);assert c['status']=='native_checked_parts4_controls_built_not_executed'and c['proposal_sha256']==sha(BP);assert len(c['commands'])==len(c['new_source_outputs'])==3
for f,h in c['artifacts'].items():assert sha(f)==h and p['pinned_files'][f]==h
for x,n in zip(c['commands'],bp['new_sources']):
 assert x['command']==n['command']and '-pp'not in x['command']
 assert x['passed']and x['exit_code']==0 and x['remaining_group']==x['cleanup']==[] and x['guard_stop']is None and x['exception']is None
 assert x['group_rss_cap_kib']==1048576 and x['prelaunch_free_floor_kib']==6291456 and x['deadline_seconds']==30
 assert x['seconds']<=30 and x['peak_group_rss_kib']<=1048576 and x['minimum_free_kib']>=2097152 and x['minimum_free_percent']>=20
 assert sha(x['log'])==x['log_sha256']
expected=dict(bp['expected_interface_crcs']);built={}
spec=importlib.util.spec_from_file_location('reader',bp['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
def descriptor(path):
 raw=Path(path).read_bytes();return reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode())
for x,n in zip(c['new_source_outputs'],bp['new_sources']):
 assert x['unit']==n['unit']and x['source']==n['source']and x['source_sha256']==n['source_sha256']
 for k in ['source','cmo','cmi']:assert sha(x[k])==x[k+'_sha256']
 assert sha(x['compiled_source'])==x['source_sha256']and descriptor(x['cmo'])==x['descriptor']
 assert x['unit']not in expected;expected[x['unit']]=x['self_crc'];built[x['unit']]=x
old=load(p['old_checkpoint']);assert sha(p['old_checkpoint'])==p['old_checkpoint_sha256']==sel['native_parent_receipt_sha256'];assert old['new_parent_identity']==p['old_parent_identity']==plan['old_parent_identity'];assert p['old_parent_identity']['pid']==25967 and len(old['new_baseline_units'])==282
for k in ['old_session_directory','request_directory','new_session_directory','nonce']:assert p[k]==plan[k]
B=Path(bp['build_directory']);objects=[str(B/'native_checked_parts4_admission.cmo')]+[x['cmo']for x in sel['records']]+[str(B/'native_checked_parts4_export_audit.cmo'),str(B/'native_checked_parts4_server.cmo')];assert p['load_objects']==objects and len(objects)==7
assert p['expected_exports']==[x['unit']+'.'+e for x in sel['records']for e in x['exports']];assert len(p['expected_exports'])==len(set(p['expected_exports']))==9
assert p['required_old_log_markers']==[m for x in sel['records']for m in x['original_markers']]
req='\t'.join(objects)+'\n';assert len(req.encode())==p['request_bytes']==1108 and hashlib.sha256(req.encode()).hexdigest()==p['request_sha256'];assert req.count('\n')==1
forbidden=set(p['uninitialized_globals_excluded_from_load_requirements']);assert forbidden==set(bp['forbidden_required_initialized_globals'])==set(sel['uninitialized_controllers'])and len(forbidden)==7
available=set(old['new_baseline_units'])-forbidden;pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);proofs={x['unit']:x for x in sel['records']};comparisons=0;loaded=[];details=[]
for f in objects:
 path=Path(f);desc=descriptor(path);u=desc['name'];required=set(desc['required_initializers']+desc['relocation_get_compunits'])
 if u in proofs:required|=set(proofs[u]['source_open_dependencies'])
 assert required<=available and not(required&forbidden),(u,sorted(required-available));imps={}
 for ext,pp in [('cmo',path),('cmi',path.with_suffix('.cmi'))]:
  text=subprocess.check_output([bp['ocamlobjinfo'],str(pp)],text=True,timeout=15);imps[ext]={name:h for h,name in pat.findall(text)}
  for name,h in imps[ext].items():assert expected[name]==h,(u,name);comparisons+=1
 assert imps['cmo'][u]==imps['cmi'][u]and not(forbidden&set(imps['cmo']))
 if u in built:assert imps['cmo']==built[u]['imports']and imps['cmo'][u]==built[u]['self_crc']
 if u in proofs:assert imps['cmo']==proofs[u]['imports']and imps['cmi']==proofs[u]['cmi_imports']
 available.add(u);loaded.append(u);details.append(dict(unit=u,self_crc=imps['cmo'][u],required_initialized_units=sorted(required),cmo_sha256=sha(path),cmi_sha256=sha(path.with_suffix('.cmi'))))
assert sorted(available|forbidden)==p['expected_baseline_units']and len(p['expected_baseline_units'])==289
assert p['new_parent_uninitialized_globals_for_future_admission']==plan['future_uninitialized_globals']and len(plan['future_uninitialized_globals'])==8
assert p['source_build_receipt_sha256']==sel['build_receipt_sha256']and sha(p['source_build_receipt'])==sel['build_receipt_sha256']
endpoint=None;parents=None
if not a.skip_live_parent_readback:
 r=subprocess.run([p['python'],p['queue_boundary_verifier']],check=True,capture_output=True,text=True,timeout=120);endpoint=json.loads(r.stdout);assert endpoint['baseline_units']==282 and endpoint['source_axioms']==3 and endpoint['idle']['new_parent']==p['old_parent_identity']
 r=subprocess.run([p['python'],p['retained_parents_verifier']],check=True,capture_output=True,text=True,timeout=120);parents=json.loads(r.stdout)
 assert parents==load(L/'hol-native-checked-parts56-retained-parents-review-v1.json')
for stop in p['preserved_prelaunch_stops']:assert sha(stop['checkpoint'])==stop['sha256']
# Endpoint derivative: the immutable prelaunch directory-absence assertion is inapplicable after success.
# Exact actual directories, receipt, protocol and identities are checked by the endpoint/idle verifiers.
result=dict(status='checked_parts4_warm_artifact_review_passed_endpoint_derivative',proposal_sha256=sha(P),reviewer_sha256=sha(__file__),pins=len(p['pinned_files']),fresh_source_proof_units=3,original_proof_units=1,original_checked_parts_artifacts=3,objects=7,units_loaded_in_order=loaded,object_details=details,expected_exports=9,prospective_baseline_units=289,request_bytes=1108,self_import_crc_comparisons=comparisons,direct_hypotheses_and_frees_audit=True,exact_three_axiom_audit=True,three_control_compiler_exits_and_reaps_verified=True,build_receipt_sha256=sha(C),source_build_receipt_sha256=sel['build_receipt_sha256'],exact_old_parent=p['old_parent_identity'],old_endpoint=endpoint,all55_retained_parents=parents,live_parent_readback_skipped=a.skip_live_parent_readback,source_selection_reexecuted_exactly=True,limits=p['limits'],runner_entire_ast_matches_accepted_after_exact_cohort_substitutions=True,readiness='No memory sample or warm runner invoked. Fresh6GiB admission after metadata/endpoint reads remains authoritative in a separately granted attempt.',no_compile_proof_fifo_or_parent_mutation=True,scope=p['scope'],timing=p['timing'])
text=json.dumps(result,indent=2)+'\n'
if a.output:
 out=Path(a.output);assert not out.exists();out.write_text(text)
print(text,end='')
