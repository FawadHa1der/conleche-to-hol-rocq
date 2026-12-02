"""Bounded read-only exact56 warm review. Never invokes warm runner or FIFO."""
from pathlib import Path
import argparse,hashlib,json,re,subprocess,importlib.util,ast
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args()
P=L/'hol-native-checked-parts56-warm-proposal-v1.json';assert sha(P)=='5aa49ae14ee62f73f61bfb6f902d8e968208506f096e2391ec7ef21b6120dec2';p=json.loads(P.read_text())
for f,h in p['pinned_files'].items():assert sha(f)==h,('pin',f)
assert p['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
runner=Path(p['runner']);assert sha(runner)==p['runner_sha256']=='da880344faed45ff49a921ba41c2abe651450b2a1c37b31037626cfaaacfcb38'
oldrunner=(L/'hol-native-table21-warm-v1.py').read_text();assert runner.read_text()==oldrunner.replace('table21','checked_parts56').replace('hol-native-checked_parts56-','hol-native-checked-parts56-').replace('TABLE21','CHECKED PARTS56').replace('RELATIONAL11','TABLE21').replace('closed_exports=122','closed_exports=250')
# AST comparison of all function bodies includes the complete writer, fresh
# identity/presence checks, both process groups and authenticated cleanup.
normal=runner.read_text().replace('checked_parts56','table21').replace('hol-native-checked-parts56-','hol-native-table21-').replace('TABLE21','RELATIONAL11').replace('CHECKED PARTS56','TABLE21').replace('closed_exports=250','closed_exports=122')
assert ast.dump(ast.parse(normal),include_attributes=False)==ast.dump(ast.parse(oldrunner),include_attributes=False)
prebuild=L/'hol-native-checked-parts56-prebuild-review-v2.py';assert sha(prebuild)=='486aad85158a7697ac6b848c265c93e6d46e68854e6ca9b8d00ddccdbf717c85'
r=subprocess.run([p['python'],str(prebuild)],check=True,capture_output=True,text=True,timeout=180);pre=json.loads(r.stdout);assert pre['units']==56 and pre['exports']==250 and pre['original_artifacts']==168
bp=json.loads((L/'hol-native-checked-parts56-build-proposal-v1.json').read_text());C=Path(p['build_receipt']);assert sha(C)==p['build_receipt_sha256']=='308d1d96270f44d448a3038e68e9c18310d4545f76bf196017906f1ff2b634d2';c=json.loads(C.read_text());assert c['status']=='native_checked_parts56_controls_built_not_executed' and c['proposal_sha256']==pre['proposal_sha256'];assert len(c['commands'])==len(c['new_source_outputs'])==3
for x,n in zip(c['commands'],bp['new_sources']):
 assert x['command']==n['command']
 assert x['passed'] and x['exit_code']==0 and x['remaining_group']==[] and x['cleanup']==[] and x['guard_stop']is None and x['exception']is None
 assert x['group_rss_cap_kib']==1048576 and x['prelaunch_free_floor_kib']==6291456 and x['deadline_seconds']==30
 assert sha(x['log'])==x['log_sha256']
expected=dict(bp['expected_interface_crcs']);built={}
readerpath=Path(bp['object_reader']);spec=importlib.util.spec_from_file_location('reader',readerpath);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
for x,n in zip(c['new_source_outputs'],bp['new_sources']):
 assert x['unit']==n['unit'] and x['source']==n['source'] and x['source_sha256']==n['source_sha256']
 for k in ['source','cmo','cmi']:assert sha(x[k])==x[k+'_sha256']
 assert sha(x['compiled_source'])==x['source_sha256']
 raw=Path(x['cmo']).read_bytes();desc=reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode());assert desc==x['descriptor'] and desc['name']==x['unit']
 assert x['unit']not in expected or expected[x['unit']]==x['self_crc'];expected[x['unit']]=x['self_crc'];built[x['unit']]=x
assert len(built)==3
s=Path(built['Native_checked_parts56_export_audit']['compiled_source']).read_text();assert 'if hyp th <> [] || frees (concl th) <> [] then failwith' in s
sel=json.loads((L/'hol-native-checked-parts56-selection-v1.json').read_text());plan=json.loads((L/'hol-native-checked-parts56-control-plan-v1.json').read_text());old=json.loads(Path(p['old_checkpoint']).read_text());assert sha(p['old_checkpoint'])==p['old_checkpoint_sha256'];assert old['new_parent_identity']==p['old_parent_identity']==plan['old_parent_identity'];assert p['old_parent_identity']['pid']==87910 and len(old['new_baseline_units'])==223
for k in ['old_session_directory','request_directory','new_session_directory','nonce']:assert p[k]==plan[k]
B=Path(bp['build_directory']);I=R/'.proof-native/hol-restoration-v1/checked-parts56-original-v1'
objects=[str(B/'native_checked_parts56_admission.cmo')]+[str(I/(x['native_name']+'.cmo'))for x in sel['records']]+[str(B/'native_checked_parts56_export_audit.cmo'),str(B/'native_checked_parts56_server.cmo')];assert p['load_objects']==objects and len(objects)==59
assert p['expected_exports']==[x['unit']+'.'+e for x in sel['records']for e in x['exports']];assert len(p['expected_exports'])==len(set(p['expected_exports']))==250
assert p['required_old_log_markers']==[m for x in sel['records']for m in x['original_markers']]
req='\t'.join(objects)+'\n';assert len(req.encode())==p['request_bytes']==8929 and hashlib.sha256(req.encode()).hexdigest()==p['request_sha256'];assert req.count('\n')==1
forbidden=set(p['uninitialized_globals_excluded_from_load_requirements']);assert forbidden==set(bp['forbidden_required_initialized_globals']) and len(forbidden)==6
available=set(old['new_baseline_units'])-forbidden;pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);proofs={x['unit']:x for x in sel['records']};comparisons=0;loaded=[];details=[]
for f in objects:
 path=Path(f);raw=path.read_bytes();desc=reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode());u=desc['name'];required=set(desc['required_initializers']+desc['relocation_get_compunits'])
 if u in proofs:required|=set(proofs[u]['source_open_dependencies']+proofs[u]['historical_compiler_open_dependencies'])
 assert required<=available and not(required&forbidden),(u,sorted(required-available));imps={}
 for ext,pp in [('cmo',path),('cmi',path.with_suffix('.cmi'))]:
  text=subprocess.check_output([bp['ocamlobjinfo'],str(pp)],text=True,timeout=15);imps[ext]={name:h for h,name in pat.findall(text)}
  for name,h in imps[ext].items():assert expected[name]==h,(u,name);comparisons+=1
 assert imps['cmo'][u]==imps['cmi'][u] and not(forbidden&set(imps['cmo']))
 if u in built:assert imps['cmo']==built[u]['imports'] and imps['cmo'][u]==built[u]['self_crc']
 available.add(u);loaded.append(u);details.append({'unit':u,'self_crc':imps['cmo'][u],'required_initialized_units':sorted(required),'cmo_sha256':sha(path),'cmi_sha256':sha(path.with_suffix('.cmi'))})
assert sorted(available|forbidden)==p['expected_baseline_units'] and len(p['expected_baseline_units'])==282
assert p['new_parent_uninitialized_globals_for_future_admission']==plan['future_uninitialized_globals'] and len(plan['future_uninitialized_globals'])==7
assert not set(sel['excluded_later_units'])&set(loaded)
# Accepted endpoint verifier authenticates all six retained native parents,
# raw122 closure ledger, unchanged3 axioms and the exact Table21 queue boundary.
r=subprocess.run([p['python'],p['queue_boundary_verifier']],check=True,capture_output=True,text=True,timeout=120);endpoint=json.loads(r.stdout);assert endpoint['baseline_units']==223 and endpoint['source_axioms']==3 and endpoint['idle']['new_parent']==p['old_parent_identity']
for stop in p['preserved_prelaunch_stops']:assert sha(stop['checkpoint'])==stop['sha256']
result={'status':'checked_parts56_warm_static_review_passed_no_warm_preflight_or_request','proposal_sha256':sha(P),'reviewer_sha256':sha(__file__),'pins':len(p['pinned_files']),'original_proof_units':56,'original_artifacts':168,'objects':59,'units_loaded_in_order':loaded,'object_details':details,'expected_exports':250,'prospective_baseline_units':282,'request_bytes':8929,'self_import_crc_comparisons':comparisons,'direct_hypotheses_and_frees_audit':True,'three_control_compiler_exits_and_reaps_verified':True,'build_receipt_sha256':sha(C),'exact_old_parent':p['old_parent_identity'],'old_endpoint':endpoint,'original_metadata_review':pre,'limits':p['limits'],'runner_entire_ast_matches_accepted_after_exact_cohort_substitutions':True,'readiness':'No memory observation or warm runner invoked. Fresh6GiB admission after metadata remains authoritative in a separately granted attempt.','no_compile_proof_fifo_or_parent_action':True,'scope':p['scope'],'timing':p['timing']}
s=json.dumps(result,indent=2)+'\n'
if a.output:
 out=Path(a.output);assert not out.exists();out.write_text(s)
print(s,end='')
