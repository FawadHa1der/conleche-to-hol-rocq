"""Bounded read-only table21 warm metadata review; never invokes warm runner/FIFO."""
from pathlib import Path
import argparse,hashlib,json,re,subprocess,importlib.util
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args()
P=L/'hol-native-table21-warm-proposal-v1.json';assert sha(P)=='21972bb22e3c33580c5f3716847e1003c582ed019f8b7b2fd5294acc42506125';p=json.loads(P.read_text())
for f,h in p['pinned_files'].items():assert sha(f)==h,('pin',f)
assert p['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
runner=Path(p['runner']);assert sha(runner)==p['runner_sha256']=='041005fe94490097b4b0d27488505423f1c98428a16fea51f9d942ec6b90e8e0'
oldrunner=(L/'hol-native-relational11-warm-v1.py').read_text();assert runner.read_text()==oldrunner.replace('relational11','table21').replace('RELATIONAL11','TABLE21').replace('BASE64','RELATIONAL11').replace('closed_exports=22','closed_exports=122')
prebuild=L/'hol-native-table21-prebuild-review-v1.py';assert sha(prebuild)=='7489e5d54668f94a1227e4465404d71d165ef3afcca2b97fa1812ac312576c04'
r=subprocess.run([p['python'],str(prebuild)],check=True,capture_output=True,text=True,timeout=60);pre=json.loads(r.stdout);assert pre['units']==21 and pre['exports']==122 and pre['original_artifacts']==63
bp=json.loads((L/'hol-native-table21-build-proposal-v1.json').read_text());C=Path(p['build_receipt']);assert sha(C)==p['build_receipt_sha256']=='f50d488a8f1b96666b7b55583bdd7feca514e0e619e3cddc0b94b417f6a80bad';c=json.loads(C.read_text());assert c['status']=='native_table21_controls_built_not_executed';assert c['proposal_sha256']==pre['proposal_sha256'];assert len(c['commands'])==3
for x in c['commands']:assert x['passed']and x['exit_code']==0 and x['remaining_group']==[]and x['cleanup']==[]and x['guard_stop']is None and x['exception']is None
expected=dict(bp['expected_interface_crcs']);built={}
for x in c['new_source_outputs']:
 for k in ['source','cmo','cmi']:assert sha(x[k])==x[k+'_sha256']
 assert sha(x['compiled_source'])==x['source_sha256'];built[x['unit']]=x;expected[x['unit']]=x['self_crc']
assert len(built)==3
s=Path(built['Native_table21_export_audit']['compiled_source']).read_text();assert 'if hyp th <> [] || frees (concl th) <> [] then failwith' in s
sel=json.loads((L/'hol-native-table21-selection-v1.json').read_text());plan=json.loads((L/'hol-native-table21-control-plan-v1.json').read_text());old=json.loads(Path(p['old_checkpoint']).read_text());assert sha(p['old_checkpoint'])==p['old_checkpoint_sha256'];assert old['new_parent_identity']==p['old_parent_identity']==plan['old_parent_identity'];assert p['old_parent_identity']['pid']==77581 and len(old['new_baseline_units'])==199
B=Path(bp['build_directory']);I=R/'.proof-native/hol-restoration-v1/table21-original-v1';objects=[str(B/'native_table21_admission.cmo')]+[str(I/(x['native_name']+'.cmo'))for x in sel['records']]+[str(B/'native_table21_export_audit.cmo'),str(B/'native_table21_server.cmo')];assert p['load_objects']==objects and len(objects)==24
assert p['expected_exports']==[x['unit']+'.'+e for x in sel['records']for e in x['exports']];assert len(p['expected_exports'])==len(set(p['expected_exports']))==122
assert p['required_old_log_markers']==[m for x in sel['records']for m in x['original_markers']]
req='\t'.join(objects)+'\n';assert len(req.encode())==p['request_bytes']==3428 and hashlib.sha256(req.encode()).hexdigest()==p['request_sha256'];assert req.count('\n')==1
readerpath=Path(bp['object_reader']);spec=importlib.util.spec_from_file_location('reader',readerpath);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
forbidden=set(p['uninitialized_globals_excluded_from_load_requirements']);assert forbidden==set(bp['forbidden_required_initialized_globals'])and len(forbidden)==5
available=set(old['new_baseline_units'])-forbidden;pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);proofs={x['unit']:x for x in sel['records']};comparisons=0;loaded=[]
for f in objects:
 path=Path(f);raw=path.read_bytes();off=int.from_bytes(raw[12:16],'big');desc=reader.unit(reader.Decoder(raw[off:]).decode());u=desc['name'];required=set(desc['required_initializers']+desc['relocation_get_compunits'])
 if u in proofs:required|=set(proofs[u]['source_open_dependencies']+proofs[u]['historical_compiler_open_dependencies'])
 assert required<=available and not(required&forbidden),(u,sorted(required-available));imps={}
 for ext,pp in [('cmo',path),('cmi',path.with_suffix('.cmi'))]:
  text=subprocess.check_output([bp['ocamlobjinfo'],str(pp)],text=True,timeout=15);imps[ext]={name:h for h,name in pat.findall(text)}
  for name,h in imps[ext].items():assert expected[name]==h,(u,name);comparisons+=1
 assert imps['cmo'][u]==imps['cmi'][u]and not(forbidden&set(imps['cmo']));available.add(u);loaded.append(u)
assert sorted(available|forbidden)==p['expected_baseline_units']and len(p['expected_baseline_units'])==223
assert p['new_parent_uninitialized_globals_for_future_admission']==plan['future_uninitialized_globals']and len(plan['future_uninitialized_globals'])==6
# Exact accepted endpoint reader also authenticates five retained native parents,
# original22 source closure checks, old raw receipt and baseline; no FIFO/action.
r=subprocess.run([p['python'],p['queue_boundary_verifier']],check=True,capture_output=True,text=True,timeout=60);endpoint=json.loads(r.stdout);assert endpoint['baseline_units']==199 and endpoint['source_axioms']==3 and endpoint['idle']['new_parent']==p['old_parent_identity']
result={'status':'table21_warm_static_review_passed_no_warm_preflight_or_request','proposal_sha256':sha(P),'reviewer_sha256':sha(__file__),'pins':len(p['pinned_files']),'original_proof_units':21,'original_artifacts':63,'objects':24,'units_loaded_in_order':loaded,'expected_exports':122,'prospective_baseline_units':223,'request_bytes':3428,'self_import_crc_comparisons':comparisons,'direct_hypotheses_and_frees_audit':True,'three_control_compiler_exits_and_reaps_verified':True,'exact_old_parent':p['old_parent_identity'],'old_endpoint':endpoint,'original_metadata_review':pre,'limits':p['limits'],'readiness':'No memory observation or warm runner invoked here. Fresh6GiB admission remains authoritative in separately granted runtime attempt.','no_compile_proof_fifo_or_parent_action':True}
s=json.dumps(result,indent=2)+'\n'
if a.output:
 out=Path(a.output);assert not out.exists();out.write_text(s)
print(s,end='')
