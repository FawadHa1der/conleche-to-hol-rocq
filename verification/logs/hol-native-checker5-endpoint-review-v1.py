"""Read-only endpoint recheck for the successful native checker5 restoration.
All object metadata commands are readers; no proof, compiler, FIFO or signal.
"""
from pathlib import Path
import argparse,hashlib,json,re,subprocess,importlib.util
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args()
P=L/'hol-native-checker5-warm-proposal-v4.json';assert sha(P)=='e85621d4082cf73e6011134d5885e62c612861b566c83e3e5ec8d76d168309d0';p=json.loads(P.read_text())
C=L/'hol-native-checker5-warm-attempt3-checkpoint.json';assert sha(C)=='5f64eb3c49e71937f377551fb3144a9bf3ad9c86e09c9fe542f1eb526b14d8ef';c=json.loads(C.read_text())
for f,h in p['pinned_files'].items():assert sha(f)==h,('pin',f)
assert c['status']=='native_checker5_warm_ready_pending_independent_review'
assert c['child_actual_exit_verified']and c['new_parent_retained']
assert c['guard_stop']is None and c['exception']is None and c['cleanup']==[]
assert c['closed_exports']==40 and c['source_axioms']==3 and len(c['new_baseline_units'])==83
orig=L/'hol-corrected-foundation-prelude-checkpoint.json';m=json.loads((L/'hol-native-checker5-metadata-v1.json').read_text());assert sha(orig)==m['receipt_sha256'];original=json.loads(orig.read_text())
assert original['exit_code']==0
for row in m['records']:
 for ext,f in row['paths'].items():
  assert sha(f)==row['sha256'][ext]==original['compiled_artifacts_sha256'][Path(f).name]
  if ext=='ml':
   assert sha(f)==original['build_snapshots_sha256'][Path(f).name]
   assert sha(R/'port/hol-light'/Path(f).name)==sha(f)
assert len(m['records'])==5
B3=L/'hol-native-checker5-build-proposal-v3.json';b3=json.loads(B3.read_text());expected=dict(b3['expected_interface_crcs'])
built={}
for file in ['hol-native-checker5-build-attempt3-checkpoint.json','hol-native-checker5-build-attempt4-checkpoint.json']:
 b=json.loads((L/file).read_text());assert b['status']=='native_checker5_controls_built_not_executed'
 for command in b['commands']:
  assert command['passed']and command['exit_code']==0 and command['remaining_group']==[]and command['cleanup']==[]and command['exception']is None and command['guard_stop']is None
 for row in b['new_source_outputs']:
  for k in ['source','cmo','cmi']:assert sha(row[k])==row[k+'_sha256']
  assert sha(row['compiled_source'])==row['source_sha256'];built[row['unit']]=row;expected[row['unit']]=row['self_crc']
readerpath=L/'hol-native-cmo-metadata-reader-v1.py';spec=importlib.util.spec_from_file_location('reader',readerpath);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
objinfo=R/'.proof-native/opam/conleche-native/bin/ocamlobjinfo';pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
base=Path(p['old_session_directory'])/'baseline-units.txt';available=set(base.read_text().splitlines())-{'Native_session_entry'};objects=[];crcs=0
for f in p['load_objects']:
 path=Path(f);raw=path.read_bytes();off=int.from_bytes(raw[12:16],'big');desc=reader.unit(reader.Decoder(raw[off:]).decode());unit=desc['name']
 required=set(desc['required_initializers']+desc['relocation_get_compunits']);assert required<=available,(unit,sorted(required-available));assert 'Native_session_entry' not in required
 imps={}
 for ext,pp in [('cmo',path),('cmi',path.with_suffix('.cmi'))]:
  text=subprocess.check_output([str(objinfo),str(pp)],text=True,timeout=15);imps[ext]={n:h for h,n in pat.findall(text)}
  for name,crc in imps[ext].items():assert expected[name]==crc,(unit,name,crc,expected.get(name));crcs+=1
 assert imps['cmo'][unit]==imps['cmi'][unit]
 assert 'Native_session_entry' not in imps['cmo']
 if unit in built:assert path==Path(built[unit]['cmo'])
 objects.append({'unit':unit,'cmo_sha256':sha(path),'cmi_sha256':sha(path.with_suffix('.cmi')),'self_crc':imps['cmo'][unit]});available.add(unit)
assert sorted(available|{'Native_session_entry'})==p['expected_baseline_units']
for checkpoint,expected_sha in [('hol-native-checker5-warm-attempt1-checkpoint.json','22a1124bf1551b0319aef8722a72b7b7b9356faf489e721147e2b2f2d1214342'),('hol-native-checker5-warm-attempt2-checkpoint.json','4bae08eb3d01de4706c28f39eeadd23ee005e968f26e22df9f6cf4ae9e8d6ade')]:
 file=L/checkpoint;assert sha(file)==expected_sha;failed=json.loads(file.read_text());assert failed['status']=='native_checker5_warm_failed_or_guarded'and not failed['new_parent_retained'];assert failed['remaining_authenticated_new_processes']==[]and not failed['old_active_file_exists'];assert sha(failed['target_log'])==failed['target_log_sha256']
idle=L/'hol-native-checker5-idle-v1.py';assert sha(idle)=='a0d832e7ad50fdb5646db2297ad7fab9cb60206bb740d91305f2a2ec73829bed'
r=subprocess.run([p['python'],str(idle),'--checkpoint',str(C),'--checkpoint-sha256',sha(C)],check=True,capture_output=True,text=True,timeout=30);idle_result=json.loads(r.stdout)
result={'status':'native_checker5_endpoint_read_only_recheck_passed','proposal_sha256':sha(P),'checkpoint_sha256':sha(C),'exact_pins':len(p['pinned_files']),'original_proof_units':5,'original_artifact_triples':15,'objects':objects,'self_and_import_crc_comparisons':crcs,'ordered_closed_exports':40,'baseline_units':83,'source_axioms':3,'idle':idle_result,'preserved_failed_warm_attempts':2,'active_uninitialized_controller_units':['Native_session_entry','Native_checker5_server'],'limitation':'Original reduced-checker prerequisites only. New structural conclusion ledger is not a comparison to old encoded conclusions; final source-faithful parser/graph/fold endpoint still open.','read_only':True}
s=json.dumps(result,indent=2)+'\n'
if a.output:
 out=Path(a.output);assert not out.exists();out.write_text(s)
print(s,end='')
