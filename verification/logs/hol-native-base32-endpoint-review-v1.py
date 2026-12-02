"""Read-only endpoint recheck for the successful native base32 restoration.
All object metadata commands are readers; no proof, compiler, FIFO or signal.
"""
from pathlib import Path
import argparse,hashlib,json,re,subprocess,importlib.util
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args()
P=L/'hol-native-base32-warm-proposal-v1.json';assert sha(P)=='94dff264ce79919f8539cc8aa46218b4b2d8fa8e1876f16d44e47590a84d29e9';p=json.loads(P.read_text())
C=L/'hol-native-base32-warm-attempt1-checkpoint.json';assert sha(C)=='eeb3c95aef092990ffe5d4acce347fe442458c3e8e4a16aac66c8d541fe99617';c=json.loads(C.read_text())
for f,h in p['pinned_files'].items():assert sha(f)==h,('pin',f)
assert c['status']=='native_base32_warm_ready_pending_independent_review'
assert c['child_actual_exit_verified']and c['new_parent_retained']
assert c['guard_stop']is None and c['exception']is None and c['cleanup']==[]
assert c['closed_exports']==440 and c['source_axioms']==3 and len(c['new_baseline_units'])==118
orig=L/'hol-corrected-foundation-prelude-checkpoint.json';m=json.loads((L/'hol-native-base32-metadata-v1.json').read_text());snapshot=json.loads((L/'hol-native-base32-snapshot-v1.json').read_text());assert sha(orig)==snapshot['original_receipt_sha256'];original=json.loads(orig.read_text())
assert original['exit_code']==0
for row in m['records']:
 for ext,f in row['paths'].items():
  assert sha(f)==row['sha256'][ext]==original['compiled_artifacts_sha256'][Path(f).name]
  if ext=='ml':
   assert sha(f)==original['build_snapshots_sha256'][Path(f).name]
   assert sha(R/'port/hol-light'/Path(f).name)==sha(f)
assert len(m['records'])==32
B3=L/'hol-native-base32-audit-build-proposal-v1.json';b3=json.loads(B3.read_text());expected=dict(b3['expected_interface_crcs'])
built={}
for file in ['hol-native-base32-control-build-attempt1-checkpoint.json','hol-native-base32-audit-build-attempt1-checkpoint.json']:
 b=json.loads((L/file).read_text());assert b['status']in ['native_base32_controls_built_not_executed','native_base32_audit_built_not_executed']
 for command in b['commands']:
  assert command['passed']and command['exit_code']==0 and command['remaining_group']==[]and command['cleanup']==[]and command['exception']is None and command['guard_stop']is None
 for row in b['new_source_outputs']:
  for k in ['source','cmo','cmi']:assert sha(row[k])==row[k+'_sha256']
  assert sha(row['compiled_source'])==row['source_sha256'];built[row['unit']]=row;expected[row['unit']]=row['self_crc']
readerpath=L/'hol-native-cmo-metadata-reader-v1.py';spec=importlib.util.spec_from_file_location('reader',readerpath);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
objinfo=R/'.proof-native/opam/conleche-native/bin/ocamlobjinfo';pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
base=Path(p['old_session_directory'])/'baseline-units.txt';uninitialized={'Native_session_entry','Native_checker5_server'};available=set(base.read_text().splitlines())-uninitialized;objects=[];crcs=0
for f in p['load_objects']:
 path=Path(f);raw=path.read_bytes();off=int.from_bytes(raw[12:16],'big');desc=reader.unit(reader.Decoder(raw[off:]).decode());unit=desc['name']
 required=set(desc['required_initializers']+desc['relocation_get_compunits']);assert required<=available,(unit,sorted(required-available));assert not (uninitialized & required)
 imps={}
 for ext,pp in [('cmo',path),('cmi',path.with_suffix('.cmi'))]:
  text=subprocess.check_output([str(objinfo),str(pp)],text=True,timeout=15);imps[ext]={n:h for h,n in pat.findall(text)}
  for name,crc in imps[ext].items():assert expected[name]==crc,(unit,name,crc,expected.get(name));crcs+=1
 assert imps['cmo'][unit]==imps['cmi'][unit]
 assert not (uninitialized & set(imps['cmo']))
 if unit in built:assert path==Path(built[unit]['cmo'])
 objects.append({'unit':unit,'cmo_sha256':sha(path),'cmi_sha256':sha(path.with_suffix('.cmi')),'self_crc':imps['cmo'][unit]});available.add(unit)
assert sorted(available|uninitialized)==p['expected_baseline_units']
idle=L/'hol-native-base32-idle-v1.py';assert sha(idle)=='8e5775b8907e2a7ab24ae1b5b02c842bbfd5826081e01a0ca9d89d4f07a47a1d'
r=subprocess.run([p['python'],str(idle),'--checkpoint',str(C),'--checkpoint-sha256',sha(C)],check=True,capture_output=True,text=True,timeout=30);idle_result=json.loads(r.stdout)
ancestor=subprocess.run([p['python'],str(L/'hol-native-checker5-idle-v1.py'),'--checkpoint',str(L/'hol-native-checker5-warm-attempt3-checkpoint.json'),'--checkpoint-sha256','5f64eb3c49e71937f377551fb3144a9bf3ad9c86e09c9fe542f1eb526b14d8ef'],check=True,capture_output=True,text=True,timeout=30)
ancestor_result=json.loads(ancestor.stdout)
result={'status':'native_base32_endpoint_read_only_recheck_passed','proposal_sha256':sha(P),'checkpoint_sha256':sha(C),'exact_pins':len(p['pinned_files']),'original_proof_units':32,'original_artifact_triples':96,'objects':objects,'self_and_import_crc_comparisons':crcs,'ordered_closed_exports':440,'baseline_units':118,'source_axioms':3,'idle':idle_result,'base32_failed_warm_attempts':0,'ancestor_idle':ancestor_result,'active_uninitialized_controller_units':['Native_session_entry','Native_checker5_server','Native_base32_server'],'limitation':'Original corrected-base modules23..54 only. New structural conclusion ledger is not a comparison to old encoded conclusions; final source-faithful parser/graph/fold endpoint still open.','read_only':True}
s=json.dumps(result,indent=2)+'\n'
if a.output:
 out=Path(a.output);assert not out.exists();out.write_text(s)
print(s,end='')
