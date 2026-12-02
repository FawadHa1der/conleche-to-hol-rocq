"""Read-only verification of the relational11 replay; no compiler/proof/queue/signals."""
from pathlib import Path
import argparse,hashlib,json,re,subprocess,importlib.util
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args()
P=L/'hol-native-relational11-warm-proposal-v1.json';assert sha(P)=='b87d74c9033981cfdf4ccc4fad3e59f011b8ee287296d1e0a309a733b6be5853';p=json.loads(P.read_text())
C=L/'hol-native-relational11-warm-attempt1-checkpoint.json';assert sha(C)=='9e1c4cc10906c83167f93ae6a16e61735b3c1369472b260db0d74b60c51aca35';c=json.loads(C.read_text())
for f,h in p['pinned_files'].items():assert sha(f)==h,('pin',f)
assert c['status']=='native_relational11_warm_ready_pending_independent_review' and c['child_actual_exit_verified']and c['new_parent_retained']
assert c['guard_stop']is None and c['exception']is None and c['cleanup']==[]
assert c['closed_exports']==22 and c['source_axioms']==3 and len(c['new_baseline_units'])==199
sel=json.loads((L/'hol-native-relational11-selection-v1.json').read_text());snapshot=R/'.proof-native/hol-restoration-v1/relational11-original-v1';sourceguards=[]
for row in sel['records']:
 receipt=Path(row['original_receipt']);assert sha(receipt)==row['original_receipt_sha256'];r=json.loads(receipt.read_text());u=row['unit'];stem=u[0].lower()+u[1:]
 expected_triple={'.ml':row['source_sha256'],'.cmo':row['object_sha256'],'.cmi':row['interface_sha256']};assert r['target_objects'][u]==expected_triple
 for ext,h in expected_triple.items():assert sha(snapshot/(stem+ext))==h
 source=Path(row['source_current_host']);assert sha(source)==row['source_sha256'];s=source.read_text();tail=s[s.rindex('let ()=List.iter'):]
 assert 'if hyp th<>[] || frees(concl th)<>[] then failwith' in tail and tail.rstrip().endswith(row['export_array']+';;')
 assert (u in r['module_exports'])==row['original_receipt_export_map_contains_unit']
 sourceguards.append({'unit':u,'both_empty_hypotheses_and_free_conclusion_variables_checked':True,'exports':row['exports']})
assert len(sel['records'])==11 and sum(len(x['exports'])for x in sourceguards)==22
bp=json.loads((L/'hol-native-relational11-build-proposal-v3.json').read_text());b=json.loads((L/'hol-native-relational11-build-attempt1-checkpoint.json').read_text());assert b['status']=='native_relational11_controls_built_not_executed';expected=dict(bp['expected_interface_crcs']);built={}
for command in b['commands']:
 assert command['passed']and command['exit_code']==0 and command['remaining_group']==[]and command['cleanup']==[]and command['exception']is None and command['guard_stop']is None
for row in b['new_source_outputs']:
 for k in ['source','cmo','cmi']:assert sha(row[k])==row[k+'_sha256']
 assert sha(row['compiled_source'])==row['source_sha256'];built[row['unit']]=row;expected[row['unit']]=row['self_crc']
assert len(built)==3
readerpath=L/'hol-native-cmo-metadata-reader-v1.py';spec=importlib.util.spec_from_file_location('reader',readerpath);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
objinfo=R/'.proof-native/opam/conleche-native/bin/ocamlobjinfo';pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
base=Path(p['old_session_directory'])/'baseline-units.txt';uninitialized=set(p['uninitialized_globals_excluded_from_load_requirements']);available=set(base.read_text().splitlines())-uninitialized;objects=[];crcs=0
opens={x['unit']:x['source_open_dependencies']for x in sel['records']}
for f in p['load_objects']:
 path=Path(f);raw=path.read_bytes();off=int.from_bytes(raw[12:16],'big');desc=reader.unit(reader.Decoder(raw[off:]).decode());unit=desc['name']
 required=set(desc['required_initializers']+desc['relocation_get_compunits']);assert required<=available,(unit,sorted(required-available));assert not(uninitialized&required)
 assert set(opens.get(unit,[]))<=available,(unit,'quotation/source-open initialization')
 imps={}
 for ext,pp in [('cmo',path),('cmi',path.with_suffix('.cmi'))]:
  text=subprocess.check_output([str(objinfo),str(pp)],text=True,timeout=15);imps[ext]={n:h for h,n in pat.findall(text)}
  for name,crc in imps[ext].items():assert expected[name]==crc,(unit,name,crc,expected.get(name));crcs+=1
 assert imps['cmo'][unit]==imps['cmi'][unit] and not(uninitialized&set(imps['cmo']))
 if unit in built:assert path==Path(built[unit]['cmo'])
 objects.append({'unit':unit,'cmo_sha256':sha(path),'cmi_sha256':sha(path.with_suffix('.cmi')),'self_crc':imps['cmo'][unit]});available.add(unit)
assert len(objects)==14 and sorted(available|uninitialized)==p['expected_baseline_units']
idle=L/'hol-native-relational11-idle-v1.py';assert sha(idle)=='a1348fa9a1781434d641bf016f929eeff3f27288bfcf0601c0afe769207fa2c3'
r=subprocess.run([p['python'],str(idle),'--checkpoint',str(C),'--checkpoint-sha256',sha(C)],check=True,capture_output=True,text=True,timeout=30);idle_result=json.loads(r.stdout);ancestors=[]
for stem,receipt,hashvalue in [('base32','hol-native-base32-warm-attempt1-checkpoint.json','eeb3c95aef092990ffe5d4acce347fe442458c3e8e4a16aac66c8d541fe99617'),('checker5','hol-native-checker5-warm-attempt3-checkpoint.json','5f64eb3c49e71937f377551fb3144a9bf3ad9c86e09c9fe542f1eb526b14d8ef')]:
 r=subprocess.run([p['python'],str(L/f'hol-native-{stem}-idle-v1.py'),'--checkpoint',str(L/receipt),'--checkpoint-sha256',hashvalue],check=True,capture_output=True,text=True,timeout=30);ancestors.append(json.loads(r.stdout))
write=c['request_write_state'];assert c['request_frame_complete']and write['offset']==c['request_bytes']==2116
pos=0
for x in write['calls']:
 assert x['offset']==pos and 0<x['count']<=x['requested']<=c['pipe_buf'];pos+=x['count']
assert pos==2116 and write['events']==[]
result={'status':'native_relational11_endpoint_read_only_recheck_passed','proposal_sha256':sha(P),'checkpoint_sha256':sha(C),'exact_pins':len(p['pinned_files']),'original_proof_units':11,'original_artifact_count':33,'objects':objects,'self_and_import_crc_comparisons':crcs,'ordered_closed_exports':22,'source_closure_guards':sourceguards,'baseline_units':199,'source_axioms':3,'idle':idle_result,'ancestors_idle':ancestors,'complete_write_ledger':write,'active_uninitialized_controller_units':p['new_parent_uninitialized_globals_for_future_admission'],'interface_only_boundary':p['interface_only_boundary'],'limitations':'Only first5 Forward17 roots restored. Remaining22 Forward17 roots, accepted-pass graph law, actual GraphRecKit and declaration fold remain open. New structural ledger is not historical encoded-conclusion comparison. Interface-only constraints do not load or admit the410 referenced implementations. No live proof/compiler/parent mutation.','read_only':True}
s=json.dumps(result,indent=2)+'\n'
if a.output:
 out=Path(a.output);assert not out.exists();out.write_text(s)
print(s,end='')
