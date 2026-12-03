"""Read-only exact original-interface evidence check; no artifact admission or build."""
from pathlib import Path
import json,hashlib,argparse,re
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
P=L/'hol-native-static17-interface-provenance-v1.json';assert sha(P)=='3e8b78ce24c4bdc4769e909c2e6cb842cecaaa16505c4937e10f9108f01d37e9';p=json.loads(P.read_text())
for f,h in p['pinned_files'].items():assert sha(f)==h
cat=json.loads((L/'hol-native-semantic-dependency-catalog-v1.json').read_text())['catalog'];counts={'recovered':0,'recorded':0,'missing':0}
for r in p['units']:
 u=r['unit'];c=cat[u];assert c['source_sha256']==r['source_sha256']and c['object_sha256']==r['object_sha256']and c['interface_sha256']==r['catalog_interface_sha256']
 e=r['original_cmi_evidence']
 if e:
  q=R/'port'/e['receipt'];assert sha(q)==e['receipt_sha256'];d=json.loads(q.read_text())
  for k in e['field']:d=d[k]
  if e['format']=='unit_extension_triple':triple={k:d[k]for k in ['.ml','.cmo','.cmi']}
  elif e['format']=='flat_artifact_hash_map':triple={ext:d[key]for ext,key in e['keys'].items()}
  else:
   assert e['format']=='named_source_object_interface_record'and d['unit']==u;triple={'.ml':d['source_sha256'],'.cmo':d['object_sha256'],'.cmi':d['interface_sha256']}
  assert triple==e['triple']=={'.ml':r['source_sha256'],'.cmo':r['object_sha256'],'.cmi':r['original_cmi_sha256']}
  counts['recovered'if r['catalog_interface_sha256']is None else'recorded']+=1
 else:
  assert r['original_cmi_sha256']is None and u=='Source_stored_ctor_parameters';counts['missing']+=1
 source=R/'port/hol-light'/(u[0].lower()+u[1:]+'.ml');assert sha(source)==r['source_sha256'];text=source.read_text();array=re.findall(r'let\s+(\w+_theorems)\s*=\s*\[(.*?)\];;',text,re.S);assert len(array)==1 and array[0][0]==r['export_array'];pairs=re.findall(r'"([A-Z0-9_]+)"\s*,\s*([A-Z0-9_]+)',array[0][1]);assert all(a==b for a,b in pairs)and[a for a,b in pairs]==r['exports']
 assert sha(r['original_log'])==r['original_log_sha256'];log=Path(r['original_log']).read_text();assert all(log.count(m)==1 for m in r['original_markers'])
assert counts=={'recovered':14,'recorded':2,'missing':1}
result=dict(status='later17_original_interface_evidence_fields_rechecked_no_admission',manifest_sha256=sha(P),reviewer_sha256=sha(__file__),exact_pins=len(p['pinned_files']),units=17,counts=counts,remaining_original_cmi_gap='Source_stored_ctor_parameters',current_cmi_bytes_or_self_import_crc_not_yet_admitted=True,no_compiler_proof_fifo_or_parent_action=True)
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args();s=json.dumps(result,indent=2)+'\n'
if a.output:
 out=Path(a.output);assert not out.exists();out.write_text(s)
print(s,end='')
