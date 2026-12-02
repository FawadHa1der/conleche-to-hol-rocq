from pathlib import Path
import json,hashlib,importlib.util,time,re
L=Path('/work/port/verification/logs');C=Path('/tmp/hol-native-semantic-dependency-catalog-v1.json');d=json.loads(C.read_text());catalog=d['catalog'];assert not d['conflicts']
readerpath=Path('/tmp/hol-native-semantic-cmo-reader-v1.py');spec=importlib.util.spec_from_file_location('reader',readerpath);r=importlib.util.module_from_spec(spec);spec.loader.exec_module(r)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();available=set(json.loads(Path('/tmp/hol-native-semantic-roots-v1.json').read_text())['available']);inputs=json.loads(Path('/tmp/hol-native-semantic-roots-v1.json').read_text());descs={};errors=[];checked={};source_edges={};graphs={};start=time.monotonic()
def get(n):
 if n in descs:return descs[n]
 e=catalog[n];p=Path(e['object']);raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==e['object_sha256'],('object changed',n)
 off=int.from_bytes(raw[12:16],'big');v=r.unit(r.Decoder(raw[off:]).decode());assert v['name']==n
 if 'descriptor'in e:assert v==e['descriptor'],('descriptor changed',n)
 source=Path(e['source']);assert e['source_sha256']and sha(source)==e['source_sha256'],('source changed',n,str(source))
 source_edges[n]=sorted(set(re.findall(r'^\s*open\s+([A-Z][A-Za-z0-9_]*)\s*;;',source.read_text(),re.M)))
 checked[n]={'object':str(p),'sha256':e['object_sha256'],'bytes':len(raw),'source':str(source),'source_sha256':e['source_sha256']};descs[n]=v;return v
for label,roots in inputs['roots'].items():
 seen=set();active=set();order=[];missing=set();fresh=[]
 def visit(n):
  if n in available or n in seen:return
  if n not in catalog:missing.add(n);return
  assert n not in active,('cycle',n);active.add(n)
  v=get(n);deps=sorted(set(v['required_initializers']+v['relocation_get_compunits']+source_edges[n]))
  for dep in deps:visit(dep)
  active.remove(n);seen.add(n);order.append(n)
 for n in roots:visit(n)
 fresh=[n for n in order if n in inputs['fresh_excluded']]
 graphs[label]={'roots':roots,'missing_required_globals':sorted(missing),'topological_order':order,'unit_count':len(order),'fresh_excluded':fresh,'sealed_replay_order':[n for n in order if n not in inputs['fresh_excluded']]}
result={'status':'read_only_required_global_dependency_closure_not_proof_or_admission','catalog_sha256':sha(C),'roots_sha256':sha('/tmp/hol-native-semantic-roots-v1.json'),'reader_sha256':sha(readerpath),'native_available_units':len(available),'graphs':graphs,'descriptors':descs,'source_open_dependencies':source_edges,'current_objects_rehashed':checked,'seconds':round(time.monotonic()-start,3),'limitation':'Runtime initializer/get-global plus exact source-open initialization closure. Separate original source/CMI/CRC/source-export receipt admission and actual load order audit still required. Parser fresh source providers are conservative text-derived roots, not compiled fresh required globals.','no_proof_or_compiler':True,'all_parents_untouched':True}
out=Path('/tmp/hol-native-semantic-closure-v2.json');out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({'sha256':sha(out),'objects_read':len(checked),'bytes_read':sum(x['bytes']for x in checked.values()),'seconds':result['seconds'],'graphs':{k:{x:v[x]for x in ['unit_count','missing_required_globals','fresh_excluded']}for k,v in graphs.items()}},indent=2))
