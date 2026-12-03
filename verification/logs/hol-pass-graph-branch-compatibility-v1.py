from pathlib import Path
import json,hashlib,subprocess,re
R=Path('/work/port');L=R/'verification/logs';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
boot=L/'hol-decoder-ctor-complete-warm-checkpoint.json';assert sha(boot)=='1b1b38d9cd19ca072dc66d542bfa8dbb50e48215660f6f22506650197e609283'
baseline=json.loads(boot.read_text());loaded=set(baseline['baseline_units']);chain=[];p=boot
while True:
 j=json.loads(p.read_text());chain.append((p,j));n=j.get('bootstrap_checkpoint',j.get('previous_checkpoint',j.get('common_checkpoint')))
 if not n:break
 key='bootstrap_checkpoint' if 'bootstrap_checkpoint'in j else 'previous_checkpoint'if'previous_checkpoint'in j else'common_checkpoint';p=R/n;assert sha(p)==j[key+'_sha256']
objects={};errors=[];sources={}
for cp,j in reversed(chain):
 for n,e in j.get('source_object_inputs',{}).items():
  objects[n]=(Path(e['object']),e['object_sha256'],str(cp.relative_to(R)));sources[n]=(Path(e['source']),e['source_sha256'])
 for fn,e in j.get('files',{}).items():
  if fn.endswith('.cmo'):
   n=Path(fn).stem;n=n[:1].upper()+n[1:]
   if n in j.get('loaded_additions',[]):
    objects[n]=(Path(fn),e['sha256'],str(cp.relative_to(R)))
    se=j['files'].get(str(Path(fn).with_suffix('.ml')))
    if se:sources[n]=(Path(fn).with_suffix('.ml'),se['sha256'])
 for e in j.get('fresh_compilations',[]):
  obj=Path(e['command'][-1]).with_suffix('.cmo');objects[e['unit']]=(obj,e['files']['.cmo']['sha256'],str(cp.relative_to(R)));sources[e['unit']]=(obj.with_suffix('.ml'),e['source_sha256'])
 for e in j.get('source_receipts',[]):
  objects[e['unit']]=(Path(e['object']),e['object_sha256'],str(cp.relative_to(R)));sources[e['unit']]=(Path(e['source']),e['source_sha256'])
cache={}
def info(p):
 if str(p)not in cache:cache[str(p)]=subprocess.check_output(['ocamlobjinfo',str(p)],text=True)
 return cache[str(p)]
def imports(p):return {n:c for c,n in re.findall(r'^\s*([0-9a-f]{32})\s+(\w+)$',info(p),re.M)}
known={};origin={};conflicts=[]
def add(n,c,where):
 if n not in loaded:return
 if n in known and known[n]!=c:conflicts.append({'unit':n,'expected':known[n],'observed':c,'first_origin':origin[n],'second_origin':where})
 else:known[n]=c;origin[n]=where
kernel=Path('/tmp/conleche-field-debug/kernel');assert sha(kernel)==baseline['kernel_sha256']
for n,c in imports(kernel).items():add(n,c,'exact pinned kernel')
for n,(obj,h,cp)in objects.items():
 if n not in loaded:continue
 if not obj.exists()or sha(obj)!=h:errors.append({'unit':n,'object':str(obj),'reason':'baseline object does not match receipt','receipt':cp});continue
 if n in sources:
  src,sh=sources[n]
  if not src.exists()or sha(src)!=sh:errors.append({'unit':n,'source':str(src),'reason':'baseline source does not match receipt','receipt':cp});continue
 for dep,crc in imports(obj).items():add(dep,crc,cp+':'+str(obj))
d=Path('/tmp/hol-actual-pass-graph-induction-discovery.json');a=json.loads(d.read_text());queued={};self_conflicts=[]
for n,e in a['files'].items():
 obj=Path(e['object'])
 for ext,h in e['files'].items():assert sha(obj.with_suffix(ext))==h,(n,ext,'discovery changed')
 ii=imports(obj);ci=imports(obj.with_suffix('.cmi'))
 if n not in ii or ci.get(n)!=ii[n]:self_conflicts.append({'unit':n,'object_crc':ii.get(n),'interface_crc':ci.get(n)})
 queued[n]=ii.get(n)
unknown={};cross=[]
for n,e in a['files'].items():
 for dep,crc in imports(Path(e['object'])).items():
  expect=queued.get(dep,known.get(dep))
  if expect is not None and expect!=crc:cross.append({'unit':n,'import':dep,'expected':expect,'observed':crc})
  elif expect is None and dep in loaded:unknown.setdefault(dep,[]).append(n)
dependency_map={}
for n,e in a['files'].items():
 oi=info(Path(e['object']));deps=set(oi.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split());deps.update(re.findall(r'^open ([A-Z][A-Za-z0-9_]*)\s*;;',(R/e['source']).read_text(),re.M));dependency_map[n]=sorted(deps)
result={'status':'metadata_only_no_proof_or_warm_authorization','bootstrap':str(boot.relative_to(R)),'bootstrap_sha256':sha(boot),'lineage':[{'path':str(p.relative_to(R)),'sha256':sha(p)}for p,j in chain],'baseline_unit_count':len(loaded),'authenticated_baseline_object_count':len(objects),'known_baseline_interface_count':len(known),'baseline_artifact_errors':errors,'baseline_crc_conflicts':conflicts,'queued_unit_count':len(queued),'queued_self_interface_conflicts':self_conflicts,'cross_import_conflicts':cross,'unresolved_baseline_interfaces':unknown,'discovery_sha256':sha(d),'queued_dependencies':dependency_map,'inherited_limit':'Original historical CMI byte hashes remain unavailable where the baseline receipts say so. Exact sealed CMO imports establish interface CRC evidence; this does not recover historical CMI files or replace final fresh integrated replay.'}
out=Path('/tmp/hol-pass-graph-branch-compatibility.json');out.write_text(json.dumps(result,indent=2)+'\n')
print('BASELINE',len(loaded),'objects',len(objects),'known interfaces',len(known),'errors',len(errors),'internal CRC conflicts',len(conflicts))
print('QUEUED',len(queued),'self conflicts',len(self_conflicts),'cross conflicts',len(cross),'unresolved baseline interfaces',len(unknown));print('REPORT',sha(out))
for key in ['baseline_artifact_errors','baseline_crc_conflicts','queued_self_interface_conflicts','cross_import_conflicts']:
 if result[key]:print(key,json.dumps(result[key][:6]))
if unknown:print('UNKNOWN',sorted(unknown))
