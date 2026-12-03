from pathlib import Path
import json,hashlib,re,subprocess
R=Path.cwd();P=R/'port';L=P/'verification/logs';sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
cat=json.loads((L/'hol-native-semantic-dependency-catalog-v1.json').read_text())['catalog'];ar=json.loads((L/'hol-native-static32-artifact-review-v1.json').read_text());units=ar['conservative_partition'][-1]['units'];missing=ar['conservative_partition'][-1]['catalog_missing_historical_interface_fields'];bylower={u.lower():u for u in units}
# Search only archived checkpoints, then require a complete triple bound to the exact known source and CMO.
args=['rg','-il','--glob','*checkpoint.json']
for u in units:args+=['-e',u]
args += [str(L)]
cp=subprocess.run(args,text=True,capture_output=True,check=False);assert cp.returncode in [0,1]
files=sorted(cp.stdout.splitlines());evidence={u:[]for u in units};candidates={u:[]for u in units};scanned=[]
def nameunit(s):return bylower.get(Path(str(s)).name.split('.')[0].lower())
def hashvalue(v):
 if isinstance(v,str)and re.fullmatch('[0-9a-f]{64}',v):return v
 if isinstance(v,dict):return v.get('sha256')
def walk(d,path,file):
 if isinstance(d,dict):
  # Unit-keyed exact extension triple, e.g. objects/target_objects.
  if path and(u:=nameunit(path[-1]))and '.cmi'in d:
   v={ext:hashvalue(d.get(ext))for ext in ['.ml','.cmo','.cmi']}
   candidates[u].append(dict(receipt=file,field=path,triple=v))
   if v['.ml']==cat[u]['source_sha256']and v['.cmo']==cat[u]['object_sha256']and v['.cmi']:
    evidence[u].append(dict(receipt=file,field=path,format='unit_extension_triple',triple=v))
  # Flat path/stem maps of exact bytes, with case-normalized suffixes only for lookup.
  keyed={str(k).lower():k for k in d}
  for k in d:
   if isinstance(k,str)and k.lower().endswith('.cmi')and(u:=nameunit(k)):
    stem=k[:-4];v={ext:hashvalue(d.get(keyed.get((stem+ext).lower())))for ext in ['.ml','.cmo','.cmi']}
    candidates[u].append(dict(receipt=file,field=path+[k],triple=v))
    if v['.ml']==cat[u]['source_sha256']and v['.cmo']==cat[u]['object_sha256']and v['.cmi']:
     evidence[u].append(dict(receipt=file,field=path,keys={ext:keyed[(stem+ext).lower()]for ext in v},format='flat_artifact_hash_map',triple=v))
  for k,v in d.items():
   if isinstance(v,(dict,list)):walk(v,path+[k],file)
 elif isinstance(d,list):
  for i,v in enumerate(d):
   if isinstance(v,(dict,list)):walk(v,path+[i],file)
for f in files:
 q=Path(f);d=json.loads(q.read_text());rel=str(q.relative_to(P));scanned.append(dict(path=rel,sha256=sha(q),bytes=q.stat().st_size));walk(d,[],rel)
result=dict(status='bounded_original_checkpoint_cmi_evidence_search_metadata_only',searched_glob='port/verification/logs/*checkpoint.json',search_case_insensitive_units=units,files=scanned,evidence=evidence,candidates=candidates,limitation='Candidate matches are not admitted by name. Evidence rows require exact original source/CMO hash equality in the same explicit artifact triple. Live file bytes, ABI/import closure, original receipt success/log provenance still require verification before any load.')
q=Path('/tmp/native-static17-cmi-search-v1.json');assert not q.exists();q.write_text(json.dumps(result,indent=2)+'\n')
print('scanned',len(files),'bytes',sum(r['bytes']for r in scanned))
for u in units:print(u,'exacttriple',len(evidence[u]),'unique CMI',sorted({x['triple']['.cmi']for x in evidence[u]}),'first',evidence[u][0]['receipt']if evidence[u]else None)
