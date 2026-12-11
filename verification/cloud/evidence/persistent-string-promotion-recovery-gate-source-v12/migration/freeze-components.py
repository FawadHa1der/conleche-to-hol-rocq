"""Freeze finite source and retained metadata only; never payload or runtime."""
import ast,hashlib,json
from pathlib import Path
H=Path(__file__).parent;C=H.parents[2]
def digest(b):return hashlib.sha256(b).hexdigest()
def encode(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
selected=H/'source_migration_v12.draft02.py';raw=selected.read_bytes();assert digest(raw)=='520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0'
old=C/'evidence/persistent-string-promotion-recovery-gate-source-v11/source_migration.py';base=old.read_bytes();assert digest(base)=='acd8f18fc7a561196bc0b4eec6b6198732d0200230f62afc998695c94ff7417f'and raw.startswith(base)
for a in ast.parse(base).body:
 if isinstance(a,(ast.FunctionDef,ast.ClassDef)):
  b=next(n for n in ast.parse(raw).body if isinstance(n,type(a))and n.name==a.name)
  assert ast.get_source_segment(base.decode(),a)==ast.get_source_segment(raw.decode(),b)
files={};sizes={}
for p in sorted(H.iterdir()):
 if p.is_file():b=p.read_bytes();files[str(p)]=digest(b);sizes[str(p)]=len(b)
for name,key in [('core-fixture-results-v2.json','checked_source_metadata'),('static-fixture-results.json','checked_source_metadata'),('conservation-v2.json','checked_source_metadata')]:
 report=json.loads((H/name).read_text())
 for p,h in report[key].items():
  path=Path(p)
  if path.is_relative_to(H):continue
  assert path.is_relative_to(C) and path.suffix in ('.json','.py','.md')
  b=path.read_bytes();assert digest(b)==h,(p,h,digest(b));files[p]=h;sizes[p]=len(b)
manifest={'schema':'promotion_v12_migration_component_manifest_v1','files':files,'file_sizes':sizes,'file_count':len(files),'total_bytes':sum(sizes.values()),'selected_source':{'path':str(selected),'sha256':digest(raw)},'proof_acceptance':False,'full_port_complete':False}
mp=H/'component-manifest.json'
with mp.open('xb')as f:f.write(encode(manifest))
freeze={'schema':'promotion_v12_migration_component_freeze_v1','manifest':{'path':str(mp),'sha256':digest(mp.read_bytes())},'migration':manifest['selected_source'],'unchanged_v11_prefix_sha256':digest(base),'core_checks':32,'static_checks':74,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
fp=H/'component-freeze.json'
with fp.open('xb')as f:f.write(encode(freeze))
print(json.dumps({'migration':freeze['migration'],'manifest_sha256':freeze['manifest']['sha256'],'freeze_sha256':digest(fp.read_bytes()),'files':len(files),'bytes':sum(sizes.values()),'checks':106,'full_port_complete':False},sort_keys=True))
