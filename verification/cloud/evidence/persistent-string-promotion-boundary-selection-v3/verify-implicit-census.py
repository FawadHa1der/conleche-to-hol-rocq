"""Reproduce exhaustive legacy Snapshot callsite classification without executing validators."""
import ast,hashlib,json
from pathlib import Path
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence');H=E/'persistent-string-promotion-boundary-selection-v3'
def read(p,d):
 assert p.stat().st_size<=64*2**20;b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==d;return b
src=read(E/'launch-persistent-string-promotion-actual-v6.py','15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42');tree=ast.parse(src);defs={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
r=json.loads(read(H/'v6-implicit-callsite-census.json','64779d20456a42edc379f928076cc5a9d6144dcb23257d333c48b07d0bdcc3ec'))
reachable=set();pending=['verify_recipe','predecessors']
while pending:
 name=pending.pop()
 if name in reachable:continue
 reachable.add(name)
 pending.extend(c.func.id for c in ast.walk(defs[name])if isinstance(c,ast.Call)and isinstance(c.func,ast.Name)and c.func.id in defs)
rows=[];other_io=[]
for name,n in defs.items():
 for c in ast.walk(n):
  if not isinstance(c,ast.Call):continue
  if isinstance(c.func,ast.Attribute)and isinstance(c.func.value,ast.Name)and c.func.value.id=='snapshot':
   rows.append({'line':c.lineno,'function':name,'method':c.func.attr,'expression':ast.unparse(c),'reachable_from_prepare_legacy_roots':name in reachable,'positional_argument_count':len(c.args),'implicit_digest':c.func.attr in ('file','read','lines','json')and len(c.args)<2})
  elif name in reachable and ((isinstance(c.func,ast.Attribute)and c.func.attr in ('open','read','read_bytes','read_text','file','lines','lstat','stat','resolve','iterdir','glob','rglob'))or(isinstance(c.func,ast.Name)and c.func.id=='open')):
   other_io.append({'line':c.lineno,'expression':ast.unparse(c)})
assert sorted(rows,key=lambda x:x['line'])==r['all_snapshot_calls']
assert sorted(reachable)==r['reachable_pure_functions']and len(rows)==79
assert sum(x['reachable_from_prepare_legacy_roots']for x in rows)==69
assert [(x['function'],x['line'])for x in rows if x['reachable_from_prepare_legacy_roots']and x['implicit_digest']]==[('failed_native',245),('failed_promotion',326)]
assert not other_io
origin=E/'hol-remaining100-actual-launch-v6/preflight.json';originsha='ea24ca6d14d4c99c2b90da4b39700a5bf1ae6d9950996e4c28394bca976dd013';old=json.loads(read(origin,originsha))
for row in r['reachable_implicit_digest_calls']:assert row['historical_sha256']==old['checked_inputs'][row['path']]
# Confirm all original pins and every declared vector are preserved in successor; no root validator is run.
a=E/'persistent-string-promotion-boundary-selection-v2/attempt01/boundary-bindings.draft.json';oldbinding=json.loads(read(a,'4b3d9b5975b47d3fd8fbdeda3875a2437f2a0de7cefe9fda94e4ce1c695d58a3'))
newbinding=json.loads(read(H/'boundary-bindings.draft.json','da391aa7efbc0951cfa1f022ed60fa5fda9884b92cf782917e6b97352a5e3655'))
assert set(oldbinding)==set(newbinding)and len(newbinding)==17
assert all(newbinding['input_refs'][p]==d for p,d in oldbinding['input_refs'].items())
assert all(oldbinding[k]==newbinding[k]for k in oldbinding if k not in ('input_refs','recorded_utc'))
assert len(newbinding['post_disposition_jobs'])==2 and len(newbinding['input_refs'])==2833
result={'schema':'persistent_string_promotion_v6_implicit_closure_census_reproduction_v1','all_snapshot_calls':79,'reachable_snapshot_calls':69,'reachable_implicit_digest_calls':2,'missing_old_binding_implicit_paths':1,'direct_read_or_lines_calls':0,'other_reachable_physical_io_calls':other_io,'all_original2808_pins_preserved':True,'binding_only_changes':['input_refs','recorded_utc'],'post_disposition_jobs_unchanged':True,'new_input_count':2833,'no_validators_executed':True,'no_payloads_read':True,'proof_acceptance':False,'full_port_complete':False}
p=H/'implicit-census-reproduction.json';p.open('x').write(json.dumps(result,sort_keys=True,indent=2)+'\n');print(hashlib.sha256(p.read_bytes()).hexdigest())
