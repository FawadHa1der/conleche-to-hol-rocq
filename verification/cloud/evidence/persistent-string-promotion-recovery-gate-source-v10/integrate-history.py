"""Source-only pin integration after the independently authored helper is fixed.

Does not load/execute the helper or inspect actual runtime inputs. Every replaced
draft already has an immutable exact copy in draft01.
"""
import argparse,ast,hashlib,json,pathlib
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v10';M=E/'persistent-string-promotion-boundary-builder-source-v5'
parser=argparse.ArgumentParser();parser.add_argument('--helper-sha256',required=True);args=parser.parse_args()
def sha(b):return hashlib.sha256(b).hexdigest()
def encode(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(p,h=None):
 b=p.read_bytes()
 if h is not None:assert sha(b)==h,str(p)
 return b
def assign(source,name,value):
 nodes=[n for n in ast.parse(source).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id==name]
 assert len(nodes)==1,(name,len(nodes));n=nodes[0];lines=source.splitlines(keepends=True);return ''.join(lines[:n.lineno-1])+name+' = '+repr(value)+'\n'+''.join(lines[n.end_lineno:])
def literals(source,names,namespace=None):
 ns={}if namespace is None else dict(namespace)
 nodes=[n for n in ast.parse(source).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in names]
 assert {n.targets[0].id for n in nodes}==set(names)
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<checked source literals>','exec'),ns);return ns
def defs(s):return {n.name:ast.dump(n,include_attributes=False)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}

manifest=json.loads(read(H/'draft01/manifest.json'));old={p:v['sha256']for p,v in manifest['files'].items()}
helper_path=H/'recovery_operational_v10.py';helper=read(helper_path,args.helper_sha256)
original=read(E/'persistent-string-promotion-recovery-gate-source-v9/recovery_operational_v9.py','bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204')
a,b=defs(original),defs(helper);assert set(a)<=set(b)
assert [k for k in a if a[k]!=b[k]]==['later_history'],'only original later_history may change'
specs=literals(helper,{'V10_TEMPLATE_SPECS'},{'E':str(E)})['V10_TEMPLATE_SPECS']
assert len(specs)==2
for p,h in specs:read(pathlib.Path(p),h)
plan_path=C/'persistent-string-promotion-launcher-candidate-v10.json';plan=json.loads(read(plan_path,old[str(plan_path)]))
plan['modules']['recovery']={'path':str(helper_path),'sha256':args.helper_sha256}
plan['source_inputs'][str(helper_path)]=args.helper_sha256
for p,h in specs:plan['source_inputs'][p]=h
for name,digest in [
 ('persistent-string-promotion-generation4-preservation-root-source-review-v1.json','d4b7c20165e6aacd349117b74aeb6b19c55865164c3dc8548e72d5c314682393'),
 ('persistent-string-promotion-generation4-preservation-root-source-review-v2.json','67d4c84b6e8ae3c197cf4621c175e8f3801aad53b257e1ba706e227d5de856f3'),
 ('persistent-string-promotion-generation4-preservation-independent-source-review-v2.json','d1bb6aec8f0b56deb3b13ff6bc3fdcc125d768df2fd14453b6dc6c530f815b59')]:
 plan['source_inputs'][str(C/name)]=digest
plan['accepted_design']['actual_null_session_history']='The exact preservation full11 branch checks real synchronous null or actual positive sessions with unchanged raw returns; null jobs are indexed by exact collection descriptors, never invented sessions. Integer-only historical predicates remain active.'
plan_raw=encode(plan);plan_sha=sha(plan_raw)

outer_path=E/'launch-persistent-string-promotion-actual-v10.py';outer=read(outer_path,old[str(outer_path)]).decode()
outer=assign(outer,'V7_PLAN_SHA',plan_sha);outer_sha=sha(outer.encode())
guard_path=E/'run-persistent-string-promotion-guard-v10.py';guard=read(guard_path,old[str(guard_path)]).decode()
guard=assign(guard,'V7_PLAN_SHA',plan_sha);guard=assign(guard,'V7_OUTER_SHA',outer_sha)
module_values=literals(guard,{'V7_MODULES'},{'CLOUD':C})['V7_MODULES'];module_values['recovery']=plan['modules']['recovery']
guard=assign(guard,'V7_MODULES',module_values);guard_sha=sha(guard.encode())
material_path=M/'materialize_boundary.draft.py';material=read(material_path,old[str(material_path)]).decode()
sources=literals(material,{'ROOT','CLOUD','E','SOURCES'})['SOURCES']
sources.update(plan=(str(plan_path),plan_sha),guard=(str(guard_path),guard_sha),outer=(str(outer_path),outer_sha),helper=(str(helper_path),args.helper_sha256))
assert sources['source_root'][1]is None and sources['source_peer'][1]is None
material=assign(material,'SOURCES',sources);material_sha=sha(material.encode())
for s in (outer,guard,material):ast.parse(s)
for p,raw in [(plan_path,plan_raw),(outer_path,outer.encode()),(guard_path,guard.encode()),(material_path,material.encode())]:
 assert sha(read(pathlib.Path(manifest['files'][str(p)]['retained_copy'])))==old[str(p)]
 p.write_bytes(raw)
conservation=json.loads(read(H/'conservation.json'));conservation['recovery']={'unchanged':[k for k in a if a[k]==b.get(k)],'changed':['later_history'],'added':[k for k in b if k not in a],'removed':[]}
with (H/'conservation-integrated.json').open('xb')as f:f.write(encode(conservation))
result={'schema':'persistent_string_promotion_v10_integrated_source_generation_v1','plan':{'path':str(plan_path),'sha256':plan_sha},'outer':{'path':str(outer_path),'sha256':outer_sha},'guard':{'path':str(guard_path),'sha256':guard_sha},'helper':plan['modules']['recovery'],'materializer_draft':{'path':str(material_path),'sha256':material_sha},'actual_anchor_reads_performed':False,'source_clearance_hashes_still_null':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with (H/'source-generation-integrated.json').open('xb')as f:f.write(encode(result))
print(json.dumps(result,sort_keys=True))
