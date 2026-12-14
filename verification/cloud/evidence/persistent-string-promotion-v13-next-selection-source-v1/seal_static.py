"""Seal only the finite first-stage offline source packet; never place targets."""
import hashlib,json
from pathlib import Path
O=Path(__file__).parent.resolve()
def enc(x):return (json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def put(n,x):
 p=O/n
 with p.open('xb')as f:f.write(enc(x))
 return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
source=O/'static.draft01.py';raw=source.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='695e35f4caaa3fe43a9dd710ccc212c19ff1c2ff901013a59a1bea705dae10f7'
ns={'__name__':'_source_only_static_seal'};exec(compile(raw,str(source),'exec'),ns)
metadata={v['path']:Path(v['path']).read_bytes()for v in ns['FIXED'].values()}
files,report=ns['build_static'](metadata)
tests=json.loads((O/'static-test-results.json').read_bytes())
assert tests['source_tests_passed']is True and tests['check_count']==193
assert tests['source']['sha256']==hashlib.sha256(raw).hexdigest()
assert tests['held_output_descriptors']=={p:{'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}for p,b in files.items()}
put('static-conservation.json',report)
names=['fixed.json','static.draft01.py','test_static.py','static-test-results.json','static-source-tool-return.json','static-tests-tool-return.json','STATIC_CONTRACT.md','seal_static.py','static-conservation.json']
pins={str(O/n):hashlib.sha256((O/n).read_bytes()).hexdigest()for n in names}
for p,h in report['checked_source_metadata'].items():
 assert p not in pins or pins[p]==h
 pins[p]=h
manifest=put('static-source-manifest.json',{'schema':'promotion_v13_retry_static_source_manifest_v1','selected_source':tests['source'],'checked_files':dict(sorted(pins.items())),'own_packet_allowlist':names,'held_outputs':tests['held_output_descriptors'],'offline_audit_only':True,'concrete_planner_clearance_issued':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=put('static-source-freeze.json',{'schema':'promotion_v13_retry_static_source_freeze_v1','manifest':manifest,'selected_source':tests['source'],'manifest_pin_count':len(pins),'source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'pins':len(pins),'held_outputs':tests['held_output_descriptors'],'source_only':True,'actual_target_writes':False},sort_keys=True))
