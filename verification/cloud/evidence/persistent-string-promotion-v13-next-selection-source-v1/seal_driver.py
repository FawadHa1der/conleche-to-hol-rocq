"""Seal finite offline standalone driver source packet only."""
import hashlib,json
from pathlib import Path
O=Path(__file__).parent.resolve()
def enc(x):return (json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def put(name,value):
 p=O/name;b=enc(value)
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
source=O/'driver.draft01.py';raw=source.read_bytes();tests=json.loads((O/'driver-test-results.json').read_bytes())
assert hashlib.sha256(raw).hexdigest()=='aa4cd4168912fed092d74d610d6ede943490f9fbebd482fda865981a2d040eaf'
assert tests['source']=={'path':str(source),'sha256':hashlib.sha256(raw).hexdigest()}and tests['source_tests_passed']is True and tests['check_count']==96 and tests['semantic_rejection_count']==49
names=['fixed.json','driver.draft01.py','author_driver_standalone.py','test_driver_standalone.py','driver-test-results.json','driver-author-tool-return.json','driver-tests-start.json','driver-tests-terminal.json','DRIVER_CONTRACT.md','seal_driver.py','build.draft03.py','static.draft01.py']
pins={str(O/name):hashlib.sha256((O/name).read_bytes()).hexdigest()for name in names}
fixed=json.loads((O/'fixed.json').read_bytes())
for v in fixed.values():
 b=Path(v['path']).read_bytes();assert hashlib.sha256(b).hexdigest()==v['sha256'];pins[v['path']]=v['sha256']
manifest=put('driver-source-manifest.json',{'schema':'promotion_v13_retry_standalone_driver_source_manifest_v1','selected_source':tests['source'],'checked_files':dict(sorted(pins.items())),'own_packet_allowlist':names,'offline_audit_only':True,'root_records_issued':False,'actual_target_writes':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=put('driver-source-freeze.json',{'schema':'promotion_v13_retry_standalone_driver_source_freeze_v1','manifest':manifest,'selected_source':tests['source'],'manifest_pin_count':len(pins),'source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'pins':len(pins),'source_only':True,'actual_target_writes':False},sort_keys=True))
