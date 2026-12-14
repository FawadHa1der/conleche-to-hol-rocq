"""Seal finite offline later-stage source evidence; no authority or placement."""
import hashlib,json
from pathlib import Path
O=Path(__file__).parent.resolve()
def enc(x):return (json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def put(name,value):
 p=O/name;b=enc(value)
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
source=O/'build.draft03.py';raw=source.read_bytes();tests=json.loads((O/'staged03-test-results.json').read_bytes())
assert hashlib.sha256(raw).hexdigest()=='087c1d68b99a85766c0a03f0abae0d74f4e6f92575b2f3df120d132851fd9903'
assert tests['source']=={'path':str(source),'sha256':hashlib.sha256(raw).hexdigest()}and tests['source_tests_passed']is True and tests['check_count']==252 and tests['semantic_rejection_count']==171
names=['fixed.json','build.draft01.py','build.draft02.py','build.draft03.py','author_staged02.py','author_staged03.py','author_test_staged03.py','test_staged02_attempt01.py','test_staged02.py','test_staged03.py','staged02-test-results.json','staged03-test-results.json','staged02-author-tool-return.json','staged02-tests-attempt01-tool-return.json','staged02-tests-attempt02-start.json','staged02-tests-attempt02-poll01.json','staged02-tests-attempt02-terminal.json','staged03-author-tool-return.json','staged03-test-author-tool-return.json','staged03-tests-start.json','staged03-tests-terminal.json','STAGED_CONTRACT.md','seal_staged.py','static.draft01.py','static-test-results.json','static-source-manifest.json','static-source-freeze.json']
pins={str(O/name):hashlib.sha256((O/name).read_bytes()).hexdigest()for name in names}
fixed=json.loads((O/'fixed.json').read_bytes());config=json.loads(Path(fixed['configuration']['path']).read_bytes())
refs=list(fixed.values())+list(config['known_source_anchors'].values())+list(config['pending_pre_selection_descriptors'].values())
for v in refs:
 b=Path(v['path']).read_bytes();assert hashlib.sha256(b).hexdigest()==v['sha256'];assert v['path']not in pins or pins[v['path']]==v['sha256'];pins[v['path']]=v['sha256']
manifest=put('staged-source-manifest.json',{'schema':'promotion_v13_retry_staged_source_manifest_v1','selected_source':tests['source'],'checked_files':dict(sorted(pins.items())),'own_packet_allowlist':names,'offline_audit_only':True,'independent_source_review_pending':True,'root_records_issued':False,'actual_target_writes':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=put('staged-source-freeze.json',{'schema':'promotion_v13_retry_staged_source_freeze_v1','manifest':manifest,'selected_source':tests['source'],'manifest_pin_count':len(pins),'source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'pins':len(pins),'source_only':True,'actual_target_writes':False},sort_keys=True))
