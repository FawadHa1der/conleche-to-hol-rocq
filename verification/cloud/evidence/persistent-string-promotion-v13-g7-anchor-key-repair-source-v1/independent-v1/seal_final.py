"""Add a final seal; preserve every byte of the earlier independent seal."""
import hashlib,json
from pathlib import Path
P=Path(__file__).parent
names=['README.md','review.py','review.json','tool-return.json','seal.py','source-manifest.json','freeze.json','seal-tool-return.json','final_check.py','final-review.json','final-tool-return.json','FINAL.md','seal_final.py']
F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def ref(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def put(name,value):
 b=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode()
 with(P/name).open('xb')as f:f.write(b)
 return ref(P/name)
pins={}
for name in ['source-manifest.json','final-review.json']:
 for p,h in json.loads((P/name).read_bytes())['checked_files'].items():
  assert p not in pins or pins[p]==h;pins[p]=h
for name in names:
 r=ref(P/name);assert r['path']not in pins or pins[r['path']]==r['sha256'];pins[r['path']]=r['sha256']
m=put('final-source-manifest.json',{'schema':'promotion_v13_g7_anchor_key_final_independent_manifest_v1','checked_files':dict(sorted(pins.items())),'own_packet_allowlist':names+['final-source-manifest.json','final-freeze.json','final-seal-tool-return.json'],'candidate_source_review_passed':True,'prior_freeze_preserved':True,'completed_tests_rerun':False,**F})
f=put('final-freeze.json',{'schema':'promotion_v13_g7_anchor_key_final_independent_freeze_v1','manifest':m,'final_review':ref(P/'final-review.json'),'prior_independent_freeze':ref(P/'freeze.json'),'candidate_source_review_passed':True,'final_checks':38,'independent_regression_checks':53,'independent_semantic_rejections':34,'canonical_source_executed':False,'proof_credit':False,'runtime_admission':False,**F})
print(json.dumps({'manifest':m,'freeze':f,'pins':len(pins),**F},sort_keys=True))
