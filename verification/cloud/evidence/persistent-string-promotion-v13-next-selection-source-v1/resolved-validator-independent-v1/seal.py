"""Seal only this finite source-review packet; no actual target or selected reads."""
import hashlib,json
from pathlib import Path
P=Path(__file__).parent
names=['README.md','review.py','review-v2.py','review.json','attempt01-tool-return.json','attempt02-start-tool-return.json','attempt02-terminal-tool-return.json','seal.py']
false={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def rawref(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def put(name,obj):
 b=(json.dumps(obj,sort_keys=True,indent=2)+'\n').encode()
 with(P/name).open('xb')as f:f.write(b)
 return rawref(P/name)
review=json.loads((P/'review.json').read_bytes())
pins=dict(review['checked_files'])
for name in names:
 r=rawref(P/name);pins[r['path']]=r['sha256']
m=put('source-manifest.json',{'schema':'promotion_v13_resolved_validator_independent_manifest_v1','checked_files':dict(sorted(pins.items())),'own_packet_allowlist':names+['source-manifest.json','freeze.json','seal-tool-return.json'],'source_review_passed':True,'actual_declaration_validated':False,'offline_source_only':True,**false})
f=put('freeze.json',{'schema':'promotion_v13_resolved_validator_independent_freeze_v1','manifest':m,'review':rawref(P/'review.json'),'selected_test':rawref(P/'review-v2.py'),'source_review_passed':True,'checks':review['check_count'],'rejections':review['rejection_count'],'actual_declaration_validated':False,'no_runtime_authority':True,**false})
print(json.dumps({'manifest':m,'freeze':f,'pins':len(pins),**false},sort_keys=True))
