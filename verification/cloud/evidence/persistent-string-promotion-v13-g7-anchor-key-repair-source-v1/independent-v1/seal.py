"""Seal this finite independent source-only diagnosis packet."""
import hashlib,json
from pathlib import Path
P=Path(__file__).parent
names=['README.md','review.py','review.json','tool-return.json','seal.py']
F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def ref(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def put(name,value):
 b=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode()
 with(P/name).open('xb')as f:f.write(b)
 return ref(P/name)
review=json.loads((P/'review.json').read_bytes());pins=dict(review['checked_files'])
for name in names:
 r=ref(P/name);pins[r['path']]=r['sha256']
m=put('source-manifest.json',{'schema':'promotion_v13_g7_anchor_key_independent_manifest_v1','checked_files':dict(sorted(pins.items())),'own_packet_allowlist':names+['source-manifest.json','freeze.json','seal-tool-return.json'],'source_diagnosis_passed':True,'full_canonical_module_executed':False,'proof_credit':False,**F})
f=put('freeze.json',{'schema':'promotion_v13_g7_anchor_key_independent_freeze_v1','manifest':m,'review':ref(P/'review.json'),'checks':review['check_count'],'rejections':review['rejection_count'],'expected_one_key_candidate_sha256':review['predicted_single_key_candidate_sha256'],'original_key_error_reproduced':True,'corrected_extracted_helper_passed':True,'provider_stub_only':True,'runtime_admission':False,'proof_credit':False,**F})
print(json.dumps({'manifest':m,'freeze':f,'pins':len(pins),**F},sort_keys=True))
