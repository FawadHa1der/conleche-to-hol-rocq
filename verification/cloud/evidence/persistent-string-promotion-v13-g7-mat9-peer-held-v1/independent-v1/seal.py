"""Seal only this finite independent metadata review and its explicit inputs."""
from pathlib import Path
import hashlib,json
O=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-g7-mat9-peer-held-v1/independent-v1')
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):
    with Path(p).open('rb')as f:b=f.read(16*2**20+1)
    assert len(b)<=16*2**20
    return b
report_bytes=read(O/'review.json')
assert sha(report_bytes)=='6dc290f38a14212251e40155dae2802df013ef80328ab473e4e68cf72b0250a6'
report=json.loads(report_bytes)
assert report['review_passed']is True and report['blocking_findings']==[] and report['check_count']==69 and report['negative_case_count']==17
receipt=json.loads(read(O/'review-tool-return.json'))
assert receipt['result']['chunk_id']=='1291ab' and receipt['result']['exit_code']==0
stdout=json.loads(receipt['result']['output'])
assert stdout['review']=={'path':str(O/'review.json'),'sha256':sha(report_bytes),'bytes':len(report_bytes)}
active=report['checked_files'];offline=dict(report['offline_audit_checked_files'])
for p,h in {**active,**offline}.items():assert sha(read(p))==h
own=['review_held.py','review.json','review-tool-return.json','README.md','seal.py']
for name in own:offline[str(O/name)]=sha(read(O/name))
assert len(active)==1 and len(offline)==21 and not(set(active)&set(offline))
assert all('/persistent-string-promotion-v13-g7-mat9-peer-held-v1/source-manifest.json'not in p and '/persistent-string-promotion-v13-g7-mat9-peer-held-v1/freeze.json'not in p for p in offline)
def put(name,value):
    b=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with (O/name).open('xb')as f:f.write(b)
    return {'path':str(O/name),'sha256':sha(b),'bytes':len(b)}
limits={'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False,'canonical_records_written':False,'operational_module_imported_or_executed':False,'complete_future_SC_or_phase_fit_established':False,'parent_freeze_cycle_avoided':True}
manifest=put('source-manifest.json',{'schema':'promotion_v13_g7_mat9_held_peer_independent_manifest_v1','selected_review':stdout['review'],'candidate':report['candidate'],'checked_files':active,'offline_audit_checked_files':dict(sorted(offline.items())),'own_finite_files':own,'active_candidate_pin_count':1,'offline_audit_pin_count':21,'total_authenticated_pin_count':22,**limits})
freeze=put('freeze.json',{'schema':'promotion_v13_g7_mat9_held_peer_independent_freeze_v1','source_manifest':manifest,'selected_review':stdout['review'],'candidate':report['candidate'],'review_passed':True,'checks':69,'negative_cases':17,'candidate_runtime_map_count':28,'offline_provenance_count':7,'conditional_future_root_map_count':29,'active_candidate_pin_count':1,'offline_audit_pin_count':21,'total_authenticated_pin_count':22,'own_frozen_file_count_including_manifest_and_freeze':7,'trailing_tool_return':'seal-tool-return.json (outside self-hashing closure)',**limits})
print(json.dumps({'manifest':manifest,'freeze':freeze,'checks':69,'negative_cases':17,'total_authenticated_pin_count':22,'full_port_complete':False},sort_keys=True))
