"""Seal the explicit canonical issuance audit allowlist only."""
from pathlib import Path
import hashlib,json
O=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-g7-mat9-canonical-issuance-independent-v1')
def sha(b):return hashlib.sha256(b).hexdigest()
def raw(p):
 with Path(p).open('rb')as f:b=f.read(16*2**20+1)
 assert len(b)<=16*2**20
 return b
before=raw(O/'audit.py');after=raw(O/'audit-v2.py')
assert before.count(b'len(g)==26')==1 and after==before.replace(b'len(g)==26',b'len(g)==25')
assert sha(after)=='0e890687b7768d349113e2493ced1e8b8d0a5b95c92348dfa60540d7527274b6'
b=raw(O/'review.json');assert sha(b)=='e3ecadbb578a9f6d14420e4d0e0a27aa98825a14cf84801533f379ae8f881047'
j=json.loads(b);assert j['issuance_review_passed']is True and j['blocking_findings']==[] and j['check_count']==84 and j['negative_case_count']==43
failed=json.loads(raw(O/'attempt01-tool-return.json'));assert failed['result']['chunk_id']=='e137dd' and failed['result']['exit_code']==1
done=json.loads(raw(O/'review-tool-return.json'));assert done['result']['chunk_id']=='684c40' and done['result']['exit_code']==0
out=json.loads(done['result']['output']);assert out['review']=={'path':str(O/'review.json'),'sha256':sha(b),'bytes':len(b)}
active=j['checked_files'];offline=dict(j['offline_audit_checked_files'])
for p,h in {**active,**offline}.items():assert sha(raw(p))==h
own=['audit.py','audit-v2.py','attempt01-tool-return.json','review.json','review-tool-return.json','README.md','seal.py']
for name in own:offline[str(O/name)]=sha(raw(O/name))
assert len(active)==2 and len(offline)==32 and not(set(active)&set(offline))
def put(name,value):
 b=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with (O/name).open('xb')as f:f.write(b)
 return {'path':str(O/name),'sha256':sha(b),'bytes':len(b)}
limits={'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False,'canonical_records_written_by_this_audit':False,'operational_module_imported_or_executed':False,'complete_future_SC_or_phase_fit_established':False}
manifest=put('source-manifest.json',{'schema':'promotion_v13_g7_mat9_canonical_issuance_independent_manifest_v1','selected_review':out['review'],'selected_harness':{'path':str(O/'audit-v2.py'),'sha256':sha(after)},'canonical_peer':j['canonical_peer'],'canonical_root':j['canonical_root'],'checked_files':active,'offline_audit_checked_files':dict(sorted(offline.items())),'own_finite_files':own,'active_pin_count':2,'offline_audit_pin_count':32,'total_authenticated_pin_count':34,**limits})
freeze=put('freeze.json',{'schema':'promotion_v13_g7_mat9_canonical_issuance_independent_freeze_v1','source_manifest':manifest,'selected_review':out['review'],'issuance_review_passed':True,'checks':84,'negative_cases':43,'peer_map_count':28,'root_map_count':29,'preissuance_metadata_count':53,'prior_observation_metadata_count':35,'new_preissuance_audit_metadata_count':18,'active_pin_count':2,'offline_audit_pin_count':32,'total_authenticated_pin_count':34,'own_frozen_file_count_including_manifest_and_freeze':9,'trailing_tool_return':'seal-tool-return.json (outside self-hashing closure)',**limits})
print(json.dumps({'manifest':manifest,'freeze':freeze,'checks':84,'negative_cases':43,'total_authenticated_pin_count':34,'full_port_complete':False},sort_keys=True))
