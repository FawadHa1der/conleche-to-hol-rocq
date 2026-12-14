"""Seal actual MAT9 byte and finite map reviews without parent-manifest cycles."""
import hashlib,json
from pathlib import Path
I=Path(__file__).parent;pins={}
def read(p,h=None):
    with Path(p).open('rb')as f:b=f.read(16*2**20+1)
    actual=hashlib.sha256(b).hexdigest()
    assert len(b)<=16*2**20 and(h is None or actual==h)
    assert str(p)not in pins or pins[str(p)]==actual
    pins[str(p)]=actual;return b
records=[('review.json','2a13f37f3f0b1683391b8aae375a2169aa30e6e99fcde7003817faa36bfb4a67'),('actual-input-review.json','735b66ddcb87c24759b842d4e2dc7b6162246a5dbff68c8cb402c187e7256f94'),('review-map-scope.json','4b76425373f8051a0dfa8b78066dbb0abfbe0fffe016a1e02f35a32ece8a980e')]
docs=[]
for name,h in records:
    d=json.loads(read(I/name,h));docs.append(d)
    for field in['checked_files','offline_audit_checked_files']:
        for p,sha in d[field].items():read(p,sha)
own=['check_actual_inputs.py','actual-input-review.json','actual-input-tool-return.json','review_actual_source.py','review.json','review-tool-return.json','review_map_scope.py','review-map-scope.json','map-scope-initial-tool-return.json','map-scope-terminal-tool-return.json','legacy-map-observation-tool-return.json','legacy-map-difference-tool-return.json','README.md','seal.py']
for n in own:read(I/n)
active=docs[0]['checked_files'];offline={p:h for p,h in pins.items()if p not in active}
assert len(active)==1 and active|offline==pins
assert str(I.parent/'source-manifest.json')not in pins and str(I.parent/'freeze.json')not in pins
def emit(n,d):
    b=(json.dumps(d,sort_keys=True,indent=2)+'\n').encode()
    with(I/n).open('xb')as f:f.write(b)
    return{'path':str(I/n),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
refs={name:{'path':str(I/name),'sha256':pins[str(I/name)]}for name,_ in records}
m=emit('source-manifest.json',{'schema':'promotion_v13_g7_actual_mat9_independent_source_manifest_v1','selected_source_review':refs['review.json'],'actual_input_review':refs['actual-input-review.json'],'finite_map_scope_review':refs['review-map-scope.json'],'checked_files':active,'offline_audit_checked_files':dict(sorted(offline.items())),'active_source_pin_count':1,'offline_audit_pin_count':len(offline),'total_authenticated_pin_count':len(pins),'own_finite_files':own,'actual_MAT9_derivation_verified':True,'finite_direct_map_proposal_review_passed':True,'complete_future_SC_or_phase_fit_established':False,'parent_manifest_cycle_avoided':True,'actual_target_writes':False,'new_root_authority_issued':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False})
f=emit('freeze.json',{'schema':'promotion_v13_g7_actual_mat9_independent_source_freeze_v1','source_manifest':m,'selected_source_review':refs['review.json'],'finite_map_scope_review':refs['review-map-scope.json'],'actual_source_sha256':docs[0]['source']['sha256'],'actual_source_bytes':62250,'concrete_checks':54,'prior_actual_input_checks':23,'finite_map_checks':21,'active_source_pin_count':1,'offline_audit_pin_count':len(offline),'total_authenticated_pin_count':len(pins),'frozen_own_file_count_including_manifest_and_freeze':len(own)+2,'trailing_tool_return':'seal-tool-return.json (outside self-hashing closure)','actual_MAT9_derivation_verified':True,'finite_direct_map_proposal_review_passed':True,'complete_future_SC_or_phase_fit_established':False,'actual_target_writes':False,'new_root_authority_issued':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':m,'freeze':f,'active_source_pins':1,'offline_audit_pins':len(offline),'total_authenticated_pins':len(pins),'actual_MAT9_derivation_verified':True,'finite_direct_map_proposal_review_passed':True,'full_port_complete':False},sort_keys=True))
