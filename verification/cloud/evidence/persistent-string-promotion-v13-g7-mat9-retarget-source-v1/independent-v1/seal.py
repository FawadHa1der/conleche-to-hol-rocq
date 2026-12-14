"""Finite pure-source review seal; actual resolved MAT9 remains unverified."""
import hashlib,json
from pathlib import Path
I=Path(__file__).parent
pins={}
def read(p,h=None):
    with Path(p).open('rb')as f:b=f.read(16*2**20+1)
    actual=hashlib.sha256(b).hexdigest()
    assert len(b)<=16*2**20 and(h is None or h==actual)
    assert str(p)not in pins or pins[str(p)]==actual
    pins[str(p)]=actual;return b
r=json.loads(read(I/'review.json','80fbf9fbc4cd1d35f870b74df602f6b7e6d08bfae23fd2fc5c4065cb2799aae7'))
c=json.loads(read(I/'contract-note.json','273a2f3c64604a444aae5437875e534c1825e4ee7bb7f82c3ec24348b3c9f2f6'))
f=json.loads(read(I/'draft02-findings.json','4146a065f729c15305bb6e9de3de0769adde7f9349541335baffdbdb3ebe9150'))
for d in[r,c,f]:
    for field in['checked_files','offline_audit_checked_files']:
        for p,h in d[field].items():read(p,h)
own=['contract_note.py','contract-note.json','contract-note-tool-return.json','descriptor-survey-tool-return.json','reproduce_draft02.py','draft02-findings.json','draft02-findings-tool-return.json','review_draft03.py','review.json','review-initial-tool-return.json','review-terminal-tool-return.json','held-peer-shape-observation-tool-return.json','README.md','seal.py']
for n in own:read(I/n)
active=dict(r['checked_files']);offline={p:h for p,h in pins.items()if p not in active}
assert len(active)==1 and active|offline==pins
def emit(n,d):
    b=(json.dumps(d,sort_keys=True,indent=2)+'\n').encode()
    with(I/n).open('xb')as s:s.write(b)
    return{'path':str(I/n),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
selected={'path':str(I/'review.json'),'sha256':pins[str(I/'review.json')]}
m=emit('source-manifest.json',{'schema':'promotion_v13_g7_mat9_builder_independent_source_manifest_v1','selected_builder':r['selected_builder'],'selected_review':selected,'checked_files':active,'offline_audit_checked_files':dict(sorted(offline.items())),'active_builder_pin_count':1,'offline_audit_pin_count':len(offline),'total_authenticated_pin_count':len(pins),'own_finite_files':own,'source_review_passed':True,'actual_MAT9_derivation_verified':False,'future_actual_root_or_peer_resolved':False,'actual_target_writes':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False})
z=emit('freeze.json',{'schema':'promotion_v13_g7_mat9_builder_independent_source_freeze_v1','source_manifest':m,'selected_review':selected,'selected_builder':r['selected_builder'],'source_review_passed':True,'check_count':45,'negative_cases':168,'earlier_contract_checks':21,'corrected_draft02_findings':2,'active_builder_pin_count':1,'offline_audit_pin_count':len(offline),'total_authenticated_pin_count':len(pins),'frozen_own_file_count_including_manifest_and_freeze':len(own)+2,'trailing_tool_return':'seal-tool-return.json (outside self-hashing closure)','actual_MAT9_derivation_verified':False,'future_actual_root_or_peer_resolved':False,'actual_target_writes':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':m,'freeze':z,'active_builder_pins':1,'offline_audit_pins':len(offline),'total_authenticated_pins':len(pins),'source_review_passed':True,'actual_MAT9_derivation_verified':False,'full_port_complete':False},sort_keys=True))
