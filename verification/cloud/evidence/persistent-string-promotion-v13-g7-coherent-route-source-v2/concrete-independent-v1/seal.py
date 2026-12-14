"""Seal concrete four-source review while keeping audit provenance offline."""
import hashlib
import json
from pathlib import Path
I=Path(__file__).parent
all_pins={}
def read(p,h=None):
    with Path(p).open('rb')as f:b=f.read(16*2**20+1)
    assert len(b)<=16*2**20
    actual=hashlib.sha256(b).hexdigest()
    assert h is None or h==actual
    assert str(p)not in all_pins or all_pins[str(p)]==actual
    all_pins[str(p)]=actual
    return b
r=json.loads(read(I/'review.json','9ced6f60f200f3cca5d1087e20486f1c7f05235c80adc2054a0d8cede8206a5e'))
assert len(r['checked_files'])==4 and len(r['offline_audit_checked_files'])==30
assert set(r['checked_files']).isdisjoint(r['offline_audit_checked_files'])
for mapping in [r['checked_files'],r['offline_audit_checked_files']]:
    for p,h in mapping.items():read(p,h)
own=['review_placement.py','review.json','review-initial-tool-return.json','review-terminal-tool-return.json','README.md','seal.py']
for n in own:read(I/n)
runtime=dict(r['checked_files'])
offline={p:h for p,h in all_pins.items()if p not in runtime}
assert runtime|offline==all_pins
def emit(n,d):
    b=(json.dumps(d,sort_keys=True,indent=2)+'\n').encode()
    with(I/n).open('xb')as f:f.write(b)
    return {'path':str(I/n),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
review={'path':str(I/'review.json'),'sha256':all_pins[str(I/'review.json')]}
m=emit('source-manifest.json',{'schema':'promotion_v13_g7_concrete_route_independent_source_manifest_v1','selected_review':review,'builder':r['builder'],'source_generation':r['source_generation'],'checked_files':dict(sorted(runtime.items())),'offline_audit_checked_files':dict(sorted(offline.items())),'checked_files_scope':'Exactly four actual operational source contents; all other pins remain offline audit provenance.','active_concrete_source_pin_count':4,'offline_audit_pin_count':len(offline),'total_authenticated_pin_count':len(all_pins),'own_finite_files':own,'source_placement_review_passed':True,'combined_source_sufficiency_passed':False,'actual_target_writes_by_this_review':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False})
f=emit('freeze.json',{'schema':'promotion_v13_g7_concrete_route_independent_source_freeze_v1','source_manifest':m,'selected_review':review,'active_concrete_source_pin_count':4,'offline_audit_pin_count':len(offline),'total_authenticated_pin_count':len(all_pins),'check_count':45,'actual_held_pure_source_bytes_equal':751528,'source_placement_review_passed':True,'combined_source_sufficiency_passed':False,'future_combined_clearance_issued':False,'frozen_own_file_count_including_manifest_and_freeze':len(own)+2,'trailing_tool_return':'seal-tool-return.json (outside self-hashing closure)','actual_target_writes_by_this_review':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':m,'freeze':f,'active_concrete_pins':4,'offline_audit_pins':len(offline),'total_authenticated_pins':len(all_pins),'source_placement_review_passed':True,'combined_source_sufficiency_passed':False,'full_port_complete':False},sort_keys=True))
