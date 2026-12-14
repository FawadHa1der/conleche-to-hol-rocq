"""Finite source/API peer seal; full combined-map authority remains pending."""
import hashlib
import json
from pathlib import Path
I=Path(__file__).parent
pins={}
def read(p,h=None):
    with Path(p).open('rb')as f:b=f.read(16*2**20+1)
    assert len(b)<=16*2**20
    actual=hashlib.sha256(b).hexdigest()
    assert h is None or actual==h
    assert str(p)not in pins or pins[str(p)]==actual
    pins[str(p)]=actual
    return b
r=json.loads(read(I/'review-v2.json','283af0a698d0077d8f3a6892cd9f7d26efaed09d6252c2d1dfe04c1756c862f3'))
for p,h in r['checked_files'].items():read(p,h)
own=['review_successor.py','qualify_component.py','review.json','combined-runtime-union-recipe.json','review-v2.json','combined-runtime-component-recipe-v2.json','review-initial-tool-return.json','review-terminal-tool-return.json','qualification-tool-return.json','builder-diff-tool-return.json','component-union-exploration-tool-return.json','source-roles-exploration-tool-return.json','historical-scope-exploration-tool-return.json','README.md','seal.py']
for n in own:read(I/n)
def emit(n,d):
    b=(json.dumps(d,sort_keys=True,indent=2)+'\n').encode()
    with(I/n).open('xb')as f:f.write(b)
    return {'path':str(I/n),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
m=emit('source-manifest.json',{'schema':'promotion_v13_g7_893_route_independent_source_manifest_v1','selected_builder':r['builder'],'selected_review':{'path':str(I/'review-v2.json'),'sha256':pins[str(I/'review-v2.json')]},'component_recipe':r['combined_runtime_union_recipe'],'checked_files':dict(sorted(pins.items())),'pin_count':len(pins),'own_finite_files':own,'source_API_review_passed':True,'combined_source_sufficiency_passed':False,'source_only':True,'actual_target_writes':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
f=emit('freeze.json',{'schema':'promotion_v13_g7_893_route_independent_source_freeze_v1','source_manifest':m,'selected_builder':r['builder'],'selected_review':{'path':str(I/'review-v2.json'),'sha256':pins[str(I/'review-v2.json')]},'component_recipe':r['combined_runtime_union_recipe'],'pin_count':len(pins),'positive_source_and_conservation_checks':45,'additional_scope_API_checks':10,'negative_cases':938,'source_API_review_passed':True,'combined_source_sufficiency_passed':False,'full_combined_runtime_map':None,'full_combined_runtime_count':None,'old_root_extra_obligations_pending':378,'frozen_own_file_count_including_manifest_and_freeze':len(own)+2,'trailing_tool_return':'seal-tool-return.json (outside self-hashing closure)','source_only':True,'actual_target_writes':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':m,'freeze':f,'pin_count':len(pins),'source_API_review_passed':True,'combined_source_sufficiency_passed':False,'full_port_complete':False},sort_keys=True))
