"""Root concrete retry planner clearance with exactly three active pins."""
import ast
import copy
import datetime
import hashlib
import json
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq')
C=R/'verification/cloud'
E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v11-draft'
P=D/'assembler-independent-v1'
HERE=Path(__file__).resolve().parent
checked={}
def read(p,h):
    p=Path(p)
    assert p.is_relative_to(C) and p.is_file() and not p.is_symlink()
    assert p.stat().st_size<=16*2**20
    raw=p.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==h
    assert str(p) not in checked or checked[str(p)]==h
    checked[str(p)]=h
    return raw
def doc(p,h):return json.loads(read(p,h))
def save(p,value):
    raw=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    with p.open('xb') as f:f.write(raw)
    return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
f=doc(P/'freeze.json','f195e1734f7101d80737b7ee5eeea1dcac59443ac2faae8a8009350e3f92c613')
m=doc(f['manifest']['path'],f['manifest']['sha256'])
for p,h in m['checked_files'].items():read(p,h)
peer_ref={'path':str(P/'review.json'),'sha256':'29c5589cc11bd232194af8eef8c5f1725e99cc1b14195e0039881146d9ab2699'}
peer=doc(peer_ref['path'],peer_ref['sha256'])
g=doc(HERE/'source-generation.json','61941449e7054d5351e163440e8bff209d9a61903ea3ef4b82a2df49d1f1379b')
pins={p:d['sha256'] for p,d in g['actual_placed_files'].items()}
assert len(pins)==3 and peer['checked_files']==pins
assert peer['source_review_passed'] is True and peer['blocking_findings']==[]
assert all(peer[k] is False for k in ('execution_authorization','proof_acceptance','full_port_complete'))
source=peer['source']
raw=read(source['path'],source['sha256'])
old_path=E/'persistent-string-promotion-boundary-selection-v10-draft/assembler-source-v1/planner.draft03.py'
old=read(old_path,'ec1c0319b1aae65a35e3ceec885f41b9029b7db0fe7a5ef22247b96f13afc917')
old_tree,new_tree=ast.parse(old),ast.parse(raw)
def assignment(tree):
    rows=[n for n in tree.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='TEMPLATE']
    assert len(rows)==1
    return rows[0]
def normalized(tree):
    result=copy.deepcopy(tree)
    assignment(result).value=ast.Constant(value='__explicit_template_slot__')
    return ast.dump(result,include_attributes=False)
assert normalized(old_tree)==normalized(new_tree)
old_lines=old.decode().splitlines(keepends=True)
v=assignment(old_tree).value
start=sum(map(len,old_lines[:v.lineno-1]))+v.col_offset
end=sum(map(len,old_lines[:v.end_lineno-1]))+v.end_col_offset
template={'path':str(D/'configuration.pending.json'),'sha256':pins[str(D/'configuration.pending.json')]}
assert raw==(old.decode()[:start]+repr(template)+old.decode()[end:]).encode()
for p,h in pins.items():read(p,h)
t=doc(template['path'],template['sha256'])
assert all(v is None for v in t['pending_pre_selection_descriptors'].values())
assert len(t['explicit_source_map_closures'])==10
assert t['known_source_anchors']['syntax_candidate_freeze']['sha256']=='f8f4e89bf5feb503fe58c9a2230005dd04c4bda571a1d1df9a4f1747bd7f1f3c'
offline=save(HERE/'concrete-planner-offline-review.json',{
    'schema':'promotion_v13_concrete_retry_planner_root_offline_audit_v1',
    'checked_files':dict(sorted(checked.items())),
    'independent_source_review':peer_ref,'all_non_template_bytes_and_ast_conserved':True,
    'actual_three_outputs_authenticated':True,'source_review_passed':True,'blocking_findings':[],
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
})
root=save(C/'persistent-string-promotion-v13-selection-planner-root-source-review-v2.json',{
    'schema':'promotion_v13_selection_planner_root_source_review_v2','issuer':'root',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source':source,'independent_source_review':peer_ref,'offline_audit':offline,
    'checked_files':pins,'source_review_passed':True,'blocking_findings':[],
    'actual_three_outputs_authenticated':True,'all_non_template_bytes_and_ast_conserved':True,
    'actual_resolved_selection_derived':False,'all_six_static_slots_resolved':False,
    'concrete_runtime_binding_emitted':False,'complete_phase_budget_admitted':False,
    'scope':'Concrete planner04, pending template and path proposal only; separately bound offline metadata does not expand the active three-pin map.',
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
})
print(json.dumps({'root_source_clearance':root,'active_pin_count':len(pins),'offline_pin_count':len(checked),'full_port_complete':False},sort_keys=True))
