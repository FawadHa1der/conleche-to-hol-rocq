"""Authenticate a concrete peer and the exact new driver before advisory use."""
import ast
import copy
import datetime
import hashlib
import json
from pathlib import Path
import re
import sys

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v11-draft'
HERE=Path(__file__).resolve().parent
checked={}
def read(p,h):
    p=Path(p);assert p.is_relative_to(C) and p.is_file() and not p.is_symlink() and p.stat().st_size<=16*2**20
    b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h
    assert str(p)not in checked or checked[str(p)]==h
    checked[str(p)]=h;return b
def doc(p,h):return json.loads(read(p,h))
def save(p,x):
    b=(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(b)
    return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
assert sys.flags.isolated and sys.dont_write_bytecode and len(sys.argv)==2 and re.fullmatch('[0-9a-f]{64}',sys.argv[1])
peer_ref={'path':str(D/'selection-resolution-independent-v1/review.json'),'sha256':sys.argv[1]}
peer=doc(peer_ref['path'],peer_ref['sha256'])
source={'path':str(D/'selection-resolution-source-v1/resolve.draft04.py'),'sha256':'780033058be9a5faf693717368a776219128c70451ef03b721004fde85845c0d'}
assert peer['source']==source and peer['checked_files'][source['path']]==source['sha256']
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert all(peer[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete'))
generation=doc(HERE/'source-generation.json','a7029fe980ff3ce6e89d848b14ceb72e3ff38748c440d2eb681cfef12e5aa31e')
assert generation['actual_placed_source']==source and generation['actual_placement_completed']is True
newraw=read(source['path'],source['sha256'])
oldraw=read(E/'persistent-string-promotion-boundary-selection-v10-draft/selection-resolution-source-v1/resolve.draft03.py','f6db91a2185e5458c7fb137eea9742e3fe833ca7e3727512899aa82e89d08e04')
trees=[ast.parse(oldraw),ast.parse(newraw)]
for t in trees:
    seen=set()
    for n in t.body:
        if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in ('D','TEMPLATE','FIXED'):
            assert n.targets[0].id not in seen;seen.add(n.targets[0].id);n.value=ast.Constant(value='__explicit_slot__')
    assert seen=={'D','TEMPLATE','FIXED'}
assert ast.dump(trees[0],include_attributes=False)==ast.dump(trees[1],include_attributes=False)
oldns={'__name__':'review_only_old_driver'};ns={'__name__':'review_only_concrete_driver'}
exec(compile(oldraw,'review_only_old_driver','exec'),oldns)
exec(compile(newraw,source['path'],'exec'),ns)
assert ns['D']==D
template_ref={'path':str(D/'configuration.pending.json'),'sha256':'de5e71e94ab02069aefc9642f0f11cbe37ea40c416f358431ac830fe10e9a865'}
assert ns['TEMPLATE']==template_ref
params=doc(HERE/'parameters.json',generation['parameters']['sha256'])
expected=copy.deepcopy(oldns['FIXED'])
expected.update(selection_assembler_source={'path':str(D/'assembler-source-v1/planner.draft04.py'),'sha256':'0c95c3390961da7f48e3a834e537045e5857fa5d5e60218e5d4d471ba5cf7194'},selection_assembler_source_peer=params['planner_peer'],selection_assembler_source_root=params['planner_root'])
assert ns['same'](ns['FIXED'],expected)
template=doc(template_ref['path'],template_ref['sha256'])
proposal_ref=template['known_source_anchors']['root_paths_proposal'];proposal=doc(proposal_ref['path'],proposal_ref['sha256'])
role_ref={'path':str(D/'role-static-contract-v1/contract-v1.json'),'sha256':'26835a71806d796e19f684fa26e642ab660fa74d0637ace97c3f94f141801fa2'}
role=doc(role_ref['path'],role_ref['sha256'])
ns['validate_role'](role,template,proposal)
for v in (params['planner_root'],params['planner_peer']):read(v['path'],v['sha256'])
offline=save(HERE/'concrete-offline-review.json',{
    'schema':'promotion_v13_retry_driver_concrete_root_offline_audit_v1',
    'checked_files':dict(sorted(checked.items())),'only_D_TEMPLATE_FIXED_assignments_changed':True,
    'all_other_AST_unchanged':True,'exact_current_role_passed_unchanged_validator':True,
    'source_review_passed':True,'blocking_findings':[],
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
root=save(C/'persistent-string-promotion-v13-selection-resolution-root-source-review-v2.json',{
    'schema':'promotion_v13_selection_resolution_root_source_review_v2','issuer':'root',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source':source,'independent_source_review':peer_ref,'checked_files':{source['path']:source['sha256']},
    'offline_audit':offline,'source_review_passed':True,'blocking_findings':[],
    'scope':'Concrete source-only resolution driver. Permits its advisory source/stat observation after exact source and role authentication; supplies no operational proof, current absence or payload-capture authority.',
    'role_contract_checked':role_ref,'actual_source_stat_observation_completed':False,
    'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'root_source_clearance':root,'source':source,'offline_pin_count':len(checked),'full_port_complete':False},sort_keys=True))
