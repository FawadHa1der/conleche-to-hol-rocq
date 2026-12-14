"""Issue the retry's source-only role contract; operational predicates stay false."""
import copy
import datetime
import hashlib
import json
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq')
C=R/'verification/cloud'
E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v11-draft'
checked={}
def read(p,h):
    b=p.read_bytes()
    assert len(b)<=32768 and hashlib.sha256(b).hexdigest()==h
    checked[str(p)]=h
    return json.loads(b)
old=read(E/'persistent-string-promotion-boundary-selection-v10-draft/role-static-contract-v1/contract-v2.json',
         'f337ea7bede08bcaa53c15ec032db92eec0334870c32424a19554b4cac72a83e')
template=read(D/'configuration.pending.json','de5e71e94ab02069aefc9642f0f11cbe37ea40c416f358431ac830fe10e9a865')
proposal_path=E/'persistent-string-promotion-v13-root-path-proposal-v2/paths.json'
proposal=read(proposal_path,'55b15c2509667ad54756b9e52658a78af765204175220d85989c4dcbb7e06028')
assert proposal['lexical_absence_observed_now_not_reservation_or_runtime_scan'] is False
assert proposal['existing_path_collisions'] is None
assert all(v is None for v in template['pending_pre_selection_descriptors'].values())
assert len(template['explicit_source_map_closures'])==10
assert old['phase_equations']==template['phase_equations'] and old['limits']==template['limits']
new=copy.deepcopy(old)
new['recorded_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
new['paths']=copy.deepcopy(proposal['paths'])
new['source_references']['path_proposal']={'path':str(proposal_path),'sha256':checked[str(proposal_path)]}
new['source_references']['pending_selection_contract']={'path':str(D/'configuration.pending.json'),'sha256':checked[str(D/'configuration.pending.json')]}
new['initial_selection_scope'][0]='Exactly planner04 fixed physical projection, known and six resolved static anchors, ten named fixed shallow review maps (including both retained old planner maps), four named current pending shallow review maps, and the fixed pending template.'
new['initial_selection_scope'].append('Preserve all 15,714 path/hash pairs from the failed initial capture. Add the exact syntax-candidate freeze f8f4e89bf5feb503fe58c9a2230005dd04c4bda571a1d1df9a4f1747bd7f1f3c and newly required static controls. Concrete planner root and peer checked_files each contain exactly planner04, pending template and proposal; separately bound offline audits do not expand S_C.')
new['allocation_obligations'].append('Initial capture admission is a separate S_C plus H stage; later U/K/R feasibility remains required before those stages. The old initial stage ledger is historical: rederive from the retry count, sizes, concrete bootstrap sources and exact encoding widths. Second-pass streaming charges two overlapping one-MiB read blocks. No current whole-heap/RSS upper bound or continuous capture watchdog is claimed.')
new['root_planner_authorship_clarification']='Root authored the retained planner03 algorithm. control_actual_recovery authored the pure source transform; boundary_wrapper_recovery independently reviewed that transform and its exact output. Planner04 changes only the fixed TEMPLATE descriptor; separate concrete peer and root source clearances must authenticate the actual three-file packet. This root role contract is not an independent review.'
assert set(new)==set(old)
for k in ('execution_authorization','proof_acceptance','full_port_complete','runtime_admission','physical_identity_or_current_absence_observed'):
    assert new[k] is False
dest=D/'role-static-contract-v1/contract-v1.json'
dest.parent.mkdir(parents=True,exist_ok=True)
b=(json.dumps(new,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
with dest.open('xb') as f:f.write(b)
print(json.dumps({'role_contract':{'path':str(dest),'sha256':hashlib.sha256(b).hexdigest()},'bytes':len(b),'input_pins':checked,'runtime_admission':False,'full_port_complete':False},sort_keys=True))
