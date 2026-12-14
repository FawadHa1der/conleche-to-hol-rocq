"""Preserve a finite, source-only retry checkpoint and Git allowlist."""
import datetime
import hashlib
import json
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq')
C=R/'verification/cloud'
E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v11-draft'
A=E/'persistent-string-promotion-v13-next-selection-source-v1'
P=E/'persistent-string-promotion-v13-next-selection-independent-v1'
S=E/'persistent-string-promotion-v13-next-selection-root-static-v1'
F=E/'persistent-string-promotion-v13-prepare-closure-source-v1'
HERE=Path(__file__).resolve().parent
pins={}
sizes={}
def read(p,h=None):
    p=Path(p)
    assert p.is_relative_to(R) and p.is_file() and not p.is_symlink()
    assert p.stat().st_size<=16*2**20
    raw=p.read_bytes();actual=hashlib.sha256(raw).hexdigest()
    assert h is None or h==actual
    assert str(p) not in pins or pins[str(p)]==actual
    pins[str(p)]=actual;sizes[str(p)]=len(raw)
    return raw
def doc(p,h=None):return json.loads(read(p,h))
def save(p,x):
    b=(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(b)
    return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
manifests=[
 (A/'static-source-manifest.json','ee40f1d10a5864a71308f2fe0f511658ccd22bbe2a926114d6e94d6d1b92b02e'),
 (P/'manifest.json','c72d766750e3e17960c6fb6c04349522a69c6b3ab8fc4824165508e30eabcdd0'),
 (D/'assembler-independent-v1/manifest.json','4d5b1c0e136d784fd5c10f26c30b3bfecfc55103d2cdac453fa209e0c1b54b47'),
 (F/'manifest.json','992a0129a3a052fce85f5fd9d170849d8610281f3632c99f9b32ebca725c9cf9'),
]
documents=[]
for p,h in manifests:
    m=doc(p,h);documents.append(m)
    if 'checked_files'in m:
        for q,j in m['checked_files'].items():read(q,j)
    else:
        for a in m['artifacts'].values():
            raw=read(a['path'],a['sha256']);assert len(raw)==a['bytes']
own=[A/n for n in documents[0]['own_packet_allowlist']]
own.extend(A/n for n in ('static-source-manifest.json','static-source-freeze.json','static-seal-tool-return.json'))
for folder in (P,D/'assembler-independent-v1',F):
    allow=folder/'commit-allowlist.txt';read(allow)
    for line in allow.read_text().splitlines():
        if line:
            p=Path(line)
            own.append(p if p.is_absolute()else R/p)
    own.append(allow)
own.extend(S/n for n in ('place.py','offline-review.json','source-generation.json','tool-return.json',
    'issue-role.py','role-tool-return.json','review-planner.py','concrete-planner-offline-review.json','planner-review-tool-return.json'))
own.extend([C/'persistent-string-promotion-v13-retry-static-root-source-review-v1.json',
    C/'persistent-string-promotion-v13-selection-planner-root-source-review-v2.json',
    D/'role-static-contract-v1/contract-v1.json'])
generation=doc(S/'source-generation.json','61941449e7054d5351e163440e8bff209d9a61903ea3ef4b82a2df49d1f1379b')
for p,d in generation['actual_placed_files'].items():read(p,d['sha256']);own.append(Path(p))
for p in own:read(p)
root=doc(C/'persistent-string-promotion-v13-selection-planner-root-source-review-v2.json','bbdcf3cabf7161117a74dc456f8907d8f24ef26437a0156f17b6d48be38ec445')
assert len(root['checked_files'])==3 and root['source_review_passed'] is True
role=doc(D/'role-static-contract-v1/contract-v1.json','26835a71806d796e19f684fa26e642ab660fa74d0637ace97c3f94f141801fa2')
assert role['runtime_admission'] is False and role['full_port_complete'] is False
findings=doc(F/'finite-findings.json','1e7b57b98087bc3d89b37ba1f385e84eb19a0bea2b5dd526881b240f3e0c6392')
assert findings['distinct_required_count']==3827 and not findings['missing'] and not findings['conflicts']
assert findings['exhaustive_prepare_closure_proved'] is False
read(Path(__file__))
inventory=save(HERE/'inventory.json',{'schema':'promotion_v13_retry_static_checkpoint_inventory_v1',
    'checked_files':dict(sorted(pins.items())),'file_sizes':dict(sorted(sizes.items())),
    'file_count':len(pins),'bytes':sum(sizes.values()),'source_metadata_only':True,
    'proof_acceptance':False,'full_port_complete':False})
checkpoint=save(C/'persistent-string-promotion-v13-retry-static-root-checkpoint-v1.json',{
    'schema':'promotion_v13_retry_static_root_checkpoint_v1','issuer':'root',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'inventory':inventory,
    'source_generation':{'path':str(S/'source-generation.json'),'sha256':pins[str(S/'source-generation.json')]},
    'concrete_planner_root':{'path':str(C/'persistent-string-promotion-v13-selection-planner-root-source-review-v2.json'),'sha256':pins[str(C/'persistent-string-promotion-v13-selection-planner-root-source-review-v2.json')]},
    'static_role_contract':{'path':str(D/'role-static-contract-v1/contract-v1.json'),'sha256':pins[str(D/'role-static-contract-v1/contract-v1.json')]},
    'finite_supplemental_closure':{'path':str(F/'finite-findings.json'),'sha256':pins[str(F/'finite-findings.json')]},
    'offline_generic_review_passed':True,'exact_three_sources_placed_and_reviewed':True,
    'original_15714_inputs_preserved_by_reviewed_recipe':True,'missing_freeze_added_to_recipe':True,
    'actual_new_selection_or_stat_observation_completed':False,'actual_capture_preparation_accepted':False,
    'ordinary_proof_audit_archive_jobs':13,'rocq_promotion_markers':692,'rocq_promotion_target':694,
    'scope':'Finite source checkpoint only. New driver/source observation, binding, concrete capture, fresh initial admission, successful capture, final U/K/R and one-shot proof gate remain pending.',
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
})
own.extend([HERE/'seal.py',HERE/'inventory.json',Path(checkpoint['path']),HERE/'tool-return.json',HERE/'commit-allowlist.txt'])
paths=sorted({str(p.relative_to(R))for p in own})
with (HERE/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(paths)+'\n')
print(json.dumps({'checkpoint':checkpoint,'inventory':inventory,'verified_source_metadata_files':len(pins),'verified_bytes':sum(sizes.values()),'commit_paths':len(paths),'full_port_complete':False},sort_keys=True))
