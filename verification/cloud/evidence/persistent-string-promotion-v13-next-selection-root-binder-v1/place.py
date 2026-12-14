"""Scoped root clearance of pure binder/capture transforms; place binder only."""
import datetime
import hashlib
import json
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'persistent-string-promotion-v13-next-selection-source-v1'
P=E/'persistent-string-promotion-v13-next-selection-staged-independent-v1/binder-capture-peer-v1'
D=E/'persistent-string-promotion-boundary-selection-v11-draft'
HERE=Path(__file__).resolve().parent
checked={};buffers={}
def read(p,h):
    p=Path(p);assert p.is_relative_to(C) and p.is_file() and not p.is_symlink() and p.stat().st_size<=16*2**20
    b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h
    assert str(p)not in checked or checked[str(p)]==h
    checked[str(p)]=h;buffers[str(p)]=b;return b
def doc(p,h):return json.loads(read(p,h))
def write(p,b):
    p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb')as f:f.write(b)
    return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
def save(p,x):return write(p,(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())
peer_ref={'path':str(P/'review.json'),'sha256':'cc88a46272606e0583c3bf14078eee186aa598a46614771b60ff325d64fcdd3f'}
peer=doc(peer_ref['path'],peer_ref['sha256'])
assert peer['scoped_source_review_passed']is True and peer['blocking_findings']==[]
assert peer['scope_apis']==['build_binder','build_capture_builder']
assert peer['check_count']==202 and peer['semantic_rejection_count']==149
assert all(peer[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete','actual_targets_observed_or_written','generated_sources_executed','concrete_binder_clearance_issued','concrete_capture_clearance_issued','resolved_validator_invoked'))
for p,d in peer['observed_offline_analysis_inputs'].items():
    b=read(p,d['sha256']);assert len(b)==d['bytes']
freeze=doc(peer['author_freeze']['path'],peer['author_freeze']['sha256'])
manifest=doc(peer['author_manifest']['path'],peer['author_manifest']['sha256'])
assert freeze['manifest']==peer['author_manifest']
for p,h in manifest['checked_files'].items():read(p,h)
source=peer['selected_source'];assert source==manifest['selected_source']
g=doc(E/'persistent-string-promotion-v13-next-selection-root-driver-v1/source-generation.json','a7029fe980ff3ce6e89d848b14ceb72e3ff38748c440d2eb681cfef12e5aa31e')
driver_parameters=doc(g['parameters']['path'],g['parameters']['sha256'])
params={'schema':'promotion_v13_retry_binder_parameters_v1','driver_parameters':driver_parameters,
    'driver_root':{'path':str(C/'persistent-string-promotion-v13-selection-resolution-root-source-review-v2.json'),'sha256':'15374cd93a74a9733e6865b6d41506606f342ce6779c04fa7a42834d45283d1f'},
    'driver_peer':{'path':str(D/'selection-resolution-independent-v1/review.json'),'sha256':'79b79e93a4f92b7a9e1f65b37d62923bd0e2622b6af98afd2dfbe1c4b6811b59'},
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
for d in (params['driver_root'],params['driver_peer'],g['actual_placed_source']):read(d['path'],d['sha256'])
ns={'__name__':'root_reviewed_scoped_pure_transform'}
exec(compile(read(source['path'],source['sha256']),source['path'],'exec'),ns)
files,conservation=ns['build_binder'](params,buffers)
held=peer['source_conservation']['binder']['held_buffer']
assert len(files)==1 and held['path']in files
b=files[held['path']]
assert hashlib.sha256(b).hexdigest()==held['sha256']=='696e84ba4202865adad464440e4106569b1c73800689235f6660ba5b0908ba5b'
assert len(b)==20143 and conservation['delta']['changed_assignments']==['D','DRIVER']
assert conservation['delta']['all_other_module_AST_unchanged']is True and conservation['delta']['all_other_source_bytes_unchanged']is True
assert not Path(held['path']).exists()
offline=save(HERE/'offline-review.json',{'schema':'promotion_v13_retry_binder_capture_transform_root_offline_audit_v1',
    'checked_files':dict(sorted(checked.items())),'source':source,'independent_scoped_review':peer_ref,
    'scope_apis':peer['scope_apis'],'scoped_source_review_passed':True,'blocking_findings':[],
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
clearance=save(C/'persistent-string-promotion-v13-retry-binder-capture-transform-root-source-review-v1.json',{
    'schema':'promotion_v13_retry_binder_capture_transform_root_source_review_v1','issuer':'root',
    'source':source,'checked_files':{source['path']:source['sha256']},'independent_scoped_review':peer_ref,'offline_audit':offline,
    'scope_apis':['build_binder','build_capture_builder'],'excluded_apis':['validate_resolved_declaration'],
    'scoped_source_review_passed':True,'blocking_findings':[],
    'scope':'Only the two named pure source-generation APIs and their dependencies. No actual binder/capture authority or resolved-validator source clearance is issued.',
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
parameter_ref=save(HERE/'parameters.json',params)
placed=write(held['path'],b)
generation=save(HERE/'source-generation.json',{
    'schema':'promotion_v13_retry_binder_root_source_generation_v1',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'root_transform_source_clearance':clearance,'parameters':parameter_ref,'conservation':conservation,
    'actual_placed_source':placed,'actual_placement_completed':True,'binding_or_capture_executed':False,
    'concrete_binder_clearance_issued':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'source_generation':generation,'placed_source':placed,'scoped_root_transform_clearance':clearance,'offline_pin_count':len(checked),'full_port_complete':False},sort_keys=True))
