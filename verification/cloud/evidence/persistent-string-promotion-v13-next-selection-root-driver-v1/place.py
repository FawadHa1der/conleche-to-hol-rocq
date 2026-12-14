"""Root-reviewed pure driver generation; no census or runtime job."""
import ast
import datetime
import hashlib
import json
import os
from pathlib import Path
import stat

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'persistent-string-promotion-v13-next-selection-source-v1'
P=E/'persistent-string-promotion-v13-next-selection-driver-independent-v1'
HERE=Path(__file__).resolve().parent
checked={};buffers={}
def read(p,h):
    p=Path(p);assert p.is_relative_to(C)
    before=p.lstat();assert stat.S_ISREG(before.st_mode) and before.st_nlink==1 and before.st_size<=16*2**20
    raw=p.read_bytes();after=p.lstat()
    identity=lambda s:(s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    assert identity(before)==identity(after) and hashlib.sha256(raw).hexdigest()==h
    assert str(p) not in checked or checked[str(p)]==h
    checked[str(p)]=h;buffers[str(p)]=raw
    return raw
def doc(p,h):return json.loads(read(p,h))
def ref(p,b):return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
def write(p,b):
    p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb')as f:f.write(b);f.flush();os.fsync(f.fileno())
    return ref(p,b)
def save(p,x):return write(p,(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())
f=doc(A/'driver-source-freeze.json','25fb58d601d9da4194880f7d5752d180772314259bf8426d4770726121c7ccaf')
m=doc(f['manifest']['path'],f['manifest']['sha256'])
for p,h in m['checked_files'].items():read(p,h)
peer_ref={'path':str(P/'review.json'),'sha256':'499f63ada88dfb28c134c5d1a83c6b7d70a71c9102faf7a8444b5e1a50208472'}
peer=doc(peer_ref['path'],peer_ref['sha256'])
for p,h in peer['offline_checked_source_metadata'].items():read(p,h)
source=m['selected_source'];assert source==peer['source']
assert peer['source_review_passed'] is True and peer['blocking_findings']==[]
assert peer['check_count']==405 and peer['semantic_rejection_count']==46
assert all(peer[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete','actual_driver_placement_performed','concrete_driver_source_clearance_issued'))
params=peer['actual_parameters']
assert params=={'schema':'promotion_v13_retry_driver_parameters_v1',
    'planner_root':{'path':str(C/'persistent-string-promotion-v13-selection-planner-root-source-review-v2.json'),'sha256':'bbdcf3cabf7161117a74dc456f8907d8f24ef26437a0156f17b6d48be38ec445'},
    'planner_peer':{'path':str(E/'persistent-string-promotion-boundary-selection-v11-draft/assembler-independent-v1/review.json'),'sha256':'29c5589cc11bd232194af8eef8c5f1725e99cc1b14195e0039881146d9ab2699'},
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
ns={'__name__':'root_reviewed_pure_driver_transform'}
exec(compile(read(source['path'],source['sha256']),source['path'],'exec'),ns)
files,conservation=ns['build_driver'](params,buffers)
held=peer['held_driver'];assert len(files)==1 and held['path']in files
raw=files[held['path']]
assert len(raw)==held['bytes']==15420 and hashlib.sha256(raw).hexdigest()==held['sha256']=='780033058be9a5faf693717368a776219128c70451ef03b721004fde85845c0d'
assert conservation['delta']['changed_assignments']==['D','FIXED','TEMPLATE']
assert conservation['delta']['all_other_module_AST_unchanged']is True
assert conservation['delta']['all_other_source_bytes_unchanged']is True
assert not os.path.lexists(held['path'])
offline=save(HERE/'offline-review.json',{
    'schema':'promotion_v13_retry_driver_root_offline_audit_v1','checked_files':dict(sorted(checked.items())),
    'source':source,'independent_source_review':peer_ref,'source_review_passed':True,'blocking_findings':[],
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
clearance=save(C/'persistent-string-promotion-v13-retry-driver-transform-root-source-review-v1.json',{
    'schema':'promotion_v13_retry_driver_transform_root_source_review_v1','issuer':'root','source':source,
    'checked_files':{source['path']:source['sha256']},'offline_audit':offline,
    'independent_source_review':peer_ref,'source_review_passed':True,'blocking_findings':[],
    'scope':'Pure held driver source transformation only. Concrete source clearance and role authentication required before advisory source/stat execution.',
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
parameters=save(HERE/'parameters.json',params)
placed=write(held['path'],raw)
generation=save(HERE/'source-generation.json',{
    'schema':'promotion_v13_retry_driver_root_source_generation_v1',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'root_transform_source_clearance':clearance,'parameters':parameters,'conservation':conservation,
    'actual_placed_source':placed,'actual_placement_completed':True,
    'actual_driver_or_stat_executed':False,'concrete_driver_clearance_issued':False,
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'source_generation':generation,'placed_source':placed,'root_transform_clearance':clearance,'offline_pin_count':len(checked),'full_port_complete':False},sort_keys=True))
