"""Place a held capture-packet builder using the already scoped pure transform."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v11-draft'
B=E/'persistent-string-promotion-v13-next-selection-root-binder-v1'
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
root_ref={'path':str(C/'persistent-string-promotion-v13-retry-binder-capture-transform-root-source-review-v1.json'),'sha256':'79795b59eb9baba19ffdecced2ee4078ad6ff42a504a29f5bba609d99bd2ecae'}
root=doc(root_ref['path'],root_ref['sha256'])
assert root['issuer']=='root' and root['scoped_source_review_passed']is True and root['blocking_findings']==[]
assert root['scope_apis']==['build_binder','build_capture_builder'] and root['excluded_apis']==['validate_resolved_declaration']
offline=doc(root['offline_audit']['path'],root['offline_audit']['sha256'])
for p,h in offline['checked_files'].items():read(p,h)
source=root['source'];assert source['sha256']=='087c1d68b99a85766c0a03f0abae0d74f4e6f92575b2f3df120d132851fd9903'
g=doc(B/'source-generation.json','9f919f2435472523e6b14ba75f885d8358ee6c37ebe458439a6feb06cd866067')
binder_params=doc(g['parameters']['path'],g['parameters']['sha256'])
params={'schema':'promotion_v13_retry_capture_builder_parameters_v1','binder_parameters':binder_params,
    'binder_root':{'path':str(C/'persistent-string-promotion-v13-binding-builder-root-source-review-v2.json'),'sha256':'fab9f2afed4e1c87d2015cca6683adf11d4d145f22fd3095591e010ceebb5898'},
    'binder_peer':{'path':str(D/'binding-independent-v1/review.json'),'sha256':'de27acfccefa0d09632eed9bd50c50274ad87b4c19a3b2387b58bc02fdd3af4e'},
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
for d in (params['binder_root'],params['binder_peer'],g['actual_placed_source']):read(d['path'],d['sha256'])
ns={'__name__':'root_reviewed_capture_builder_transform'}
exec(compile(read(source['path'],source['sha256']),source['path'],'exec'),ns)
files,conservation=ns['build_capture_builder'](params,buffers)
target=str(D/'capture-packet-source-v1/build.draft02.py');assert set(files)=={target}
assert conservation['delta']['changed_assignments']==['ACCEPTANCE_CONTRACT','CAPTURE','D','FIXED','ROOT_LAUNCH']
assert conservation['delta']['all_other_module_AST_unchanged']is True and conservation['delta']['all_other_source_bytes_unchanged']is True
assert conservation['same_materializer_collector_summary_core_compact_and_generic_downstream']is True
assert conservation['same_actual_acceptance_v8_and_destination_v10']is True
param_ref=save(HERE/'parameters.json',params)
placed=write(target,files[target])
generation=save(HERE/'source-generation.json',{
    'schema':'promotion_v13_retry_capture_builder_root_source_generation_v1',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'scoped_root_transform_clearance':root_ref,'parameters':param_ref,'conservation':conservation,
    'actual_placed_source':placed,'actual_placement_completed':True,
    'concrete_builder_source_clearance_issued':False,'capture_packet_generated':False,
    'actual_prepare_or_capture_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'source_generation':generation,'placed_source':placed,'bytes':len(files[target]),
    'offline_metadata_pins':len(checked),'full_port_complete':False},sort_keys=True))
