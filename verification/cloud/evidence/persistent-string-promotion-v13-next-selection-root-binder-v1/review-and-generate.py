"""Root concrete binder review and source-only binding/companion issuance."""
import ast,copy,datetime,hashlib,json,os
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v11-draft'
H=E/'persistent-string-promotion-v13-next-selection-source-v1/binder-stage-held-v1'
HERE=Path(__file__).resolve().parent;OUT=D/'binding-generation-v1'
EXTERNAL='/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json'
checked={};buffers={}
def read(p,h):
    p=Path(p);assert p.is_relative_to(C)or(str(p)==EXTERNAL and h=='44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9')
    assert p.is_file() and not p.is_symlink() and p.stat().st_size<=16*2**20
    b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h
    assert str(p)not in checked or checked[str(p)]==h
    checked[str(p)]=h;buffers[str(p)]=b;return b
def doc(p,h):return json.loads(read(p,h))
def write(p,b):
    with p.open('xb')as f:f.write(b);f.flush();os.fsync(f.fileno())
    return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
def save(p,x):return write(p,(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())
peer_ref={'path':str(D/'binding-independent-v1/review.json'),'sha256':'de27acfccefa0d09632eed9bd50c50274ad87b4c19a3b2387b58bc02fdd3af4e'}
peer=doc(peer_ref['path'],peer_ref['sha256'])
source={'path':str(D/'binding-source-v1/build.draft03.py'),'sha256':'696e84ba4202865adad464440e4106569b1c73800689235f6660ba5b0908ba5b'}
assert peer['source']==source and peer['checked_files']=={source['path']:source['sha256']}
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert all(peer[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete','actual_binding_or_history_or_capture_created'))
for p,h in peer['required_input_pins'].items():read(p,h)
newraw=read(source['path'],source['sha256'])
oldraw=read(E/'persistent-string-promotion-boundary-selection-v10-draft/binding-source-v1/build.draft02.py','0f5c407a4c312bb797f82dda7c1b4bd2790abaf0199d24da3a8c5558713f7a58')
trees=[ast.parse(oldraw),ast.parse(newraw)]
for t in trees:
    seen=set()
    for n in t.body:
        if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in ('D','DRIVER'):
            assert n.targets[0].id not in seen;seen.add(n.targets[0].id);n.value=ast.Constant(value='__retargeted_slot__')
    assert seen=={'D','DRIVER'}
assert ast.dump(trees[0],include_attributes=False)==ast.dump(trees[1],include_attributes=False)
oldns={'__name__':'root_old_binder_source_review'};ns={'__name__':'root_concrete_binder_source_review'}
exec(compile(oldraw,'old_binder','exec'),oldns);exec(compile(newraw,source['path'],'exec'),ns)
assert ns['D']==str(D) and ns['FIXED']==oldns['FIXED']
assert ns['DRIVER']=={'path':str(D/'selection-resolution-source-v1/resolve.draft04.py'),'sha256':'780033058be9a5faf693717368a776219128c70451ef03b721004fde85845c0d'}
assert peer['required_input_pins']=={v['path']:v['sha256']for v in [*ns['FIXED'].values(),ns['DRIVER']]}
manifest=doc(H/'manifest.json','9f96ec2923d3d22529e8c5bf104d4da4d1820beb6682d04ae4077fa6b424a802')
pending=doc(H/'binding-parameters.pending.json',manifest['checked_files'][str(H/'binding-parameters.pending.json')])
inputs=doc(H/'binding-records-metadata.json',manifest['checked_files'][str(H/'binding-records-metadata.json')])
assert len(inputs['input_refs'])==inputs['file_count']==20
for p,h in inputs['input_refs'].items():read(p,h)
assert sum(len(buffers[p])for p in inputs['input_refs'])==inputs['metadata_bytes']==14827891
assert pending['recorded_utc']is None and pending['root_confirms_complete_serial_history']is None
assert pending['source_observation']=={'path':str(C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v2.json'),'sha256':'cd947d91156cddb0285a224c1f3aad158cce0080615550627464a5abd1b606ed'}
assert pending['prefix']==ns['FIXED']['prefix']
for p in (D/'boundary-bindings.draft.json',D/'history-selection.json',OUT):assert not os.path.lexists(p)
offline=save(HERE/'concrete-offline-review.json',{'schema':'promotion_v13_retry_binder_concrete_root_offline_audit_v1',
    'checked_files':dict(sorted(checked.items())),'all_other_AST_and_FIXED_metadata_unchanged':True,
    'source_review_passed':True,'blocking_findings':[],'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
root=save(C/'persistent-string-promotion-v13-binding-builder-root-source-review-v2.json',{
    'schema':'promotion_v13_binding_builder_root_source_review_v2','issuer':'root',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source':source,'independent_source_review':peer_ref,'checked_files':{source['path']:source['sha256']},
    'required_input_pins':peer['required_input_pins'],'offline_audit':offline,
    'source_review_passed':True,'blocking_findings':[],
    'scope':'Concrete source-only binding/companion generator. Original 13 ordinary jobs and all historical obligations retained; no capture, current absence, authoritative prepared history or gate is issued.',
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
OUT.mkdir()
params=copy.deepcopy(pending)
params['recorded_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
# Root has serialized all ordinary proof/audit/archive jobs. Since the accepted
# 13-job prefix, only source reviews, metadata observations and the preserved
# failed control capture have run; no additional ordinary job is omitted.
params['root_confirms_complete_serial_history']=True
parameter_ref=save(OUT/'parameters.json',params)
binding,companion,conservation=ns['build_records'](params,{p:buffers[p]for p in inputs['input_refs']})
assert conservation['input_count']==15721 and conservation['physical_bytes_stat_only']==1879160269
assert conservation['jobs']==13 and conservation['leaders']==704 and conservation['controls']==68
binding_ref=write(D/'boundary-bindings.draft.json',binding)
companion_ref=write(D/'history-selection.json',companion)
assert conservation['binding']==binding_ref and conservation['history_selection']==companion_ref
generation=save(OUT/'source-generation.json',{'schema':'promotion_v13_retry_binding_root_source_generation_v1',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source':source,'root_source_clearance':root,'parameters':parameter_ref,'conservation':conservation,
    'actual_binding':binding_ref,'actual_history_selection':companion_ref,'actual_source_records_written':True,
    'source_metadata_input_pins':inputs['input_refs'],
    'actual_prepare_or_capture_executed':False,'root_prepared_history_issued':False,
    'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'root_binder_source_review':root,'binding':binding_ref,'binding_bytes':len(binding),
    'history_selection':companion_ref,'history_selection_bytes':len(companion),'generation':generation,
    'source_only':True,'full_port_complete':False},sort_keys=True))
