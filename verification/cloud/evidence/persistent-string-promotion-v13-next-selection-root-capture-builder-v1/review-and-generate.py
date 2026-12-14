"""Review concrete packet builder and exclusively place six held capture files."""
import ast,copy,datetime,hashlib,json,os
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v11-draft'
H=E/'persistent-string-promotion-v13-next-selection-source-v1/capture-packet-held-v1'
HERE=Path(__file__).resolve().parent;OUT=D/'capture-packet-generation-v1'
CAPTURE=E/'persistent-string-promotion-boundary-preparation-source-v10'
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
    p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb')as f:f.write(b);f.flush();os.fsync(f.fileno())
    return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
def save(p,x):return write(p,(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())
peer_ref={'path':str(D/'capture-packet-independent-v1/review.json'),'sha256':'0c61a0eca6a46407ced0bff614262cce12b992c211011162250f846d59a84097'}
peer=doc(peer_ref['path'],peer_ref['sha256'])
source={'path':str(D/'capture-packet-source-v1/build.draft02.py'),'sha256':'7b40531d5445c4c939c22c758629506cfa33a8642daa57c6db42ce89bcc7e4b3'}
assert peer['source']==source and peer['checked_files']=={source['path']:source['sha256']}
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert all(peer[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete','actual_capture_packet_or_binding_or_runtime_execution_performed'))
for p,h in peer['required_direct_input_pins'].items():read(p,h)
newraw=read(source['path'],source['sha256'])
oldraw=read(E/'persistent-string-promotion-boundary-selection-v10-draft/capture-packet-source-v1/build.py','39fba8d1d8358ec4d28ea47c0f87941eb549a281ca401d2d36d3683b7ebcc6c9')
trees=[ast.parse(oldraw),ast.parse(newraw)]
slots={'D','CAPTURE','ROOT_LAUNCH','ACCEPTANCE_CONTRACT','FIXED'}
for t in trees:
    seen=set()
    for n in t.body:
        if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in slots:
            assert n.targets[0].id not in seen;seen.add(n.targets[0].id);n.value=ast.Constant(value='__retargeted_slot__')
    assert seen==slots
assert ast.dump(trees[0],include_attributes=False)==ast.dump(trees[1],include_attributes=False)
oldns={'__name__':'root_old_capture_packet_source'};ns={'__name__':'root_concrete_capture_packet_source'}
exec(compile(oldraw,'old_packet','exec'),oldns);exec(compile(newraw,source['path'],'exec'),ns)
assert ns['D']==str(D) and ns['CAPTURE']==str(CAPTURE)
assert ns['ROOT_LAUNCH']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v11')
assert ns['ACCEPTANCE_CONTRACT']==str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json')
assert ns['ACCEPTANCE']==oldns['ACCEPTANCE'] and ns['BASELINES']==oldns['BASELINES']
expected=copy.deepcopy(oldns['FIXED']);expected.update(
    binder={'path':str(D/'binding-source-v1/build.draft03.py'),'sha256':'696e84ba4202865adad464440e4106569b1c73800689235f6660ba5b0908ba5b'},
    binder_peer={'path':str(D/'binding-independent-v1/review.json'),'sha256':'de27acfccefa0d09632eed9bd50c50274ad87b4c19a3b2387b58bc02fdd3af4e'},
    path_proposal={'path':str(E/'persistent-string-promotion-v13-root-path-proposal-v2/paths.json'),'sha256':'55b15c2509667ad54756b9e52658a78af765204175220d85989c4dcbb7e06028'})
assert ns['FIXED']==expected
params=doc(H/'parameters.json','ef8566ef9e9a43f35380914c039d6aff6f5d2e969cd9f60523a22299b8024f4c')
inputs=doc(H/'metadata.json','39c1c8c9f923b80150f35b85ea84340f14ed710c17b49b435b2385a76518196e')
assert inputs['module_source']==source and len(inputs['input_refs'])==inputs['file_count']==45
for p,h in inputs['input_refs'].items():read(p,h)
assert sum(len(buffers[p])for p in inputs['input_refs'])==inputs['metadata_bytes']==18019184
expected_outputs={str(CAPTURE/n)for n in ('prepare.py','command-template.json','root-request-template.json','terminal-collection-contract.json','acceptance/confirm-preparation.candidate.py')}|{ns['ACCEPTANCE_CONTRACT']}
assert not(set(inputs['input_refs'])&expected_outputs)
for p in inputs['input_refs']:
    assert not p.startswith(str(CAPTURE)+'/') and not p.startswith(str(OUT)+'/')
for p in [*expected_outputs,str(OUT)]:assert not os.path.lexists(p)
offline=save(HERE/'concrete-offline-review.json',{'schema':'promotion_v13_retry_capture_packet_concrete_root_offline_audit_v1',
    'checked_files':dict(sorted(checked.items())),'all_other_AST_and_BASELINES_unchanged':True,
    'complete_45_inputs_disjoint_from_six_outputs':True,'source_review_passed':True,'blocking_findings':[],
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
root=save(C/'persistent-string-promotion-v13-capture-packet-root-source-review-v2.json',{
    'schema':'promotion_v13_capture_packet_root_source_review_v2','issuer':'root',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source':source,'independent_source_review':peer_ref,'checked_files':{source['path']:source['sha256']},
    'required_direct_input_pins':peer['required_direct_input_pins'],'offline_audit':offline,
    'source_review_passed':True,'blocking_findings':[],
    'scope':'Concrete pure six-file packet generator only. All runtime entry points, request issuance, preparation, capture and acceptance remain unexecuted.',
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
OUT.mkdir()
parameter_ref=save(OUT/'parameters.json',params)
files,conservation=ns['build_packet'](params,{p:buffers[p]for p in inputs['input_refs']})
assert set(files)==expected_outputs and conservation['checked_metadata_files']==inputs['input_refs']
for k in ('full11_terminal_contract_preserved','exact_baseline_interpreter_loader_preserved','late_runner_review_sha_and_issued_time_still_null','actual_command_request_and_request_hash_still_null'):assert conservation[k]is True
for k in ('binding_or_history_generation_called','actual_runtime_main_called','actual_preparation_accepted','execution_authorization','proof_acceptance','full_port_complete'):assert conservation[k]is False
placed={p:write(p,b)for p,b in sorted(files.items())}
assert placed==conservation['files']
generation=save(OUT/'source-generation.json',{
    'schema':'promotion_v13_retry_capture_packet_root_source_generation_v1',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source':source,'root_source_clearance':root,'parameters':parameter_ref,'conservation':conservation,
    'actual_placed_files':placed,'source_metadata_input_pins':inputs['input_refs'],
    'actual_six_source_files_placed':True,'actual_prepare_or_capture_executed':False,
    'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'root_packet_builder_review':root,'generation':generation,'placed_files':placed,
    'total_source_bytes':sum(map(len,files.values())),'full_port_complete':False},sort_keys=True))
