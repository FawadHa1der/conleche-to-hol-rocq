"""Root concrete capture-source clearance. No runtime entry point is invoked."""
import copy,datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v11-draft'
HERE=Path(__file__).resolve().parent
EXTERNAL='/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json'
checked={};buffers={}
def read(p,h):
    p=Path(p);assert p.is_relative_to(C)or(str(p)==EXTERNAL and h=='44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9')
    assert p.is_file() and not p.is_symlink() and p.stat().st_size<=16*2**20
    b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h
    assert str(p)not in checked or checked[str(p)]==h
    checked[str(p)]=h;buffers[str(p)]=b;return b
def doc(p,h):return json.loads(read(p,h))
def save(p,x):
    b=(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(b)
    return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
peer_ref={'path':str(D/'capture-concrete-independent-v1/review.json'),'sha256':'71263820c49e48ad42c427a972a4cbe401c437a8336d7e1f37f7d7f3cf7f6132'}
peer=doc(peer_ref['path'],peer_ref['sha256'])
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
for k in ('all_consumer_function_bodies_unchanged','closed24_acceptance_schema_preserved','exact_loader_and_null_issuance_fields_preserved','full11_terminal_contract_preserved'):assert peer[k]is True
for k in ('actual_consumer_or_issuer_executed','actual_request_or_acceptance_issued','execution_authorization','final_U_selected','full_port_complete','proof_acceptance','runtime_admission'):assert peer[k]is False
assert peer['actual_N']==15721 and peer['actual_P_stat_only']==1879160269
for p,h in peer['checked_files'].items():read(p,h)
for p,h in peer['separate_direct_authenticated_runtime_inputs'].items():read(p,h)
derivation_ref=peer['exact_six_output_rederivation'];doc(derivation_ref['path'],derivation_ref['sha256'])
gen_ref={'path':str(D/'capture-packet-generation-v1/source-generation.json'),'sha256':'5ec9fb0c1776e25c201eaa4f0ae91d3080469e67061a6b5ca1a9d20d98cce5e4'}
generation=doc(gen_ref['path'],gen_ref['sha256']);assert peer['source_generation']==gen_ref
assert generation['actual_six_source_files_placed']is True and generation['actual_prepare_or_capture_executed']is False
root_source=generation['root_source_clearance'];builder_root=doc(root_source['path'],root_source['sha256'])
assert builder_root['source_review_passed']is True and builder_root['blocking_findings']==[]
source=generation['source'];assert builder_root['source']==source
raw=read(source['path'],source['sha256'])
params=doc(generation['parameters']['path'],generation['parameters']['sha256'])
for p,h in generation['source_metadata_input_pins'].items():read(p,h)
ns={'__name__':'root_reviewed_pure_capture_packet'}
exec(compile(raw,source['path'],'exec'),ns)
files,conservation=ns['build_packet'](params,{p:buffers[p]for p in generation['source_metadata_input_pins']})
assert len(files)==6 and ns['same'](conservation,generation['conservation'])
assert set(files)==set(generation['actual_placed_files'])
for p,b in files.items():assert b==read(p,generation['actual_placed_files'][p]['sha256'])
assert sum(map(len,files.values()))==47757
original_path=C/'persistent-string-promotion-boundary-preparation-root-source-review-v9.json'
original=doc(original_path,'5d7683c660f93f8f42856ea53bc4082c1e47d9e521030b118529e2e750ff9d8b')
old_capture=E/'persistent-string-promotion-boundary-preparation-source-v9'
fixed={p:h for p,h in original['checked_files'].items()if not p.startswith(str(old_capture)+'/') and p!=str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json')}
assert len(fixed)==4
operational=fixed|{p:d['sha256']for p,d in generation['actual_placed_files'].items()}
assert len(operational)==10 and operational==peer['checked_files']
assert sum(len(read(p,h))for p,h in operational.items())==4200386
direct={params['binding']['path']:params['binding']['sha256'],params['selected_history']['path']:params['selected_history']['sha256']}
assert direct==peer['separate_direct_authenticated_runtime_inputs']
assert sum(len(read(p,h))for p,h in direct.items())==3379270
collection_path=D/'capture-packet-generation-v1/tool-return.json'
collection_bytes=collection_path.read_bytes();collection=json.loads(collection_bytes)
assert collection['tool']=='exec_command' and collection['result']['chunk_id']=='55b2f3' and collection['result']['exit_code']==0 and 'session_id'not in collection['result']
assert collection['arguments']=={'cmd':'/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -I -B verification/cloud/evidence/persistent-string-promotion-v13-next-selection-root-capture-builder-v1/review-and-generate.py','workdir':str(R),'max_output_tokens':2800}
printed=json.loads(collection['result']['output'])
assert printed['generation']==gen_ref and printed['placed_files']==generation['actual_placed_files']
read(collection_path,hashlib.sha256(collection_bytes).hexdigest())
offline=save(HERE/'offline-review.json',{'schema':'promotion_v13_retry_concrete_capture_root_offline_source_review_v1',
    'checked_files':dict(sorted(checked.items())),'independent_source_review':peer_ref,'source_generation':gen_ref,
    'exact_six_file_pure_rederivation_passed':True,'source_review_passed':True,'blocking_findings':[],
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
record=copy.deepcopy(original)
record.update(schema='persistent_string_promotion_boundary_preparation_root_source_review_v10',
    recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),source=peer['source'],
    command_template=peer['command_template'],acceptance_helper=generation['actual_placed_files'][str(E/'persistent-string-promotion-boundary-preparation-source-v10/acceptance/confirm-preparation.candidate.py')],
    checked_files=dict(sorted(operational.items())),independent_source_review=peer_ref,offline_root_source_review=offline,
    separate_required_runtime_data_inputs=direct,expected_input_count=15721,expected_input_bytes=1879160269)
assert all(record[k]is False for k in ('actual_capture_performed','actual_full_preparation_accepted','compiler_launch_authorized','execution_authorization','final_physical_and_phase_admission_passed','full_port_complete','proof_acceptance'))
assert record['source_review_passed']is True and record['concrete_request_issuer_review_still_required']is True
root=save(C/'persistent-string-promotion-boundary-preparation-root-source-review-v10.json',record)
print(json.dumps({'concrete_root_source_review':root,'runtime_source_pin_count':len(operational),
    'runtime_source_bytes':4200386,'separate_binding_history_bytes':3379270,'offline_pin_count':len(checked),'full_port_complete':False},sort_keys=True))
