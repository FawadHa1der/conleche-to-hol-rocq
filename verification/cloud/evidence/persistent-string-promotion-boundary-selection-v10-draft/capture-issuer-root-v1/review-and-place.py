"""Review exact source deltas and place two inert sources; issue no request."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
G=D/'capture-issuer-generation-v1';P=D/'capture-issuer-independent-v1'
L=E/'persistent-string-promotion-boundary-preparation-root-launch-v10'
H=E/'persistent-string-promotion-boundary-preparation-source-v9'
checked={};buffers={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink()
 b=p.read_bytes();assert len(b)<=16*2**20;sha=hashlib.sha256(b).hexdigest()
 assert h is None or sha==h,(str(p),sha,h)
 assert str(p)not in checked or checked[str(p)]==sha;checked[str(p)]=sha;buffers[str(p)]=b;return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(p,j):
 b=(json.dumps(j,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
assert sys.flags.isolated and sys.dont_write_bytecode
peer=doc(P/'review.json','965758d37f7cc519f3e75bdbead18d4a2937f91f5d45f9dd28a9a4bcc2946bed')
assert peer['source_review_passed']is True and peer['blocking_findings']==[]and peer['check_count']==162
for k in ['candidate_imported_or_executed','actual_request_issued','actual_runtime_command_requested','runtime_admission','execution_authorization','proof_acceptance','full_port_complete']:assert peer[k]is False
manifest=doc(P/'manifest.json','58e30ec59af310c7c078658fca2f8d146b319da42b23fb8262f9251f5be4269e')
for p,h in manifest['files'].items():read(p,h)
assert len(manifest['files'])==30
doc(P/'freeze.json','d33a5b90903d93ff3581c9cef7416dea71e075da1f91af0a3a89ab43a5ae3dca')
generation=doc(G/'source-generation.json','f095d24cff247dca6ebdca9b6c2f95595d6acf7b36f793f008dbfeb423343441')
for p,h in generation['checked_source_metadata'].items():read(p,h)
candidate=read(G/'issue-request.held.py','90a6a3fcc5ab86762928af4f8944381f5f4782e12da831bf7ac52c78f5a13396')
conservation=generation['conservation'];baseline=read(conservation['baseline']['path'],conservation['baseline']['sha256'])
assert len(candidate)==3544 and len(conservation['exact_literal_changes'])==6
expected=baseline
for row in conservation['exact_literal_changes']:
 old=repr(row['old']).encode();new=repr(row['new']).encode()
 assert row['count']==1 and expected.count(old)==1
 expected=expected.replace(old,new)
assert candidate==expected
ast.parse(candidate)
assert conservation['unchanged_definitions']==['read','save']
assert conservation['all_other_module_AST_unchanged']is True and conservation['raw_resource_terminal_request_and_acceptance_predicates_unchanged']is True
capture_path=C/'persistent-string-promotion-boundary-preparation-root-source-review-v9.json'
capture=doc(capture_path,'5d7683c660f93f8f42856ea53bc4082c1e47d9e521030b118529e2e750ff9d8b')
assert capture['issuer']=='root'and capture['source_review_passed']is True and capture['blocking_findings']==[]
assert capture['execution_authorization']is capture['proof_acceptance']is capture['full_port_complete']is False
assert generation['capture_root_source_review']==ref(capture_path)
params=doc(G/'parameters.json','067bef0e137d5230834fb7f6466ddd35d3fc9b7e4276d8102cb7bfbb36094b42')
assert params==generation['parameters']and params['descriptors']['root_source_review']==ref(capture_path)
assert params['paths']['root_launch']==str(L)
request=doc(H/'root-request-template.json',capture['checked_files'][str(H/'root-request-template.json')])
command=doc(H/'command-template.json',capture['command_template']['sha256'])
assert request['issued_utc']is None and request['runner_root_source_review']=={'path':str(capture_path),'sha256':None}
assert command['argv'][-1]is None and len(command['argv'])==9
assert command['argv'][5]==request['source']['path']and command['argv'][6]==command['argv'][7]==request['source']['sha256']
confirmer=read(H/'acceptance/confirm-preparation.candidate.py','7bd9e63cbd564c6855c62ec3f1df3f1c8ad97ccac0643b6ec592ffa052b528c3')
directory=doc(P/'directory-contract.json','f1bc351884fbbf1e742e1629b409826871495faa0eb5088495cf90ef582de816')
assert directory['directory']==str(L)and directory['direct_child_limit']==32 and directory['planned_fixed_count']==6
assert directory['future_census_admitted']is False and directory['no_poll_or_evidence_pruning_to_fit_cap']is True
assert directory['copied_confirmer_source']=={'path':str(L/'confirm-preparation.py'),'sha256':hashlib.sha256(confirmer).hexdigest()}
assert generation['future_operational_source_path']==str(L/'issue-request.py')
read(Path(__file__))
assert not L.exists()and not L.is_symlink()
L.mkdir(exist_ok=False)
for name,b in [('issue-request.py',candidate),('confirm-preparation.py',confirmer)]:
 with(L/name).open('xb')as f:f.write(b)
 read(L/name,hashlib.sha256(b).hexdigest())
assert sorted(p.name for p in L.iterdir())==['confirm-preparation.py','issue-request.py']
stamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
audit=save(O/'offline-review.json',{'schema':'promotion_v13_capture_issuer_root_offline_review_v1','issuer':'root','recorded_utc':stamp,'checked_files':dict(sorted(checked.items())),'independent_source_review':ref(P/'review.json'),'source_generation':ref(G/'source-generation.json'),'all_six_literal_changes_and_other_bytes_verified':True,'source_review_passed':True,'blocking_findings':[],'two_concrete_sources_placed_only':True,'actual_request_issued':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
runtime={str(p):checked[str(p)]for p in [L/'issue-request.py',L/'confirm-preparation.py',capture_path,H/'command-template.json',H/'root-request-template.json']}
root=save(C/'persistent-string-promotion-v13-capture-issuer-root-source-review-v1.json',{'schema':'promotion_v13_capture_issuer_root_source_review_v1','issuer':'root','recorded_utc':stamp,'checked_files':dict(sorted(runtime.items())),'source':ref(L/'issue-request.py'),'confirmer_source':ref(L/'confirm-preparation.py'),'capture_root_source_review':ref(capture_path),'independent_source_review':ref(P/'review.json'),'offline_root_review':audit,'source_review_passed':True,'blocking_findings':[],'independent_checks':162,'exact_literal_retargets':6,'all_other_source_bytes_unchanged':True,'future_dispatch_required_root_source_review_sha256':checked[str(capture_path)],'directory_contract':ref(P/'directory-contract.json'),'finite_directory_current_source_children':2,'future_finite_directory_all_actual_children_must_fit_32':True,'future_poll_count_unknown':True,'separate_capture_and_actual_acceptance_closures_remain_required':True,'actual_request_issued':False,'actual_capture_performed':False,'final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'root_source_review':root,'offline_root_review':audit,'concrete_sources_placed':2,'offline_checked_files':len(checked),'actual_request_issued':False,'full_port_complete':False},sort_keys=True))
