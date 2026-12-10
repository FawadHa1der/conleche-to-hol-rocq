"""Seal finite reviewed source/test files; no recursive actual evidence reads."""
import ast
import datetime
import hashlib
import json
from pathlib import Path
import stat
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-gate-materialization-source-v1'
P=Path(__file__).resolve().parent
OUT=C/'persistent-string-promotion-gate-materialization-independent-source-review-v1.json'
checked={}
def sha(raw):return hashlib.sha256(raw).hexdigest()
def read(p,expected=None,size=None):
    s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve(strict=True)==p and s.st_size<8*2**20
    raw=p.read_bytes();d=sha(raw);assert expected is None or d==expected,(str(p),d)
    assert size is None or len(raw)==size
    checked[str(p)]=d;return raw
def doc(p,expected=None):return json.loads(read(p,expected))
def ref(p):return {'path':str(p),'sha256':sha(p.read_bytes())}
def write(p,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(raw)
    return {'path':str(p),'sha256':sha(raw)}
manifest=doc(H/'manifest.json','28dbe8805f28906d2b53c0e1f3f2fceb6da5279ed6bacc2f81d09df67038996e')
freeze=doc(H/'freeze.json','65bfc3839959256431b852216704ccb9b04073579da9bee9038676343169788b')
candidate=C/'persistent-string-promotion-gate-materialization-source-candidate-v1.json'
doc(candidate,'c3a37c7f658cd6084212de2e58a8ec384e93095deecb1588b774285bf749c88c')
assert manifest['file_count']==len(manifest['files'])==64 and manifest['total_bytes']==652253
assert len({v['path']for v in manifest['files']})==64
for value in manifest['files']:
    p=R/value['path'];assert value['path'].startswith('verification/cloud/')and '..'not in p.parts
    read(p,value['sha256'],value['bytes'])
assert sum(v['bytes']for v in manifest['files'])==652253
assert freeze['manifest']['sha256']==checked[str(H/'manifest.json')]and freeze['candidate']['sha256']==checked[str(candidate)]
assert freeze['final_checks']==141 and freeze['execution_authorization']is False and freeze['full_port_complete']is False
source_freeze=E/'persistent-string-promotion-gate-materialization-source-freeze-collection-v1.json'
doc(source_freeze,'07d288269052bbf7d0ee4f89bbe1ff7ba048ca2b49a5415bcd6b8f8337b9dbff')
contract_path=E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v2.json'
contract=doc(contract_path,'e03211469f1867136416b8c34121bf646e30f855683bf9e50700a3939da5f37e')
supplement_path=E/'persistent-string-promotion-gate-materialization-acceptance-contract-binding-v1.json'
supplement=doc(supplement_path,'76d8a113b8b5c98949787b2385b9370915be954cf76d34f1cb688c343b2f3591')
supplement_tools=E/'persistent-string-promotion-gate-materialization-acceptance-contract-binding-tool-collection-v1.json'
doc(supplement_tools,'3cc86edbb20a6115007472a7489ce9386d68e2183d2ba901bd3d6aaab50f327d')
source=H/'materialize.py';source_raw=read(source,'8bc23aad9e98ace228a766693bf2c76033358b9d951a83db7becfc019e02ceb4')
ns={'__name__':'_source_contract_comparison_only'};exec(compile(source_raw,str(source),'exec'),ns)
assert set(contract['exact_fields'])==set(ns['PREPARATION_ACCEPTANCE_FIELDS'].split())and len(contract['exact_fields'])==24
assert contract['future_record_path']==str(ns['PREPARATION_ACCEPTANCE'])and contract['future_record_schema']=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2'
assert contract['preparation_result_path']==str(ns['DEST']/'preparation-result.json')and contract['history_path']==str(ns['HISTORY'])
assert set(contract['required_true_fields'])=={'actual_tool_terminal_collected','actual_full_preparation_accepted','exact_reviewed_dispatch_and_full_collection_verified','both_complete_input_pass_journals_verified'}
assert set(contract['required_false_fields'])=={'independent_actual_boundary_review_accepted','independent_physical_reread_performed_by_root_metadata_helper','current_process_absence_observed','ordinary_proof_or_audit_command_job_created','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'}
assert contract['actual_record_issued']is False and contract['actual_preparation_accepted_by_this_contract']is False and contract['execution_authorization']is False
assert supplement['source']==ref(source)and supplement['acceptance_contract']==ref(contract_path)
assert supplement['request15_unchanged']is True and supplement['no_actual_acceptance_granted_by_source_contract']is True
source_result=doc(P/'source-attempt01.stdout');lifecycle=doc(P/'lifecycle-attempt04.stdout')
assert source_result['check_count']==110 and lifecycle['check_count']==24 and source_result['all_passed']is True and lifecycle['all_passed']is True
assert lifecycle['assembled_source']==ref(source)
for p,d in source_result['checked_files'].items():read(Path(p),d)
for name,count in [('protocol',50),('attestations',37),('source-templates',54)]:
    raw=read(P/('author-'+name+'.stdout'));assert raw==read(H/'attempt02'/(name+'.stdout'))
    result=json.loads(raw);assert result['check_count']==count and result['all_passed']is True
    assert read(P/('author-'+name+'.stderr'))==b''
for p in sorted(P.iterdir()):
    if p.is_file():
        assert p.name not in ('manifest.json','freeze.json')
        read(p)
review={'schema':'persistent_string_promotion_gate_materialization_independent_source_review_v1','issuer':'independent_reviewer','reviewer_agent':'/root/v8_gate_writer_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'source_review_passed','source_review_passed':True,'blocking_findings':[],'scope':'Finite physical gate-writer source, inert templates, conserved capture helpers and explicitly fictional lifecycle only; no positive actual or production proof acceptance.','source':ref(source),'source_candidate':ref(candidate),'source_manifest':ref(H/'manifest.json'),'source_freeze':ref(H/'freeze.json'),'contract':ref(H/'CONTRACT.md'),'preparation_acceptance_contract':ref(contract_path),'acceptance_contract_binding':ref(supplement_path),'checked_files':dict(sorted(checked.items())),'conserved_capture_helper_count':21,'assembled_addition_definition_count':11,'independent_source_check_count':110,'independent_fictional_lifecycle_check_count':24,'reproduced_author_protocol_check_count':50,'reproduced_author_attestation_check_count':37,'reproduced_author_source_template_check_count':54,'author_results_byte_identical':True,'fixed_findings':['Synchronous terminal null session accepted while primitive positive integer async sessions remain required.','Thirteen unchanged preparation fields compared with canonical JSON bytes, preserving value types.'],'fictional_lifecycle_substitutions':'Exact assembled main over temporary paths/argv and explicitly fictional hash-loaded materializer module, with narrow fault wrappers; no positive production acceptance.','preserved_fixture_development_failures':2,'actual_descriptors_recursively_followed':False,'actual_selected_payload_or_python_alias_read':False,'actual_preparation_or_process_scan_invoked':False,'actual_gate_or_guard_or_compiler_invoked':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
review_ref=write(OUT,review)
peer_manifest=write(P/'manifest.json',{'schema':'persistent_string_promotion_gate_materialization_independent_source_manifest_v1','checked_files':review['checked_files'],'file_count':len(checked),'independent_review':review_ref,'source_review_passed':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
peer_freeze=write(P/'freeze.json',{'schema':'persistent_string_promotion_gate_materialization_independent_source_freeze_v1','manifest':peer_manifest,'independent_review':review_ref,'source_manifest':ref(H/'manifest.json'),'source_freeze':ref(H/'freeze.json'),'source_review_passed':True,'actual_gate_or_guard_invoked':False,'proof_acceptance':False,'full_port_complete':False})
for p,d in checked.items():assert sha(Path(p).read_bytes())==d
print(json.dumps({'independent_review':review_ref,'manifest':peer_manifest,'freeze':peer_freeze,'checked_file_count':len(checked),'independent_checks':134,'reproduced_author_checks':141,'source_review_passed':True,'actual_gate_or_guard_invoked':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
