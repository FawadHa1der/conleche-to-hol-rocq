"""Finite path-only successor source freeze; no actual metadata map traversal."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'hol-remaining100-success-portable-outer-source-v2';OLD=E/'hol-remaining100-success-portable-outer-source-v1'
own='build-source.py test-source-pure.py CONTRACT.md launcher.py root-disposition-template.json outer-command-template.json exact-source-dispatch-guard.py.txt outer-delta.diff conservation.json source-pure-results.json source-tool-collection.json freeze-source.py'.split()
assert sorted(p.name for p in H.iterdir())==sorted(own)
external=[OLD/n for n in ['launcher.py','root-disposition-template.json','outer-command-template.json','exact-source-dispatch-guard.py.txt','CONTRACT.md','manifest.json','freeze.json']]+[C/'hol-remaining100-success-portable-outer-source-candidate-v1.json',E/'hol-remaining100-success-portable-outer-source-clarification-v1.json',C/'hol-remaining100-success-portable-outer-independent-source-review-v1.json',E/'hol-remaining100-success-portable-outer-independent-source-v1/manifest.json',E/'hol-remaining100-success-portable-outer-independent-source-v1/freeze.json',C/'hol-remaining100-success-portable-precommand-failure-root-disposition-v1.json']
expected={str(H/'launcher.py'):'cb31fb0263a0e8b24e2d5c65227a7de9fbbfea5a42636210b41889c73c829780',str(OLD/'launcher.py'):'dfd0c858460f8e733dcf13953a931dbe94e0fb1e6768116646aee34c11dce0f0',str(C/'hol-remaining100-success-portable-precommand-failure-root-disposition-v1.json'):'0d51437458dcaac9fc725394d619c015a733748625338677c6e8bb7ab2ee7e67',str(C/'hol-remaining100-success-portable-outer-independent-source-review-v1.json'):'65f4897258e8c0ba5f29cb94cbed78af0fcc776ea12348f950f05d7f6940de56'}
pins={}
for p in sorted([H/n for n in own]+external,key=str):
    assert p.is_relative_to(R)and p.is_file()and not p.is_symlink()and p.stat().st_size<64*2**20
    digest=hashlib.sha256(p.read_bytes()).hexdigest();assert str(p)not in expected or digest==expected[str(p)]
    pins[str(p)]=digest
def ref(p):return {'path':str(p),'sha256':pins[str(p)]}
def save(p,v):
    raw=(json.dumps(v,sort_keys=True,indent=2)+'\n').encode()
    with p.open('xb')as f:f.write(raw)
    return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
test=json.loads((H/'source-pure-results.json').read_bytes());assert test['total']==12 and test['positive']==2 and test['refusal']==10 and test['proof_acceptance']is False and test['full_port_complete']is False
failure=ref(C/'hol-remaining100-success-portable-precommand-failure-root-disposition-v1.json')
manifest=save(H/'manifest.json',{'schema':'hol_remaining100_success_portable_outer_source_manifest_v2','checked_files':pins,'file_count':len(pins),'only_source_changes':['SELF','REVIEW'],'unchanged_function_count':17,'source_test_count':12,'source_read_scope':'25 explicit source and root failure disposition metadata files; no metadata map traversal','actual_operational_execution':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(H/'freeze.json',{'schema':'hol_remaining100_success_portable_outer_source_freeze_v2','manifest':manifest,'source':ref(H/'launcher.py'),'precommand_failure_root_disposition':failure,'source_test_count':12,'actual_operational_execution':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
candidate=save(C/'hol-remaining100-success-portable-outer-source-candidate-v2.json',{'schema':'hol_remaining100_success_portable_outer_source_candidate_v2','scope':'source-only two-path successor; all other module AST identical','outer':ref(H/'launcher.py'),'contract':ref(H/'CONTRACT.md'),'manifest':manifest,'freeze':freeze,'baseline_outer':ref(OLD/'launcher.py'),'baseline_independent_source_review':ref(C/'hol-remaining100-success-portable-outer-independent-source-review-v1.json'),'precommand_failure_root_disposition':failure,'root_disposition_template':ref(H/'root-disposition-template.json'),'outer_command_template':ref(H/'outer-command-template.json'),'only_source_changes':['SELF','REVIEW'],'source_test_count':12,'unchanged_function_count':17,'exact_input_count':20,'exact_output_count':5,'historical_leaders':235,'historical_controls':18,'historical_record_is_live_absence':False,'independent_source_review':None,'root_source_review':None,'actual_root_activation':None,'actual_command_request':None,'actual_session':None,'actual_terminal_collection':None,'actual_output_parts':None,'ready':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
for path,digest in pins.items():assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==digest
print(json.dumps({'candidate':candidate,'manifest':manifest,'freeze':freeze,'outer':ref(H/'launcher.py'),'command_template':ref(H/'outer-command-template.json'),'disposition_template':ref(H/'root-disposition-template.json'),'contract':ref(H/'CONTRACT.md'),'file_count':len(pins),'source_test_count':12,'actual_operational_execution':False,'proof_acceptance':False,'full_port_complete':False}))
