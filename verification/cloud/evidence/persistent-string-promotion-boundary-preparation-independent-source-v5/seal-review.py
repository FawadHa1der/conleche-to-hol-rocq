from pathlib import Path
import hashlib,json,datetime
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-preparation-source-v5';P=E/'persistent-string-promotion-boundary-preparation-independent-source-v5'
checked={}
def read(p,h=None):
 p=Path(p);b=p.read_bytes();got=hashlib.sha256(b).hexdigest()
 if h is not None:assert got==h,(str(p),got,h)
 if str(p)in checked:assert checked[str(p)]==got
 checked[str(p)]=got;return b
def ref(p,h=None):read(p,h);return {'path':str(p),'sha256':checked[str(p)]}
def save(p,v):
 with Path(p).open('x')as f:f.write(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n')
m=json.loads(read(H/'manifest.json','d6229bb560809a42b4c4643ef40f346b83b1f6b2b862c2b77852e08c7d681fe2'));assert len(m['checked_files'])==40
for p,h in m['checked_files'].items():read(p,h)
f=json.loads(read(H/'freeze.json','6fcf282bfaedf57b02386d3a6b0d5dd412feeb90692ef73b678162dd1d88012a'))
assert f['manifest']==ref(H/'manifest.json')
source=ref(H/'prepare.py','17f8d48185a01286518361aea1582f75400b313fea87ccf208e636fa0143806e');assert f['source']==source
cp=C/'persistent-string-promotion-boundary-preparation-source-candidate-v5.json'
candidate=ref(cp,'1879fa338c6c2123a47c8f3fc4880d6c8502d1e79c8707c39c44c57819d397fe')
assert all(json.loads(read(cp))[k]is False for k in ('proof_acceptance','full_port_complete','execution_authorization'))
ref(E/'persistent-string-promotion-boundary-preparation-source-freeze-collection-v5.json')
rejection=ref(C/'persistent-string-promotion-boundary-preparation-independent-source-rejection-v4.json','1c851a54a93e8bc30544c624a71a6361151cde6185806a5d6779e17a3fa84f85')
correction=ref(C/'persistent-string-promotion-boundary-preparation-template-correction-independent-review-v4.json','4c92f38d5b99d95bdb72052327745f8550d63e3386252fa2fe036706e80a215b')
results=json.loads(read(P/'final-results.json'));assert results['passed']==len(results['checks'])==56
for p,h in results['checked_files'].items():read(p,h)
tool=json.loads(read(P/'final-tool-collection.json'));assert tool['result']['chunk_id']=='8b0371'and tool['result']['exit_code']==0 and json.loads(tool['result']['output'])==results
child=json.loads(read(P/'child-builder-results.json','4585223218cb4bef17e4cad693d8f05d8bf04a829c4bb78339a64f775437dd25'));assert child['source_only_checks']==len(child['checks'])==14 and child['builder_main_executed']is False
for p,h in child['source_paths_and_pins'].items():read(p,h)
ref(P/'child-builder-check.py','3fb974878b94825a20b3d84ac334bac97354af6e90312737c03e54e04266ecd6');ref(P/'child-builder-tool-collection.json','ab3f1d1a388e49439327ad96dad27fd43941d68d39fc03279247877410363eaf')
author=json.loads(read(H/'fictional-results-final.json'));assert author['total']==len(author['cases'])==45
assert json.loads(read(H/'routing-results.json'))['total']==8
adapt=json.loads(read(H/'fixture-adaptation.json'));fixture=read(E/'persistent-string-promotion-boundary-preparation-source-v4/test-fictional.py').decode()
for old,new in adapt['literal_changes'].items():assert old in fixture;fixture=fixture.replace(old,new)
assert fixture.encode()==read(H/'test-fictional.py')
old=json.loads(read(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v5.json'));new=json.loads(read(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v6.json'))
assert set(old)==set(new) and [k for k in old if old[k]!=new[k]]==['tool_terminal_collection_path']
assert new['tool_terminal_collection_path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v6/tool-terminal-collection.json')
assert m['declared_input_count']==4406 and m['declared_input_bytes']==1447178310 and m['externally_declared_binding']=={'path':str(E/'persistent-string-promotion-boundary-selection-v6/boundary-bindings.draft.json'),'sha256':'6dda92aceb32de000ba451828f85c5744c78afa5d6139f29a8d7d01ac59617ad'}
for p in sorted(P.iterdir()):assert p.is_file();read(p)
report={'schema':'persistent_string_promotion_boundary_preparation_independent_source_review_v5','reviewer':'hol_outer_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'scope':'Narrow physical-capture source V5 successor of source9e3 with eight fixed generation/census assignments only; corrected0702 command-template ancestry and exact loader-to-main argument routing independently checked.','source':source,'candidate':candidate,'author_manifest':ref(H/'manifest.json'),'author_freeze':ref(H/'freeze.json'),'contract':ref(H/'CONTRACT.md'),'command_template':ref(H/'command-template.json'),'root_request_template':ref(H/'root-request-template.json'),'terminal_contract':ref(H/'terminal-collection-contract.json'),'acceptance_contract':ref(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v6.json'),'required_prior_template_rejection':rejection,'prior_corrected_template_review':correction,'externally_declared_binding':m['externally_declared_binding'],'declared_input_count':4406,'declared_input_bytes':1447178310,'checked_files':dict(sorted(checked.items())),'verification':{'unchanged_function_class_definitions':25,'changed_assignments':8,'all_other_module_AST_and_bytes_unchanged':True,'independent_final_source_and_argument_checks':56,'independent_builder_checks':14,'author_source_fixture_cases_authenticated':45,'author_argument_cases_authenticated':8,'author_fixture_only_three_literal_adaptations_verified':True,'nineargv_source_SHA_duplicated_at6_and7':True,'actual_main_first_source_read_checked_with_fictional_reader':True,'full11_collection20_outcome17_binding14_preparation10_request_unchanged':True,'retained_first_pass_streamed_second_pass_and_final_all_identity_checks_unchanged':True,'all8192_256MiB_2GiB_caps_unchanged':True,'full_production_prepare_once_and_seven_tuple_contract_unchanged':True,'unchanged_bindings_v5_outputs_materializer43ef_and_rootda660':True,'acceptance_contract_only_collection_path_changes':True},'preserved_review_failure':{'tool_chunk':'19f36b','exit_code':1,'cause':'Checker guessed refs instead of inherited preflight argument pins; exact original code/return preserved and corrected source-AST predicate check passed8b0371.','production_source_unchanged':True},'limitations':['External binding bytes and selected input contents were not read;4406/1447178310 are exact supplied declarations, not an independent payload census. Root and actual full capture must validate them.','Only source-selected assignments and initial main argument statements ran with an explicit fictional read_leaf. The real loader, capture main, filesystem capture, full prepare, scan, gate and compiler were not executed.','The unchanged larger fixture suite was authenticated, not rerun by this reviewer. The author45 cases include disposable fictional leaves and mocks; empty-binding refusal is not full preparation acceptance.','Root reported actual43674 failed an ancestor link-count identity check. Its actual records were not opened by this source review. No identity predicate is weakened; all workspace writers must remain paused during the future physical capture.','Frozen V4 failed template and incorrect positive review remain preserved and superseded by rejection1c851. This source uses only corrected0702 ancestry; exact fresh template9935 remains inert until root activation.','This source clearance grants no execution, proof, full-port or actual-preparation acceptance. Root must bind complete actual terminal evidence and all later boundary predicates.'],'actual_binding_or_payload_read':False,'actual_capture_or_prepare_executed':False,'actual_process_resource_or_toolchain_calls':False,'runtime_maps_followed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
rp=C/'persistent-string-promotion-boundary-preparation-independent-source-review-v5.json';save(rp,report);rr=ref(rp)
manifest={'schema':'persistent_string_promotion_capture_v5_independent_source_manifest_v1','checked_files':dict(sorted(checked.items())),'file_count':len(checked),'review':rr,'proof_acceptance':False,'full_port_complete':False,'execution_authorization':False};save(P/'manifest.json',manifest)
freeze={'schema':'persistent_string_promotion_capture_v5_independent_source_freeze_v1','manifest':ref(P/'manifest.json'),'review':rr,'independent_checks':70,'proof_acceptance':False,'full_port_complete':False,'execution_authorization':False};save(P/'freeze.json',freeze)
print(json.dumps({'review':rr,'manifest':ref(P/'manifest.json'),'freeze':ref(P/'freeze.json'),'checked_files':manifest['file_count'],'independent_checks':70,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
