"""Seal finite source/control evidence; never opens selected binding or payloads."""
import copy,datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-preparation-source-v4';P=E/'persistent-string-promotion-boundary-preparation-independent-source-v4';checked={}
def raw(p,h=None):
 assert not str(p).endswith('boundary-bindings.draft.json')and not str(p).endswith('.tar.gz')
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest()
 if h is not None:assert d==h,str(p)
 assert str(p)not in checked or checked[str(p)]==d
 checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(p,v):
 b=(json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
cp=C/'persistent-string-promotion-boundary-preparation-source-candidate-v4.json'
candidate=doc(cp,'ddb5c018fc6bb62ce366cf158007cce88df9e5aa637c04c8380a78c2e9b052d3')
manifest=doc(H/'manifest.json','c0300901b3d891badaa5c3f5bf0e9137c9b03cf51aad3246f2e0b14e5f71be83')
doc(H/'freeze.json','dd8cfa333ab97cd106bb5c29e0a562d3e8dcaa423a459e591ba46624e2ffeca6')
assert len(manifest['checked_files'])==35
for p,h in manifest['checked_files'].items():assert p.startswith(str(C)+'/');raw(Path(p),h)
raw(E/'persistent-string-promotion-boundary-preparation-source-freeze-collection-v4.json')
selection_path=E/'persistent-string-promotion-boundary-selection-v5/selection-freeze-v3.json'
selection=doc(selection_path,'a960c5de066f2e8309b1f4d080b687b0316e76ab9b867004fe49a89fee9816d5')
assert {k:selection['binding'][k]for k in ('path','sha256')}==candidate['binding']
assert selection['input_count']==candidate['expected_input_count']==4282 and selection['total_stat_bytes']==candidate['expected_input_bytes']==1432216344
for p in sorted(P.iterdir()):
 if p.is_file():raw(p)
results=doc(P/'results.json');assert results['passed']==54 and results['actual_binding_or_inputs_read']is False
assert doc(P/'builder-same-line-counterexample.json')['missing_expected_bytes_reproduced']is True
assert doc(P/'builder-counterexample-resolution.json')['same_line_counterexample_resolved']is True
assert raw(P/'builder-before.py')==raw(H/'build-v4.attempt01.py')
old=doc(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v2.json')
new=doc(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v5.json');expected=copy.deepcopy(old)
expected.update(future_record_path=str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json'),
 history_path=str(E/'persistent-string-promotion-boundary-bindings-v5/post-disposition-history.json'),
 preparation_result_path=str(E/'persistent-string-promotion-boundary-bindings-v5/preparation-result.json'),
 tool_terminal_collection_path=str(E/'persistent-string-promotion-boundary-preparation-root-launch-v5/tool-terminal-collection.json'))
assert new==expected and len(new['exact_fields'])==24
adaptation=doc(H/'fictional-test-adaptation.json');old_test=raw(E/'persistent-string-promotion-boundary-preparation-source-v3/test-fictional.py').decode()
for a,b in adaptation['changes']:old_test=old_test.replace(a,b)
assert old_test.encode()==raw(H/'test-fictional.py')
fixtures=doc(H/'fictional-results-final.json');assert fixtures['total']==45 and fixtures['positive']==11 and fixtures['refusal']==34
assert doc(H/'builder-fix-tests.json')['passed']==4
for key in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):assert candidate[key]is False
report={'schema':'persistent_string_promotion_boundary_preparation_independent_source_review_v4','reviewer':'hol_outer_peer',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],
 'candidate':ref(cp),'source':candidate['source'],'author_manifest':ref(H/'manifest.json'),'author_freeze':ref(H/'freeze.json'),
 'command_template':candidate['command_template'],'terminal_contract':candidate['terminal_contract'],'root_request_template':candidate['root_request_template'],
 'declared_binding':candidate['binding'],'declared_input_count':4282,'declared_input_bytes':1432216344,'selection_metadata_declaration':ref(selection_path),
 'checked_files':dict(sorted(checked.items())),
 'verification':{'independent_checks_passed':54,'unchanged_function_and_class_definitions':25,'exact_selected_assignment_slots':13,'all_other_module_ast_unchanged':True,'all_bytes_outside_selected_assignments_unchanged':True,
 'author_source_and_control_files_rehashed':35,'inherited45_fixture_source_adaptation_exact':True,'inherited45_fixture_result_inspected_not_rerun':True,'author4_builder_fix_cases_inspected':True,
 'independent_same_line_counterexample_and_resolution_preserved':True,'nineargv_loader_and_null_request_hash_preserved':True,'full11_collection_20outcome_contract_preserved':True,'acceptance24field_contract_changes_only4generation_paths':True},
 'source_constraints':['Source/review generation isv4; actual request/attempt/root-launch generation isv5 and exclusive history/result destination isbindings-v5.',
 'Physical canonical input domain, single-link identity rules,8192/256MiB/2GiB caps, preflight, retained first pass, exact full prepare once, complete second streamed pass and final identity checks remain unchanged.',
 'Binding17/result14/request10/outcome20/fullcollection11 schemas, exact checked-buffer loader, typed stdout and complete start/poll/terminal collection requirements remain unchanged.',
 'Binding hash and4282/1432216344 census are metadata declarations checked by future runtime. Neither the selected binding nor payloads were opened by this review.',
 'The independent static check requires every one of the13 final constants uniquely present with the exact declared value. The defective whole-line builder is preserved and the UTF-8 span-based successor resolves its same-line omission.'],
 'preserved_builder_defect':{'before_source':ref(P/'builder-before.py'),'counterexample':ref(P/'builder-same-line-counterexample.json'),'resolution':ref(P/'builder-counterexample-resolution.json'),
 'scope':'A pure extracted source-rewrite function omitted EXPECTED_BYTES before any production runner was generated; corrected source and final independent check preserve both fictional constants. No actual capture failed from this source-only finding.'},
 'limitations':['Narrow source/metadata review. No selected input capture, actual full preparation, process/resource observation, compiler/proof job, gate, or Git operation occurred.',
 'The inherited fixture suite was not rerun; its exact three-declaration adaptation and recorded45 outcomes were checked. Existing runtime functions are byte/AST conserved;54 new static checks and the preserved pure builder regression provide the independent verification.',
 'The selection freeze is authenticated metadata only. Its referenced binding, census leaves, payload map and runtime history were not followed. Independent/root metadata selection review, actual capture and full terminal readback remain separate obligations.'],
 'actual_binding_or_payload_bytes_read':False,'actual_capture_or_prepare_called':False,'current_process_or_resource_observation':False,
 'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
rr=save(C/'persistent-string-promotion-boundary-preparation-independent-source-review-v4.json',report)
mr=save(P/'manifest.json',{'schema':'capture_v4_independent_source_review_manifest_v1','checked_files':{**dict(sorted(checked.items())),rr['path']:rr['sha256']},'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
fr=save(P/'freeze.json',{'schema':'capture_v4_independent_source_review_freeze_v1','review':rr,'manifest':mr,'source_review_passed':True,'blocking_findings':[],'checked_files_count':len(checked),'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'review':rr,'manifest':mr,'freeze':fr,'checked_files':len(checked),'source_review_passed':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
