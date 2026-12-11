from pathlib import Path
import hashlib,json,datetime
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
H=E/'persistent-string-promotion-v5-downstream-independent-source-v1'
checked={}
def read(p,h=None):
 p=Path(p); b=p.read_bytes(); got=hashlib.sha256(b).hexdigest()
 if h is not None: assert got==h,(str(p),got,h)
 if str(p) in checked: assert checked[str(p)]==got
 checked[str(p)]=got
 return b
def ref(p,h=None):
 read(p,h);return {'path':str(p),'sha256':checked[str(p)]}
def save(p,v):
 with Path(p).open('x') as f: f.write(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n')
packets=[('collector','persistent-string-promotion-final-absence-source-v4','collector.py','cecf77a5c19514a657fbd269d818f19d56fd7393510bebd78595c3dc68541b20','0eb819cb0015721170bf3811ae087f1df277d22b03fcd4693c32b3804dc49a34','435f355e8537a87483be9b8c737da54fec65a5575099cce89abb302a64831a41','persistent-string-promotion-final-absence-source-candidate-v4.json','985736b6f2efa785eb1f321c9fe23e366bbdd9b0f5726fcb31135056876fa756'),('writer','persistent-string-promotion-gate-materialization-source-v2','materialize.py','952e2ccb6da2e62ec218c7ede3e1a439d05260996c68d94828cc438c1e05639e','c8c9002ca5e256d20a589d620602814f8c46fb1486b8693adfd0871e90cdc1bb','8e6f2693348cd859075803e9e1f8a605849a225f610bf81ee4ee82fb521d6181','persistent-string-promotion-gate-materialization-source-candidate-v2.json','005f9a4e12fcd2b738115952479334c041eb43d52db75ba66a495ad2b8491fd0')]
metadata={}
for kind,stem,source,sh,mh,fh,cn,ch in packets:
 d=E/stem; m=json.loads(read(d/'manifest.json',mh));assert len(m['checked_files'])==m['file_count']
 for p,h in m['checked_files'].items(): read(p,h)
 f=json.loads(read(d/'freeze.json',fh));assert f['manifest']==ref(d/'manifest.json',mh)
 assert f['source']==ref(d/source,sh)
 candidate=json.loads(read(C/cn,ch));assert candidate['proof_acceptance'] is False and candidate['full_port_complete'] is False
 metadata[kind]={'source':ref(d/source,sh),'author_manifest':ref(d/'manifest.json',mh),'author_freeze':ref(d/'freeze.json',fh),'candidate':ref(C/cn,ch),'contract':ref(d/'CONTRACT.md'),'command_template':ref(d/'command-template.json'),'terminal_contract':ref(d/'terminal-collection-contract.json'),'author_files_rehashed':m['file_count']}
 for n in ('proof_acceptance','full_port_complete','execution_authorization'):assert m[n] is False and f[n] is False
oldp=E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v5.json'
newp=E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v6.json'
supp=E/'persistent-string-promotion-gate-materialization-acceptance-contract-binding-v2.json'
old=json.loads(read(oldp,'bbb4da61db607cd8ab762bf3ba01bdfdaafb7d57de108ba237a45c56507c56d6'))
new=json.loads(read(newp,'9e9adc8f9adab415c1af9b815cd65954ed4ba7e34f3335fe6baa01c1eed7967f'))
assert set(old)==set(new) and [k for k in old if old[k]!=new[k]]==['tool_terminal_collection_path']
assert new['tool_terminal_collection_path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v6/tool-terminal-collection.json')
s=json.loads(read(supp,'e7058af2298c23bd155c51b48fef6bf7fab27951725acffe9e67890b9736f5da'))
assert s['previous_contract']==ref(oldp) and s['selected_contract']==ref(newp)
assert s['source']==metadata['writer']['source'] and s['only_changed_field']=='tool_terminal_collection_path'
assert s['previous_collection_path']==old['tool_terminal_collection_path'] and s['selected_collection_path']==new['tool_terminal_collection_path']
assert s['actual_acceptance_record_issued'] is False
ref(E/'persistent-string-promotion-v5-downstream-source-freeze-collection.json')
results=json.loads(read(H/'read-only-results.json'));assert results['passed']==71 and len(results['checks'])==71
for p,h in results['checked_files'].items():read(p,h)
collection=json.loads(read(H/'read-only-tool-collection.json'));assert collection['result']['chunk_id']=='4d1774' and collection['result']['exit_code']==0
assert json.loads(collection['result']['output'])==results
assert results['filesystem_writes_performed'] is False and results['actual_main_scan_writer_prepare_or_gate_called'] is False and results['actual_runtime_or_payload_read'] is False
for p in sorted(H.iterdir()):
 assert p.is_file(); read(p)
base={'reviewer':'hol_outer_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False,'execution_authorization':False,'compiler_launch_authorized':False,'actual_payload_or_runtime_metadata_read':False,'actual_prepare_scan_materialize_or_gate_called':False,'checked_files':dict(sorted(checked.items())),'shared_independent_checks':71,'independent_tool_return':{'chunk_id':'4d1774','exit_code':0},'limitations':['Source-only narrow successor review with selected pure fictional predicates; no real scan, preparation, capture, issuance, gate, job or compiler operation.','All existing source/actual evidence remains immutable. Frozen historical acceptance contract V5 is retained as predecessor only; selected V6 contract changes the future successful capture collection path and issues no actual acceptance.','Root reported actual capture43674 failed an ancestor identity check. This review did not read or accept its runtime outputs. Fresh successful capture, root acceptance, fresh complete absence, independent actual boundary review and root issuance remain required.','The initial path-probe failure is preserved honestly with unavailable inner tool metadata declared; no synthetic tool receipt or ordinary job is invented.','No larger unchanged fixture suite was rerun. Author45 inherited cases and12 routing cases are authenticated source-test evidence; independent71 checks cover conservation, exact loader/main handoff and selected typed prepared/history predicates.']}
reports=[]
for kind in ('collector','writer'):
 d=dict(base);d.update(metadata[kind])
 if kind=='collector':
  d.update(schema='persistent_string_promotion_final_absence_independent_source_review_v4',scope='Eight generation/helper assignments and exactly three validate_prepared literals; nine other functions and remaining module AST conserved.',verification={'unchanged_definitions':9,'changed_assignments':8,'changed_functions':['validate_prepared'],'exact_sorted_positive_sessions':[35992,46479,72360,87689],'required_leader_count':351,'required_control_count':33,'complete_supplied_leader_vector_preserved_without_sorting':True,'fictional_count_checks_do_not_claim_full_preparation':True,'exact_loader_to_main_source_and_activation_digest_flow_verified':True,'full11_terminal_contract_unchanged':True})
  p=C/'persistent-string-promotion-final-absence-independent-source-review-v4.json'
 else:
  d.update(schema='persistent_string_promotion_gate_materialization_independent_source_review_v2',scope='Fourteen fixed assignments only; all32 functions/classes and remaining module AST conserved. The external V6 acceptance-contract binding preserves the frozen writer source and changes only the successful capture collection path.',verification={'unchanged_definitions':32,'changed_assignments':14,'changed_functions':[],'both_complete_physical_passes_and_final_identity_checks_conserved':True,'full_prepare_and_materialize_calls_conserved':True,'complete_closed_map_history_and_late_issuance_predicates_conserved':True,'exact_loader_to_main_source_and_request_digest_flow_verified':True,'full11_terminal_contract_unchanged':True,'guard_template_byte_identical_to_reviewed_V10':True,'selected_acceptance_contract_only_collection_path_changed':True},selected_acceptance_contract=ref(newp),acceptance_contract_binding=ref(supp),historical_acceptance_contract=ref(oldp))
  p=C/'persistent-string-promotion-gate-materialization-independent-source-review-v2.json'
 save(p,d);reports.append(ref(p))
manifest={'schema':'persistent_string_promotion_v5_downstream_independent_source_manifest_v1','checked_files':dict(sorted(checked.items())),'file_count':len(checked),'reports':reports,'proof_acceptance':False,'full_port_complete':False,'execution_authorization':False}
save(H/'manifest.json',manifest)
freeze={'schema':'persistent_string_promotion_v5_downstream_independent_source_freeze_v1','manifest':ref(H/'manifest.json'),'reports':reports,'independent_checks':71,'proof_acceptance':False,'full_port_complete':False,'execution_authorization':False}
save(H/'freeze.json',freeze)
print(json.dumps({'reports':reports,'manifest':ref(H/'manifest.json'),'freeze':ref(H/'freeze.json'),'checked_files':manifest['file_count'],'independent_checks':71,'actual_operations':False,'full_port_complete':False},sort_keys=True))
