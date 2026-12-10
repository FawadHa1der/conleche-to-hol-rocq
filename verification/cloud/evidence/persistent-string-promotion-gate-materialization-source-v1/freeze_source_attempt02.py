"""Seal this finite source/test packet without following actual descriptors."""
import ast,hashlib,json
from pathlib import Path
H=Path(__file__).resolve().parent;C=H.parents[1];R=C.parent.parent;E=C/'evidence'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def desc(p):
 raw=p.read_bytes();return {'path':str(p.relative_to(R)),'sha256':sha(raw),'bytes':len(raw)}
def write(p,value):
 with p.open('xb')as f:f.write((json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode())
 return desc(p)
assert not (H/'manifest.json').exists()
source=H/'materialize.py';assert desc(source)['sha256']=='8bc23aad9e98ace228a766693bf2c76033358b9d951a83db7becfc019e02ceb4'
checks=[]
for name,count in [('protocol',50),('attestations',37),('source-templates',54)]:
 p=H/'attempt02'/f'{name}.stdout';value=json.loads(p.read_bytes());assert value['all_passed']is True and value['check_count']==count and not(H/'attempt02'/f'{name}.stderr').read_bytes()
 assert value['actual_capture_scan_or_gate_invoked']is False and value['proof_acceptance']is False and value['full_port_complete']is False
 checks.append(desc(p))
collection=json.loads((H/'attempt02/tool-collection.json').read_bytes());assert collection['build']['tool_result']['exit_code']==collection['templates']['tool_result']['exit_code']==0
assert all(v['status']=='fulfilled'and v['value']['tool_result']['exit_code']==0 for v in collection['tests'])
assert json.loads((H/'attempt02/source-templates-tool-collection.json').read_bytes())['tool_result']['exit_code']==0
v4=E/'persistent-string-promotion-boundary-builder-source-v4';capture=E/'persistent-string-promotion-boundary-preparation-source-v2'
controls=[capture/'prepare.py',capture/'CONTRACT.md',capture/'command-template.json',capture/'terminal-collection-contract.json',capture/'manifest.json',capture/'freeze.json',C/'persistent-string-promotion-boundary-preparation-source-candidate-v2.json',C/'persistent-string-promotion-boundary-preparation-root-source-review-v2.json',C/'persistent-string-promotion-boundary-preparation-independent-source-review-v2.json',E/'persistent-string-promotion-boundary-preparation-source-clarification-v1.json',C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v1.json',v4/'materialize_boundary.py',v4/'ADAPTER_PLAN.md',v4/'BOUNDARY_DESIGN.md',v4/'manifest.json',v4/'freeze.json',C/'persistent-string-promotion-boundary-builder-source-candidate-v4.json',C/'persistent-string-promotion-boundary-builder-root-source-review-v4.json',C/'persistent-string-promotion-boundary-builder-independent-source-review-v4.json',E/'run-persistent-string-promotion-guard-v9.py',E/'launch-persistent-string-promotion-actual-v9.py',C/'persistent-string-promotion-launcher-candidate-v9.json',C/'persistent-string-promotion-recovery-root-source-review-v9.json',C/'persistent-string-promotion-recovery-independent-source-review-v9.json',E/'persistent-string-promotion-recovery-gate-source-v9/observed_input_closure.py',E/'persistent-string-promotion-recovery-gate-source-v9/recovery_operational_v9.py',E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py']
pins=json.loads((H/'v4-source-pins.json').read_bytes())
for value in pins.values():assert sha(Path(value['path']).read_bytes())==value['sha256']
source_scope={'__name__':'_source_fields_only'};exec(compile(source.read_bytes(),str(source),'exec'),source_scope)
fields={k:source_scope[k].split()for k in ('REQUEST_FIELDS','CAPSULE_FIELDS','BOUNDARY_ACCEPTANCE_FIELDS','PREPARATION_ACCEPTANCE_FIELDS','PREPARATION_FIELDS','BOUNDARY_FIELDS')}
assert [len(v)for v in fields.values()]==[15,20,10,24,14,19]
schemas={'schema':'persistent_string_promotion_gate_materialization_exact_schemas_v1','fields':fields,'gate_field_count':26,'issuance_field_count':9,'successful_outcome_field_count':25,'full_tool_collection_field_count':11,'proof_acceptance':False,'full_port_complete':False}
assert (H/'schemas.json').read_bytes()==(json.dumps(schemas,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()  # Preserve exact output from metadata-only failed seal.
candidate_path=C/'persistent-string-promotion-gate-materialization-source-candidate-v1.json'
candidate={'schema':'persistent_string_promotion_gate_materialization_source_candidate_v1','scope':'source only; root actual input capture/materialization and complete tool acceptance remain separate',
 'source':desc(source),'contract':desc(H/'CONTRACT.md'),'reader_conservation':desc(H/'reader-conservation.json'),'schemas':desc(H/'schemas.json'),
 'writer_command_template':desc(H/'command-template.json'),'guard_command_template':desc(H/'guard-command-template.json'),'root_request_template':desc(H/'root-request-template.json'),'terminal_collection_contract':desc(H/'terminal-collection-contract.json'),
 'final_checks':checks,'final_check_count':141,'earlier82_checks_and_superseded_drafts_preserved':True,'source_findings_corrected':['synchronous null preparation session','canonical JSON type-exact preparation comparison'],
 'source_tool_collection':desc(H/'attempt02/tool-collection.json'),'source_template_tool_collection':desc(H/'attempt02/source-templates-tool-collection.json'),
 'retained_source_and_metadata_controls':[desc(p)for p in controls],'materializer_pins':pins,'independent_source_review':None,'root_source_review':None,'source_review_pending':True,
 'actual_capture_scan_or_gate_invoked':False,'actual_boundary_tool_terminal_independently_verified_by_writer':False,'actual_guard_invoked':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
write(candidate_path,candidate)
members={p for p in H.rglob('*')if p.is_file()and '__pycache__'not in p.parts};members.update(controls);members.add(candidate_path)
rows=[desc(p)for p in sorted(members)]
manifest=write(H/'manifest.json',{'schema':'persistent_string_promotion_gate_materialization_source_manifest_v1','files':rows,'file_count':len(rows),'total_bytes':sum(v['bytes']for v in rows),'scope':'finite source/test/direct metadata whitelist only; no recursive actual descriptor traversal','actual_execution_authorized':False,'proof_acceptance':False,'full_port_complete':False})
freeze=write(H/'freeze.json',{'schema':'persistent_string_promotion_gate_materialization_source_freeze_v1','manifest':manifest,'candidate':desc(candidate_path),'file_count':len(rows),'total_bytes':sum(v['bytes']for v in rows),'final_checks':141,'independent_source_review_pending':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
for row in rows:assert desc(R/row['path'])==row
print(json.dumps({'candidate':desc(candidate_path),'manifest':manifest,'freeze':freeze,'source':desc(source),'file_count':len(rows),'total_bytes':sum(v['bytes']for v in rows),'checks':141,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
