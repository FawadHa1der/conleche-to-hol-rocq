"""Create inert exact-argv and terminal contracts after writer source assembly."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-gate-materialization-source-v1'
def digest(raw):return hashlib.sha256(raw).hexdigest()
def ref(p):return {'path':str(p),'sha256':digest(p.read_bytes())}
def write(p,value):
 with p.open('xb')as f:f.write((json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode())
 return ref(p)
source=H/'materialize.py';raw=source.read_bytes();source_ref=ref(source);tree=ast.parse(raw)
request_fields=ast.literal_eval(next(n.value for n in tree.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='REQUEST_FIELDS'for t in n.targets))).split();assert len(request_fields)==15
request={k:None for k in request_fields};request.update(schema='persistent_string_promotion_gate_materialization_root_request_v1',issuer='root',source=source_ref,one_shot=False,serial_slot_assigned=False,no_intervening_command_jobs=False,late_gate_utc_after_capture_authorized=False,proof_acceptance=False,full_port_complete=False)
write(H/'root-request-template.json',request)
old=json.loads((E/'persistent-string-promotion-boundary-preparation-source-v2/command-template.json').read_bytes());loader=old['argv'][4]
assert digest(loader.encode())=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'
with(H/'exact-source-dispatch-guard.py.txt').open('xb')as f:f.write(loader.encode())
command={**old,'schema':'persistent_string_promotion_gate_materialization_command_template_v1','argv':old['argv'][:5]+[str(source),source_ref['sha256'],source_ref['sha256'],None],'root_request_path':str(C/'persistent-string-promotion-gate-materialization-root-request-v1.json'),'only_null_argument':'exact root gate materialization request SHA256 after issuance'}
write(H/'command-template.json',command)
guard=E/'run-persistent-string-promotion-guard-v9.py';guard_ref=ref(guard);assert guard_ref['sha256']=='bd1b969ba85194df0a5438fa0d7ac7d62ada4ec83686f38e2dbb946b3b13823e'
gate=E/'persistent-string-promotion-boundary-bindings-v9/root-one-shot-gate.json'
write(H/'guard-command-template.json',{'schema':'persistent_string_promotion_v9_guard_dispatch_template_v1','argv':old['argv'][:5]+[str(guard),guard_ref['sha256'],str(gate),None],'cwd':str(R),'only_null_argument':'exact successfully materialized gate SHA256 after root actual writer review','guard':guard_ref,'outer':ref(E/'launch-persistent-string-promotion-actual-v9.py'),'outer_route':'only unchanged guard checked-frame handoff; no direct outer command','actual_gate':None,'actual_command_request':None,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
main=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='main');outcome=next(n.value for n in main.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='outcome'for t in n.targets));outcome_fields=[ast.literal_eval(k)for k in outcome.keys]
terminal=json.loads((E/'persistent-string-promotion-boundary-preparation-source-v2/terminal-collection-contract.json').read_bytes());terminal.pop('actual_full_preparation_accepted')
terminal.update(schema='persistent_string_promotion_gate_materialization_terminal_contract_v1',collection_path=str(E/'persistent-string-promotion-gate-materialization-root-launch-v1/tool-terminal-collection.json'),collection_schema='persistent_string_promotion_gate_materialization_actual_tool_terminal_collection_v1',outcome_path=str(E/'persistent-string-promotion-gate-materialization-v1/outcome.json'),outcome_schema='persistent_string_promotion_gate_materialization_outcome_v1',successful_outcome_fields=outcome_fields,successful_file_keys=['source_arguments','inventory','declared_input_refs','first-pass.jsonl','second-pass.jsonl','issuance','materialization_result','gate','metadata_capture','checked_input_refs'],actual_gate_materialization_accepted=False,root_actual_review_required_before_guard_dispatch=True,history_rewrite_permitted=False)
write(H/'terminal-collection-contract.json',terminal)
print(json.dumps({'source':source_ref,'request_fields':len(request_fields),'outcome_fields':len(outcome_fields),'writer_argv':9,'guard_argv':9,'all_actual_templates_inert':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
