"""Derive inert exact V11 guard argv; does not fill or dispatch a gate."""
import copy,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v11';I=H/'integration01'
old_path=E/'persistent-string-promotion-recovery-gate-source-v10/guard-command-template.json'
old=json.loads(old_path.read_bytes());generation=json.loads((I/'source-generation.json').read_bytes())
assert old['schema']=='persistent_string_promotion_v10_guard_dispatch_template_v1'
assert len(old['argv'])==9 and old['argv'][-1]is None
assert hashlib.sha256(old['argv'][4].encode()).hexdigest()=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'
value=copy.deepcopy(old);value['schema']='persistent_string_promotion_v11_guard_dispatch_template_v1'
value['guard']=generation['guard'];value['outer']=generation['outer']
value['argv'][5]=value['guard']['path'];value['argv'][6]=value['guard']['sha256']
value['argv'][7]=str(E/'persistent-string-promotion-boundary-bindings-v6/root-one-shot-gate.json')
assert value['argv'][:5]==old['argv'][:5] and value['argv'][8]is None
assert all(value[k]is False for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))
assert value['actual_gate']is value['actual_command_request']is None
p=H/'guard-command-template.json'
with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
record={'schema':'v11_inert_guard_template_derivation_v1','old_template':{'path':str(old_path),'sha256':hashlib.sha256(old_path.read_bytes()).hexdigest()},'template':{'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()},'changed_fields':['schema','guard','outer','argv[5]','argv[6]','argv[7]'],'loader_unchanged_sha256':'3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694','actual_gate_filled':False,'actual_command_dispatched':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with (I/'guard-template-derivation.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps(record,sort_keys=True))
