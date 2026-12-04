#!/usr/bin/env python3
"""Independent repository-only source and fictional-predicate review."""
import ast
import copy
import hashlib
import json
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
E=C/'evidence/persistent-string-promotion-launcher-source-review-v6'
O=C/'evidence/persistent-string-promotion-launcher-independent-v6'
O.mkdir(exist_ok=True)
checks={}
def bind(p,digest=None):
    p=Path(p);assert p.is_relative_to(R) and p.suffix!='.gz';b=p.read_bytes();h=hashlib.sha256(b).hexdigest()
    if digest is not None:assert h==digest,(str(p),h,digest)
    checks[str(p)]=h;return b
def ref(p):return {'path':str(p),'sha256':hashlib.sha256(Path(p).read_bytes()).hexdigest()}
def save(p,v):
    with p.open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
manifest=json.loads(bind(E/'manifest.json','f94775462f4d985c0af9202db8ae2e6a0d0d2a73da478334029146276a657664'))
for path,row in manifest['files'].items():assert len(bind(path,row['sha256']))==row['bytes']
freeze=json.loads(bind(E/'source-freeze.json','51917d7735bf7cf9f57b030a66943ea14c58efdb40bfe4be884af864f844d995'))
for path,digest in freeze['repository_input_sha256'].items():bind(path,digest)
known=C/'evidence/hol-remaining100-actual-launch-v6/root-known-command-lower-bound-v1.json'
lower=json.loads(bind(known,'24e7d85d0f4759ea1f70133e1431f6a523d46f34a259e093f30456fe62c97cc6'))
assert lower['session_id']==42729 and lower['actual_recorded_commands_at_least']==8 and len(lower['command_receipts'])==8
assert lower['partial_observation_not_terminal_collection_or_complete_receipt_list']is True
assert lower['precommand_zero_receipt_description_incompatible_with_observed_history']is True
source=C/'evidence/launch-persistent-string-promotion-actual-v6.py';planpath=C/'persistent-string-promotion-launcher-candidate-v6.json'
bind(source,'15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42')
plan=json.loads(bind(planpath,'05d2c445927b22f3e89b2cdd2d86f2598ca6d637ca2483edd8dad52c199ad9be'))
def defs(path):return {n.name:n for n in ast.parse(bind(path)).body if isinstance(n,ast.FunctionDef)}
f5=defs(C/'evidence/launch-persistent-string-promotion-actual-v5.py');f6=defs(source)
normal=[]
for name in f5:
    if name in ('predecessors','verify_recipe','root_scheduling_gate','preflight','main'):continue
    assert ast.dump(f5[name],include_attributes=False)==ast.dump(f6[name],include_attributes=False);normal.append(name)
n=copy.deepcopy(f6['historical_predecessors']);n.name='predecessors';assert ast.dump(n,include_attributes=False)==ast.dump(f5['predecessors'],include_attributes=False)
class Normalize(ast.NodeTransformer):
    def visit_Constant(self,node):
        if isinstance(node.value,str):
            node.value=node.value.replace('persistent_string_promotion_actual_launch_preflight_v4','persistent_string_promotion_actual_launch_preflight_v3').replace('persistent_string_promotion_outer_start_v4','persistent_string_promotion_outer_start_v3').replace('persistent_string_promotion_outer_failure_v4','persistent_string_promotion_outer_failure_v3').replace('persistent_string_promotion_actual_outer_outcome_v4','persistent_string_promotion_actual_outer_outcome_v3')
        return node
    def visit_Call(self,node):
        self.generic_visit(node)
        if isinstance(node.func,ast.Attribute)and node.func.attr=='add_argument'and node.args and isinstance(node.args[0],ast.Constant)and node.args[0].value=='--root-scheduling-gate':
            node.keywords.insert(0,ast.keyword(arg='type',value=ast.Name(id='Path',ctx=ast.Load())))
        return node
for name in ['preflight','main']:
    assert ast.dump(Normalize().visit(copy.deepcopy(f6[name])),include_attributes=False)==ast.dump(f5[name],include_attributes=False),name
canonical=defs(C/'evidence/launch-hol-remaining100-actual-v6.py')['canonical_gate_path']
assert ast.dump(canonical,include_attributes=False)==ast.dump(f6['canonical_gate_path'],include_attributes=False)
save(O/'static-checks.json',{'checked_files':checks,'normal_inherited_functions':normal,'historical_predecessors_only_renamed':True,
    'preflight_and_main_exact_except_record_versions_and_raw_gate_string':True,'canonical_helper_exact_HOL_V6':True,
    'known_eight_lower_bound':ref(known),'actual_reads_or_execution':False,'proof_acceptance':False,'full_port_complete':False})
harness=bind(E/'test-gates-v3.py').decode()
old="with (E/'pure-tests-v3.json').open('x')as out:"
assert harness.count(old)==1
harness=harness.replace(old,"with Path("+repr(str(O/'author-suite-rerun.json'))+").open('x')as out:")
extra='''
# Independent extra probes; all objects below remain fictional.
extra_cases=[]
def peer_reject(label,data):
    before=len(cases);bad(label,lambda:gatecall(data));extra_cases.append(cases[-1]);assert len(cases)==before+1
data=copy.deepcopy(records);data[gatepath]['intervening_jobs'][0]['receipt_refs']=[desc(rpath1),desc(rpath1)]
peer_reject('peer-duplicate-receipt-identity',data)
data=copy.deepcopy(records);data[rpath2]['leader']=copy.deepcopy(data[rpath1]['leader'])
peer_reject('peer-aliased-receipt-leader',data)
data=copy.deepcopy(records);data[absencepath]['observations']*=2
peer_reject('peer-duplicate-raw-observation',data)
data=copy.deepcopy(records);data[collectionpath]['tool_result']['wall_time_seconds']=float('nan')
peer_reject('peer-nonfinite-duration',data)
data=copy.deepcopy(records);data[collectionpath]['tool_result']['output']='{"outer_exit_code":0,"outer_exit_code":0}'
peer_reject('peer-duplicate-terminal-JSON-key',data)
data=copy.deepcopy(records);data[rpath1]['exit_code']=-9;data[rpath1]['status']='resource_stopped'
peer_reject('peer-negative-signal-receipt-fails-closed',data)
data=copy.deepcopy(second);data[gatepath]['intervening_jobs'].reverse()
peer_reject('peer-reversed-serial-jobs',data)
data=copy.deepcopy(second);data[c2]['recorded_utc']='2026-12-04T13:01:25Z'
peer_reject('peer-final-absence-before-latest-collection',data)
data=copy.deepcopy(second);data[gatepath]['intervening_jobs'][1]['receipt_refs']=[desc(rpath1)]
peer_reject('peer-receipt-reused-across-jobs',data)
assert gatecall(refusal)['intervening_sessions']==[42729]
# This generic fictional branch was valid when outcome was unknown. It is
# explicitly inapplicable to actual42729 after root observed its first8 commands.
activation={'schema':'persistent_string_promotion_outer_v6_peer_activation_conditions_v1',
    'known_eight_lower_bound':{'path':str(C/'evidence/hol-remaining100-actual-launch-v6/root-known-command-lower-bound-v1.json'),'sha256':'24e7d85d0f4759ea1f70133e1431f6a523d46f34a259e093f30456fe62c97cc6'},
    'actual42729_zero_command_branch_forbidden':True,'all_eight_exact_receipts_and_every_later_receipt_required':True,
    'exact_collected_terminal_and_all_later_jobs_required':True,'external_guard_source_review_and_exact_buffer_execution_required':True,
    'canonical_fresh_destinations_and_actual_runtime_revalidation_required':True,
    'source_review_does_not_authorize_activation':True,'proof_acceptance':False,'full_port_complete':False}
with Path(PEER_OUT+'/activation-conditions.json').open('x')as f:json.dump(activation,f,indent=2,sort_keys=True);f.write('\\n')
with Path(PEER_OUT+'/independent-extra-cases.json').open('x')as f:json.dump({'cases':extra_cases,'negative_count':len(extra_cases),'generic_zero_branch_characterized_not_actual_authorized':True,'actual_reads_or_execution':False,'proof_acceptance':False,'full_port_complete':False},f,indent=2,sort_keys=True);f.write('\\n')
print(json.dumps({'independent_negative_cases':len(extra_cases),'activation_conditions_required':True}))
'''
new=O/'author-rerun-plus-independent-cases.py'
with new.open('x')as f:f.write(harness+'\nPEER_OUT='+repr(str(O))+'\n'+extra)
print(json.dumps({'static_checks':ref(O/'static-checks.json'),'pure_harness':ref(new),'checked_sources':len(checks)}))
