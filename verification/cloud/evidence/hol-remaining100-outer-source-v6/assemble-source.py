"""Source-only exact fragment assembly. Reads repository metadata, never native data."""
import ast, copy, hashlib, json
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud'); E=C/'evidence/hol-remaining100-outer-source-v6'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
def dump(p,x):
 with p.open('x')as f:json.dump(x,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
old=C/'evidence/launch-hol-remaining100-actual-v5.py'; promo=C/'evidence/launch-persistent-string-promotion-actual-v5.py'
assert sha(old)=='0a4aa21c75c20a38c235bb9a3f2c2a5040aa862b3bc5899db0352e049a8eaef7'
assert sha(promo)=='6dadae1dd26d72cb6623a165022bfd82c71c32dbffecfcd60f1d5af88b5241ec'
oldtext=old.read_text(); pt=promo.read_text()
segments=lambda t:{n.name:ast.get_source_segment(t,n)for n in ast.parse(t).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
h=segments(oldtext);p=segments(pt)
plan=copy.deepcopy(read(C/'remaining100-outer-launch-candidate-v5.json'))
producer=read(C/'remaining100-linux-plan-v3.json'); promotion=read(C/'persistent-string-promotion-launcher-candidate-v5.json')
plan.update(schema='hol_remaining100_outer_launch_candidate_v6',status='source_only_pending_independent_review_and_current_root_gate',scope='Scheduling only. Same accepted HOL242 origin,100 sources,516 exports,106 commands; failed native and Rocq predecessors do not imply acceptance.',correction_scope='Select separately reviewed complete-toolchain V3 producer and fresh paths; preserve exact historical terminal chain through failed53314, require root collected12663 and27377 plus every later job, exact canonical gate, strict final group scan.',producer_plan_sha256=sha(C/'remaining100-linux-plan-v3.json'),argv=producer['launch_argv'],build_dir=producer['build_dir'],evidence_dir=producer['evidence_dir'],outer_log=producer['outer_log'],outer_evidence_dir=str(C/'evidence/hol-remaining100-actual-launch-v6'),launcher=str(C/'evidence/launch-hol-remaining100-actual-v6.py'),launcher_argv=['python3','-B','verification/cloud/evidence/launch-hol-remaining100-actual-v6.py','--root-scheduling-gate','<ROOT_CANONICAL_EVIDENCE_GATE>','--root-scheduling-gate-sha256','<ROOT_GATE_SHA256>'])
plan['resource_basis_root_review']=plan['root_review']; rr=C/'hol-remaining100-root-source-review-v3.json';plan['root_review']={'path':str(rr),'sha256':sha(rr)}
plan['predecessors']=copy.deepcopy(promotion['predecessors'])
d=C/'evidence/failed-main-prefix1713-execution-order-diagnosis-v2'; a=C/'evidence/failed-main-prefix1713-execute-actual-v2'
paths={'collection':a/'tool-terminal-collection.json','outcome':a/'outer-outcome.json','diagnosis':a/'root-failure-observation.json','absence':a/'post-terminal-group-absence.json','result':d/'04-failed-main-prefix-result.json','receipt':d/'07-receipt.json','log':a/'failed-outer.log'}
result=read(paths['result']); receipt=read(paths['receipt']);outcome=read(paths['outcome']);absence=read(paths['absence']);diag=read(paths['diagnosis'])
assert result['schema']=='rocq_failed_main_prefix_kernel_result_v3'
g={k:str(v)for k,v in paths.items()};g.update(pins={str(v):sha(v)for v in paths.values()},expected_argv=outcome['command_argv'],original_outer_log=outcome['outer_log'],expected_commands=result['commands'],original_receipt=result['commands'][0]['receipt'],result_bindings={k:result[k]for k in ('producer_sha256','common_sha256','request_sha256','preflight_sha256')},expected_child_argv=receipt['command'],expected_child_policy=receipt['policy'],expected_cwd=receipt['cwd'],launcher_pid=absence['launcher_pid'],observation_count=len(absence['observations']))
assert diag['checked_files'][outcome['outer_log']]==g['pins'][g['log']]
plan['predecessors']['execute53314']=g
plan['root_gate_contract']={'schema':'hol_remaining100_root_one_shot_schedule_v1','required_intervening_sessions':[12663,27377],'required_recorded_receipt_sessions':[12663],'root_gate_path':None,'root_gate_sha256':None,'root_authorization_observed':False,'required_actual_latest_complete_enumeration':True,'canonical_no_alias_exclusive_regular_gate':True,'latest_scheduling_gate_is_not_mathematical_acceptance':True}
for f in [old,promo,C/'remaining100-outer-launch-candidate-v5.json',C/'persistent-string-promotion-launcher-candidate-v5.json',rr,C/'hol-remaining100-independent-source-review-v3.json',C/'remaining100-linux-plan-v3.json']:
 plan['source_pins'][str(f)]=sha(f)
plan['source_pins'].update(producer['source_and_helper_pins'])
for k in ('ready','authorized','actual_job_started','actual_preflight_observed','proof_acceptance','full_port_complete'):plan[k]=False
planpath=C/'remaining100-outer-launch-candidate-v6.json';dump(planpath,plan)
pre=oldtext[:oldtext.index('\ndef require(')]
pre=pre.replace('launcher V5','launcher V6').replace('import datetime\n','import argparse\nimport stat\nimport datetime\n')
pre=pre.replace("remaining100-outer-launch-candidate-v5.json","remaining100-outer-launch-candidate-v6.json").replace('f681b6e15732ba249db20151737933b61c48c250add38f7b9c48155d04968d1e',sha(planpath)).replace('hol-remaining100-actual-launch-v5','hol-remaining100-actual-launch-v6').replace('hol-linux-remaining100-v2','hol-linux-remaining100-v3').replace('hol-linux-remaining100-evidence-v2','hol-linux-remaining100-evidence-v3').replace('hol-remaining100-v2.log','hol-remaining100-v3.log')
pre+="RUNNER_SHA = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'\n"
hnames=['require','integer','utc','timestamp','fresh','save','GroupScanRefusal'];pnames=['parse_proc_stat','validate_leader','validate_absence','prefix_timestamp','failed_prefix','failed_native','failed_promotion','legacy_predecessors','failed_promotion_v2','false_flags','leader_union','exact_leaders','collected_pair','preserved_v2','hol_precommand','completed_prefix_metadata','descriptor']
parts=[pre]+[h[n]for n in hnames]+[h['parse_proc_stat'].replace('def parse_proc_stat(','def parse_fresh_proc_stat('),h['scan_groups'].replace('row = parse_proc_stat(','row = parse_fresh_proc_stat(')]+[p[n]for n in pnames]+[p['predecessors'].replace('def predecessors(','def predecessors_before_execute('),(E/'new-predicates.py').read_text(),"if __name__ == '__main__':\n    main()"]
source='\n\n\n'.join(parts)+'\n';ast.parse(source)
launcher=C/'evidence/launch-hol-remaining100-actual-v6.py';launcher.write_text(source)
dump(E/'assembly.json',{'schema':'hol_outer_v6_source_assembly_v1','old_hol':{'path':str(old),'sha256':sha(old)},'promotion':{'path':str(promo),'sha256':sha(promo)},'hol_functions_identical':hnames,'promotion_functions_identical':pnames,'renamed_functions':{'HOLparse_proc_stat':'parse_fresh_proc_stat','promotion_predecessors':'predecessors_before_execute'},'fresh_scan_delta':'callee rename only','source_sha256':sha(launcher),'plan_sha256':sha(planpath),'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'launcher_sha256':sha(launcher),'plan_sha256':sha(planpath),'lines':len(source.splitlines()),'source_pins':len(plan['source_pins']),'baseline_groups':82,'required_later_sessions':[12663,27377]}))
