from pathlib import Path
import ast,hashlib,json
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence/persistent-string-promotion-launcher-source-review-v6';sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
P=C/'persistent-string-promotion-launcher-candidate-v6.json';p=json.loads(P.read_text())
for name in ('persistent-string-promotion-launcher-independent-review-v5.json','persistent-string-promotion-launcher-root-source-review-v5.json'):p['source_pins'][str(C/name)]=sha(C/name)
P.write_text(json.dumps(p,indent=2,sort_keys=True)+'\n')
base=C/'evidence/launch-persistent-string-promotion-actual-v5.py';text=base.read_text();assert sha(base)=='6dadae1dd26d72cb6623a165022bfd82c71c32dbffecfcd60f1d5af88b5241ec'
hol=C/'evidence/launch-hol-remaining100-actual-v6.py';assert sha(hol)=='e16ad264c9e9fc517bc2f2fb0da75bec5c84b7b12e38595a08296be0cd9a39e8'
def fn(source,name):
 node=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef) and n.name==name);return ast.get_source_segment(source,node)
canonical=fn(hol.read_text(),'canonical_gate_path')
g=fn(text,'root_scheduling_gate')
g=g.replace("    require(Path(path).is_absolute() and Path(path).is_relative_to(CLOUD/'evidence'),'root gate must be explicit repository evidence')","    path=canonical_gate_path(snapshot,path)")
g=g.replace("'expected_request_sha256','destinations','baseline_audit_absence'","'expected_request_sha256','concrete_recipe','command_argv','resource_contract','destinations','baseline_preservation_absence'")
g=g.replace("persistent_string_promotion_root_one_shot_schedule_v1","persistent_string_promotion_root_one_shot_schedule_v2")
g=g.replace("    require(same_json(gate['destinations']", "    require(same_json(gate['concrete_recipe'],plan['concrete_recipe']) and same_json(gate['command_argv'],plan['command_argv']) and same_json(gate['resource_contract'],plan['resource_contract']),'root gate concrete argv/resources differ')\n    require(same_json(gate['destinations']")
g=g.replace("baseline=plan['predecessors']['audit38403'];require(same_json(gate['baseline_audit_absence']","baseline=plan['predecessors']['preservation2664'];require(same_json(gate['baseline_preservation_absence']")
g=g.replace("'launcher_pid','all_command_receipts_listed'}","'launcher_pid','all_command_receipts_listed','actual_command_count','root_precommand_diagnosis'}")
g=g.replace("        if job['receipt_refs']:\n            require", "        integer(job['actual_command_count'],'actual later command count');require(job['actual_command_count']==len(job['receipt_refs']),'later actual command/receipt count differs')\n        if job['receipt_refs']:\n            require(job['root_precommand_diagnosis']is None,'started job also claims precommand refusal')\n            require")
g=g.replace("                require(receipt['status']", "                require(receipt['runner_sha256']==RUNNER_SHA and receipt['scope']=='command execution evidence only','later receipt wrong runner scope')\n                require(receipt['status']")
g=g.replace("        else:require(job['unrecorded_child_group_identity'] is True,'missing later receipt identity must be explicit')", "        else:\n            require(job['unrecorded_child_group_identity']is True and exit_code==1,'zero-receipt boundary must be an explicit failed precommand refusal')\n            precommand_refusal(snapshot,job['root_precommand_diagnosis'],job)")
g=g.replace('persistent_string_promotion_root_one_shot_absence_v1','persistent_string_promotion_root_one_shot_absence_v2')
new=(E/'new-predicates.py').read_text().replace("recipe['outer_request_expected_file']['path']","str(ROOT/recipe['outer_request_expected_file'])");(E/'new-predicates.py').write_text(new)
text=text.replace(fn(text,'predecessors'),fn(text,'predecessors').replace('def predecessors(','def historical_predecessors(',1))
text=text.replace(fn(text,'verify_recipe'),'')
text=text.replace(fn(text,'root_scheduling_gate'),canonical+'\n\n\n'+g+'\n\n\n'+new)
text=text.replace('Separate 694 V3 outer launcher V5','Separate 694 V4 outer launcher V6').replace('import shutil\n','import shutil\nimport stat\n')
text=text.replace("PLAN = CLOUD / 'persistent-string-promotion-launcher-candidate-v5.json'","PLAN = CLOUD / 'persistent-string-promotion-launcher-candidate-v6.json'")
text=text.replace("PLAN_SHA = '81c8394e9b3b879bbad3e795ab00ac3d607d7872426212a32e27c2f024b5e673'","PLAN_SHA = '"+sha(P)+"'")
text=text.replace("OUT = CLOUD / 'evidence/persistent-string-promotion-actual-launch-v3'","OUT = CLOUD / 'evidence/persistent-string-promotion-actual-launch-v4'").replace("BUILD = Path('/workspace/.proof-native/linux-persistent-string-promotion-v3')","BUILD = Path('/workspace/.proof-native/linux-persistent-string-promotion-v4')").replace("LOG = Path('/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v3.log')","LOG = Path('/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v4.log')")
# Only the newly generated outer records advance version; historical parsers stay exact.
for name in ('preflight','main'):
 old=fn(text,name);newfn=old.replace('_preflight_v3','_preflight_v4').replace('_start_v3','_start_v4').replace('_failure_v3','_failure_v4').replace('_outcome_v3','_outcome_v4').replace("parser.add_argument('--root-scheduling-gate',type=Path,required=True)","parser.add_argument('--root-scheduling-gate',required=True)");text=text.replace(old,newfn)
ast.parse(text);target=C/'evidence/launch-persistent-string-promotion-actual-v6.py';target.write_text(text)
(E/'derived-root-gate.py').write_text(canonical+'\n\n\n'+g+'\n')
(E/'assembly.json').write_text(json.dumps({'source':sha(target),'plan':sha(P),'base':sha(base),'canonical_helper_source':sha(hol),'source_only':True,'actual_job_started':False,'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True)+'\n')
print('source',sha(target),'plan',sha(P),'lines',len(text.splitlines()))
