from pathlib import Path
c=Path('/workspace/conleche-to-hol-rocq/verification/cloud');e=c/'evidence/persistent-string-promotion-launcher-source-review-v5';h=e/'test-gates-v1.py';s=h.read_text();s=s[:s.index("print(json.dumps({'baseline_cases'")]
old=(c/'evidence/persistent-string-promotion-launcher-source-review-v4/test-gates-v1.py').read_text()
s+=old[old.index('def reject('):old.index('# Evaluate the actual preflight')]
s+='\nleaders=previous["leaders"]\n'
s+=old[old.index('class FakeEntry:'):old.index('# Additional independent-style')]
x=old[old.index('# Additional independent-style'):old.index('# Latest predecessor must be included')];x=x.replace("['checked_input_count']","['checked_inputs']");s+=x
x=old[old.index("cp, op = promotion['collection_path']"):old.index('# Native failure alone')];x=x.replace('promotion','v2').replace('failed_v2','failed_promotion_v2').replace("'694-","'694v2-");s+=x
s+='''
def bad(label, fn):
    try:fn()
    except (ValueError,KeyError,TypeError):cases.append({'case':label,'rejected':True});return
    raise RuntimeError('counterexample accepted: '+label)
def changed(path,keys,value):
    data=copy.deepcopy(records);target=data[path]
    for key in keys[:-1]:target=target[key]
    target[keys[-1]]=value;return data
def chain_bad(label,path,keys,value):
    data=changed(path,keys,value);bad(label,lambda:ns['predecessors'](FakeSnapshot(data),plan))
# All newly retained boundaries are tested as part of the full collected chain.
for label,path,keys,value in [
 ('v2-missing-preservation',v2['preservation_collection']['path'],['terminal','tool_result','exit_code'],1),
 ('v2-preservation-wrong-session',v2['preservation_collection']['path'],['terminal','arguments','session_id'],63653),
 ('v2-preservation-not-collected',v2['preservation_collection']['path'],['terminal','tool'],'exec_command'),
 ('v2-preservation-invented-output',v2['preservation_collection']['path'],['terminal','tool_result','output'],'{}'),
 ('v2-preservation-proof-claim',v2['preservation_collection']['path'],['proof_acceptance'],True),
 ('v2-preserved-fresh37',v2['failure_diagnosis_path'],['fresh_compiles'],34),
 ('v2-preserved-marker614',v2['failure_diagnosis_path'],['successful_markers'],611),
 ('v2-preserved-source-old',v2['failure_diagnosis_path'],['source_before_sha256'],'0'*64),
]:chain_bad(label,path,keys,value)
hol=plan['predecessors']['hol18897']
for label,field,keys,value in [
 ('HOL-wrong-session','collection',['session_id'],18898),('HOL-collected-pending','collection',['tool_result','exit_code'],None),
 ('HOL-commands-started','diagnosis',['actual_recipe_commands_started'],1),('HOL-receipt-invented','diagnosis',['proof_receipt_created'],True),
 ('HOL-wrong-phase','diagnosis',['failure_phase'],'other'),('HOL-log-pin','diagnosis',['checked_files',records[hol['outcome']]['outer_log']],'0'*64),
 ('HOL-child-invented','absence',['hol_child_group_identity'],{}),('HOL-child-unrecorded-claim','absence',['hol_child_group_identity_not_recorded'],False),
 ('HOL-launcher-not-absent','absence',['launcher_pid_absent'],False),('HOL-drop-group','absence',['leaders'],records[hol['absence']]['leaders'][:-1]),
 ('HOL-drop-row','absence',['observations'],records[hol['absence']]['observations'][:-1]),('HOL-live-member','absence',['members'],[{}]),
 ('HOL-bad-raw','absence',['observations',0,'raw_stat'],'malformed'),('HOL-acceptance','diagnosis',['proof_acceptance'],True),
]:chain_bad(label,hol[field],keys,value)
for name in ('prefix28530','audit38403'):
    g=plan['predecessors'][name]
    for label,field,keys,value in [
      ('wrong-session','collection',['session_id'],g['session_id']+1),('pending','collection',['tool_result','exit_code'],None),
      ('receipt-nonzero','receipt',['exit_code'],1),('receipt-bool','receipt',['schema'],True),('receipt-policy','receipt',['policy','rss_cap_bytes'],4*1024**3),
      ('receipt-command','receipt',['command'],['changed']),('receipt-inputs','receipt',['inputs'],{}),('receipt-outputs','receipt',['outputs'],{}),
      ('raw-log-pin','receipt',['evidence_files','command.log'],'0'*64),('receipt-acceptance','receipt',['proof_acceptance'],True),
      ('terminal-usable','terminal',['usable_as_origin'],True),('terminal-other-receipt','terminal',['receipt','sha256'],'0'*64),
      ('absence-wrong-leader','absence',['leader','start_ticks'],1),('absence-drop-group','absence',['leaders'],records[g['absence']]['leaders'][:-1]),
      ('absence-drop-row','absence',['observations'],records[g['absence']]['observations'][:-1]),('absence-disappearance','absence',['disappeared'],[123]),
      ('absence-raw-mismatch','absence',['observations',0,'start_ticks'],999999),('absence-old','absence',['started_utc'],'2026-12-04T01:00:00Z'),
    ]:chain_bad(name+'-'+label,g[field],keys,value)
chain_bad('preparation-claims-kernel',plan['predecessors']['prefix28530']['terminal'],['actual_kernel_execution'],True)
chain_bad('audit-claims-kernel',plan['predecessors']['audit38403']['terminal'],['actual_dependency_compiler_or_kernel_commands'],1)

# Entirely fictional FUTURE root-gate fixtures; they are never scheduling evidence.
fakebase=str(E/'FICTIONAL-ONLY')
gatepath=fakebase+'/root-gate.json';absencepath=fakebase+'/root-absence.json';collectionpath=fakebase+'/collection53314.json';outcomepath=fakebase+'/outcome53314.json';receiptpath=fakebase+'/receipt53314.json'
desc=lambda path:{'path':path,'sha256':'a'*64}
fakereceipt=copy.deepcopy(records[plan['predecessors']['audit38403']['receipt']]);fakereceipt['leader']['pid']=900000;fakereceipt['leader']['pgrp']=900000;fakereceipt['started_utc']='2026-12-04T11:00:01Z';fakereceipt['finished_utc']='2026-12-04T11:01:00Z'
fakeoutcome={'schema':'FICTIONAL_outer_terminal','started_utc':'2026-12-04T11:00:00Z','finished_utc':'2026-12-04T11:01:01Z','outer_exit_code':0,'proof_acceptance':False,'full_port_complete':False}
fakecollection={'schema':'FICTIONAL_collection','session_id':53314,'arguments':{'session_id':53314},'tool':'write_stdin','tool_result':{'exit_code':0,'chunk_id':'fictional','wall_time_seconds':1.0,'output':json.dumps(fakeoutcome)},'recorded_utc':'2026-12-04T11:01:02Z','proof_acceptance':False,'full_port_complete':False}
fakeabsence=copy.deepcopy(records[plan['predecessors']['audit38403']['absence']]);fakeabsence.update(schema='persistent_string_promotion_root_one_shot_absence_v1',started_utc='2026-12-04T11:02:00Z',finished_utc='2026-12-04T11:02:01Z',leaders=previous['leaders']+[fakereceipt['leader']]);fakeabsence['groups']=sorted(r['pgrp'] for r in fakeabsence['leaders'])
fakejob={'session_id':53314,'collection':desc(collectionpath),'outcome':desc(outcomepath),'collection_schema':fakecollection['schema'],'outcome_schema':fakeoutcome['schema'],'exit_code':0,'receipt_refs':[desc(receiptpath)],'unrecorded_child_group_identity':False,'launcher_pid':900001,'all_command_receipts_listed':True}
fakegate={'schema':'persistent_string_promotion_root_one_shot_schedule_v1','issuer':'root','one_shot':True,'serial_slot_assigned':True,'all_intervening_jobs_listed':True,'issued_utc':'2026-12-04T11:02:02Z','plan':{'path':str(PLAN),'sha256':sha(PLAN)},'launcher':{'path':str(P),'sha256':sha(P)},'recipe_sha256':plan['recipe']['sha256'],'expected_request_sha256':plan['expected_request_sha256'],'destinations':{'build':str(ns['BUILD']),'log':str(ns['LOG']),'outer_evidence':str(ns['OUT'])},'baseline_audit_absence':{'path':plan['predecessors']['audit38403']['absence'],'sha256':plan['predecessors']['audit38403']['pins'][plan['predecessors']['audit38403']['absence']]},'intervening_jobs':[fakejob],'fresh_root_absence':desc(absencepath),'proof_acceptance':False,'full_port_complete':False}
records.update({gatepath:fakegate,absencepath:fakeabsence,collectionpath:fakecollection,outcomepath:fakeoutcome,receiptpath:fakereceipt})
def gatecall(data=None):return ns['root_scheduling_gate'](FakeSnapshot(data),plan,gatepath,'a'*64,previous)
good('FICTIONAL-collected53314-root-gate82',gatecall)
for label,path,keys,value in [
 ('missing-known53314',gatepath,['intervening_jobs'],[]),('wrong-issuer',gatepath,['issuer'],'child'),('slot-unassigned',gatepath,['serial_slot_assigned'],False),
 ('automatic-gate',gatepath,['one_shot'],False),('incomplete-jobs',gatepath,['all_intervening_jobs_listed'],False),('wrong-plan',gatepath,['plan','sha256'],'0'*64),
 ('wrong-launcher-path',gatepath,['launcher','path'],str(OLD)),('wrong-launcher-sha-format',gatepath,['launcher','sha256'],'bad'),('wrong-recipe',gatepath,['recipe_sha256'],'0'*64),
 ('wrong-request',gatepath,['expected_request_sha256'],'0'*64),('wrong-build',gatepath,['destinations','build'],'/tmp/fake'),('wrong-baseline',gatepath,['baseline_audit_absence','sha256'],'0'*64),
 ('duplicate-session',gatepath,['intervening_jobs'],[fakejob,fakejob]),('boolean-session',gatepath,['intervening_jobs',0,'session_id'],True),
 ('unknown-knownsession',gatepath,['intervening_jobs',0,'session_id'],53315),('later-pending',gatepath,['intervening_jobs',0,'exit_code'],None),
 ('incomplete-receipts',gatepath,['intervening_jobs',0,'all_command_receipts_listed'],False),('missing-receipt',gatepath,['intervening_jobs',0,'receipt_refs'],[]),
 ('invented-unrecorded',gatepath,['intervening_jobs',0,'unrecorded_child_group_identity'],True),('relative-descriptor',gatepath,['intervening_jobs',0,'collection','path'],'relative'),
 ('bad-descriptor-sha',gatepath,['intervening_jobs',0,'collection','sha256'],'bad'),('not-collected',collectionpath,['tool'],'exec_command'),
 ('wrong-collected-session',collectionpath,['arguments','session_id'],53315),('wrong-collected-output',collectionpath,['tool_result','output'],'{}'),
 ('pending-terminal',collectionpath,['tool_result','exit_code'],None),('no-terminal-chunk',collectionpath,['tool_result','chunk_id'],''),('invalid-duration',collectionpath,['tool_result','wall_time_seconds'],True),
 ('receipt-no-terminal',receiptpath,['exit_code'],None),('receipt-wrong-status',receiptpath,['status'],'running'),('receipt-status-exit',receiptpath,['exit_code'],1),
 ('receipt-wrong-time',receiptpath,['finished_utc'],'2026-12-04T11:05:00Z'),('receipt-proof-claim',receiptpath,['proof_acceptance'],True),
 ('root-absence-drop-group',absencepath,['leaders'],previous['leaders']),('root-absence-empty',absencepath,['observations'],[]),('root-absence-raw',absencepath,['observations',0,'raw_stat'],'bad'),
 ('root-absence-errors',absencepath,['errors'],[{}]),('root-absence-disappeared',absencepath,['disappeared'],[1]),('root-absence-early',absencepath,['started_utc'],'2026-12-04T10:00:00Z'),
 ('root-issued-before-scan',gatepath,['issued_utc'],'2026-12-04T11:01:59Z'),('root-proof-claim',gatepath,['proof_acceptance'],True),
]:bad('root-gate-'+label,lambda path=path,keys=keys,value=value:gatecall(changed(path,keys,value)))
bad('root-gate-unpinned',lambda:ns['root_scheduling_gate'](FakeSnapshot(),plan,gatepath,'',previous))
bad('root-gate-outside-evidence',lambda:ns['root_scheduling_gate'](FakeSnapshot(),plan,'/tmp/gate.json','a'*64,previous))
# A later explicitly collected failure is also a terminal scheduling boundary.
data=copy.deepcopy(records);data[gatepath]['intervening_jobs'][0]['exit_code']=1;data[outcomepath]['outer_exit_code']=1;data[collectionpath]['tool_result']['exit_code']=1;data[collectionpath]['tool_result']['output']=json.dumps(data[outcomepath]);data[receiptpath]['exit_code']=1;data[receiptpath]['status']='command_failed'
good('FICTIONAL-collected53314-failure-gate82',lambda:gatecall(data))
# Hidden group/raw and hidden launcher PID cases use coherent raw stat edits.
for label,pid,group in [('latest-group',900010,900000),('later-launcher',900001,900001),('HOL-launcher',previous['required_absent_pids'][0],888888)]:
    data=copy.deepcopy(records);entry=FakeEntry(pid,group);row=ns['parse_proc_stat'](entry.raw,pid);data[absencepath]['observations'].append(row)
    bad('root-gate-live-'+label,lambda data=data:gatecall(data))

# All unchanged V4 predicate bodies remain exactly identical (including raw parser).
t4=ast.parse((C/'evidence/launch-persistent-string-promotion-actual-v4.py').read_text());f4={n.name:n for n in t4.body if isinstance(n,ast.FunctionDef)};f5={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
unchanged=['load_helpers','parse_proc_stat','validate_leader','validate_absence','scan_groups','prefix_timestamp','failed_prefix','optimization_guard','require','integer','utc','timestamp','fresh','save','failed_native','failed_promotion']
for name in unchanged:assert ast.dump(f4[name],include_attributes=False)==ast.dump(f5[name],include_attributes=False),name
n=copy.deepcopy(f5['legacy_predecessors']);n.name='predecessors';assert ast.dump(f4['predecessors'],include_attributes=False)==ast.dump(n,include_attributes=False)
assert P.read_text().index('bindings=snapshot.finish()')<P.read_text().index("scan=scan_groups(gate['leaders'])")
assert "'failed_group_scan':getattr(error,'scan_report',None)" in P.read_text()
for key in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP'):assert key in ast.get_source_segment(P.read_text(),f5['preflight'])
for key in ('--root-scheduling-gate','--root-scheduling-gate-sha256'):assert key in ast.get_source_segment(P.read_text(),f5['main'])
oldrecipe=read(C/'persistent-string-promotion-root-launch-plan-v1.json');recipe=records[plan['recipe']['path']]
assert ns['same_json'](oldrecipe['expected_request']['resource_contract'],recipe['resource_contract'])
assert [(i,a,b) for i,(a,b) in enumerate(zip(oldrecipe['command_argv'],recipe['command_argv'])) if a!=b]==[(i,oldrecipe['command_argv'][i],recipe['command_argv'][i]) for i in (7,9,15)]
assert plan['partial_certificate_sha256']==oldrecipe['partial_certificate_sha256']
for flag in ('authorized','ready','actual_job_started','actual_preflight','proof_acceptance','full_port_complete'):assert plan[flag] is False
assert plan['root_gate_contract']['future_path'] is None and plan['root_gate_contract']['future_sha256'] is None and plan['root_gate_contract']['known_running_session_terminal_evidence'] is None
record={'schema':'persistent_string_promotion_outer_v5_pure_tests_v1','source_sha256':sha(P),'plan_sha256':sha(PLAN),'harness_sha256':sha(Path(__file__)),'positive_count':sum(c.get('accepted',False) for c in cases),'negative_count':sum(c.get('rejected',False) for c in cases),'cases':cases,'unchanged_V4_predicates':unchanged+['predecessors renamed legacy_predecessors'],'retained_baseline_groups':81,'historical_raw_observations_checked':501+174+174+178+181,'root_gate_positive_fixtures':'fictional terminal outcomes only; not evidence or authorization','mandatory_known_intervening_session':53314,'actual_launcher_import_or_execution':False,'actual_preflight':False,'live_proc_build_prefix_object_read':False,'proof_tools_or_lock':False,'proof_acceptance':False,'full_port_complete':False}
with (E/'pure-tests-v1.json').open('x') as out:json.dump(record,out,indent=2,sort_keys=True);out.write('\\n')
print(json.dumps({key:record[key] for key in ('positive_count','negative_count','source_sha256','plan_sha256')},sort_keys=True))
'''
h.write_text(s)
