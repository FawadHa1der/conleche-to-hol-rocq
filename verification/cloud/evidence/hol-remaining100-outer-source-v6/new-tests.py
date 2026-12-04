# New exact failed53314, canonical gate, latest chain, and final scan tests.
execute=plan['predecessors']['execute53314']
for label,field,keys,value in [
 ('wrong-session','collection',['session_id'],53315),('pending','collection',['retained_result','exit_code'],None),
 ('bool-exit','collection',['retained_result','exit_code'],True),('wrong-collection-schema','collection',['schema'],'normal_collection'),
 ('stdout-mismatch','collection',['retained_result','output'],'{}'),('empty-chunk','collection',['retained_result','chunk_id'],''),
 ('duration-bool','collection',['retained_result','wall_time_seconds'],True),('wrong-argv','outcome',['command_argv'],[]),
 ('result-passed','result',['status'],'passed'),('result-usable','result',['usable_as_origin'],True),('result-no-exception','result',['exception'],''),
 ('missing-command','result',['commands'],[]),('wrong-result-pin','result',['request_sha256'],'0'*64),
 ('receipt-wrong-schema','receipt',['schema'],True),('receipt-wrong-exit','receipt',['exit_code'],1),('receipt-pending','receipt',['status'],'running'),
 ('receipt-wrong-policy','receipt',['policy','timeout_seconds'],120.0),('receipt-argv','receipt',['command'],[]),('receipt-cwd','receipt',['cwd'],'/tmp/wrong'),
 ('receipt-bad-state','receipt',['leader','state'],'UNKNOWN'),('invented-output','receipt',['outputs'],{'fake':'0'*64}),
 ('diagnosed-kernel','diagnosis',['kernel_started'],True),('diagnosed-adjacency','diagnosis',['adjacency_started'],True),('diagnosed-count','diagnosis',['actual_commands_started'],2),
 ('diagnosed-success','diagnosis',['outer_exit_code'],0),('diagnosed-other-receipt','diagnosis',['receipt_sha256'],'0'*64),
 ('absence-incomplete','absence',['observations'],records[execute['absence']]['observations'][:-1]),('absence-bad-raw','absence',['observations',0,'raw_stat'],'bad'),
 ('absence-drop-group','absence',['leaders'],records[execute['absence']]['leaders'][:-1]),('absence-disappeared','absence',['disappeared'],[1]),
 ('absence-members','absence',['members'],[{}]),('absence-errors','absence',['errors'],[{}]),('absence-launcher','absence',['launcher_pid_absent'],False),
 ('absence-early','absence',['started_utc'],'2026-12-04T01:00:00Z'),('acceptance','result',['proof_acceptance'],True),
]:chain_bad('53314-'+label,execute[field],keys,value)
for field in ('kernel_receipt','kernel_result','assumption_categories','recursive_kernel_checked'):
 data=copy.deepcopy(records);data[execute['result']][field]={}
 bad('53314-invented-'+field,lambda data=data:ns['predecessors'](FakeSnapshot(data),plan))
# File-backed placeholder is meaningless. FakeSnapshot supplies only FICTIONAL records.
# All fixture paths are removed on completion and never serve as authority.
with tempfile.TemporaryDirectory(prefix='fictional-HOLV6-',dir=C/'evidence') as temporary:
 fakebase=Path(temporary);gatepath=str(fakebase/'NOT-A-SCHEDULING-GATE.fixture');Path(gatepath).write_text('FICTIONAL PLACEHOLDER\n')
 absencepath=str(fakebase/'absence.json');desc=lambda path:{'path':path,'sha256':'a'*64}
 fakejobs=[];newleaders=[]
 for index,session in enumerate((12663,27377)):
  cpath=str(fakebase/f'collection{session}.json');opath=str(fakebase/f'outcome{session}.json');rpath=str(fakebase/f'receipt{session}.json')
  receipt=copy.deepcopy(records[plan['predecessors']['audit38403']['receipt']]);receipt['leader'].update(pid=900000+index*10,pgrp=900000+index*10)
  receipt.update(started_utc=f'2026-12-04T11:0{index*2}:01Z',finished_utc=f'2026-12-04T11:0{index*2}:59Z')
  outcome={'schema':'FICTIONAL_outer_terminal','started_utc':f'2026-12-04T11:0{index*2}:00Z','finished_utc':f'2026-12-04T11:0{index*2+1}:00Z','outer_exit_code':0,'proof_acceptance':False,'full_port_complete':False}
  collection={'schema':'FICTIONAL_collection','session_id':session,'arguments':{'session_id':session},'tool':'write_stdin','tool_result':{'exit_code':0,'chunk_id':'fictional','wall_time_seconds':1.0,'output':json.dumps(outcome)},'recorded_utc':f'2026-12-04T11:0{index*2+1}:01Z','proof_acceptance':False,'full_port_complete':False}
  job={'session_id':session,'collection':desc(cpath),'outcome':desc(opath),'collection_schema':collection['schema'],'outcome_schema':outcome['schema'],'exit_code':0,'receipt_refs':[desc(rpath)],'unrecorded_child_group_identity':False,'launcher_pid':900001+index*10,'all_command_receipts_listed':True}
  fakejobs.append(job);newleaders.append(receipt['leader']);records.update({cpath:collection,opath:outcome,rpath:receipt})
 fakeabsence=copy.deepcopy(records[execute['absence']]);fakeabsence.update(schema='hol_remaining100_root_one_shot_absence_v1',started_utc='2026-12-04T11:04:00Z',finished_utc='2026-12-04T11:04:01Z',leaders=previous['leaders']+newleaders)
 fakeabsence['groups']=sorted(r['pgrp']for r in fakeabsence['leaders'])
 fakegate={'schema':'hol_remaining100_root_one_shot_schedule_v1','issuer':'root','one_shot':True,'serial_slot_assigned':True,'all_intervening_jobs_listed':True,'issued_utc':'2026-12-04T11:04:02Z','plan':{'path':str(PLAN),'sha256':sha(PLAN)},'launcher':{'path':str(P),'sha256':sha(P)},'producer_plan':{'path':str(C/'remaining100-linux-plan-v3.json'),'sha256':plan['producer_plan_sha256']},'command_argv':plan['argv'],'resource_policy':plan['resource_policy'],'destinations':{'build':str(ns['BUILD']),'evidence':str(ns['EVIDENCE']),'log':str(ns['LOG']),'outer_evidence':str(ns['OUT'])},'baseline_execute_absence':{'path':execute['absence'],'sha256':execute['pins'][execute['absence']]},'intervening_jobs':fakejobs,'fresh_root_absence':desc(absencepath),'proof_acceptance':False,'full_port_complete':False}
 records.update({gatepath:fakegate,absencepath:fakeabsence})
 def gatecall(data=None,path=gatepath,digest='a'*64):return ns['root_scheduling_gate'](FakeSnapshot(data),plan,path,digest,previous)
 good('FICTIONAL12663-and27377-completed-gate84',gatecall)
 cpath=fakejobs[0]['collection']['path'];opath=fakejobs[0]['outcome']['path'];rpath=fakejobs[0]['receipt_refs'][0]['path']
 for label,path,keys,value in [
  ('missing12663',gatepath,['intervening_jobs'],fakejobs[1:]),('missing27377',gatepath,['intervening_jobs'],fakejobs[:1]),
  ('wrong-issuer',gatepath,['issuer'],'child'),('slot-unassigned',gatepath,['serial_slot_assigned'],False),('automatic',gatepath,['one_shot'],False),
  ('missing-complete-enumeration',gatepath,['all_intervening_jobs_listed'],False),('plan',gatepath,['plan','sha256'],'0'*64),
  ('launcher-path',gatepath,['launcher','path'],str(OLD)),('launcher-sha',gatepath,['launcher','sha256'],'bad'),
  ('producer',gatepath,['producer_plan','sha256'],'0'*64),('argv',gatepath,['command_argv'],[]),('resource',gatepath,['resource_policy','rss_cap_bytes'],2*1024**3),
  ('build',gatepath,['destinations','build'],'/tmp/wrong'),('evidence',gatepath,['destinations','evidence'],'/tmp/wrong'),('baseline',gatepath,['baseline_execute_absence','sha256'],'0'*64),
  ('duplicate-session',gatepath,['intervening_jobs'],[fakejobs[0]]+fakejobs),('boolean-session',gatepath,['intervening_jobs',0,'session_id'],True),
  ('pending',gatepath,['intervening_jobs',0,'exit_code'],None),('unlisted-receipts',gatepath,['intervening_jobs',0,'all_command_receipts_listed'],False),
  ('receipt-missing',gatepath,['intervening_jobs',0,'receipt_refs'],[]),('invented-unrecorded',gatepath,['intervening_jobs',0,'unrecorded_child_group_identity'],True),
  ('relative-descriptor',gatepath,['intervening_jobs',0,'collection','path'],'relative'),('bad-descriptor-sha',gatepath,['intervening_jobs',0,'collection','sha256'],'bad'),
  ('not-collected',cpath,['tool'],'exec_command'),('wrong-collected-session',cpath,['arguments','session_id'],99),
  ('stdout',cpath,['tool_result','output'],'{}'),('terminal-pending',cpath,['tool_result','exit_code'],None),('empty-chunk',cpath,['tool_result','chunk_id'],''),
  ('bool-duration',cpath,['tool_result','wall_time_seconds'],True),('receipt-pending',rpath,['exit_code'],None),('receipt-schema',rpath,['schema'],True),
  ('receipt-runner',rpath,['runner_sha256'],'0'*64),('receipt-scope',rpath,['scope'],'proof accepted'),('receipt-running',rpath,['status'],'running'),
  ('receipt-status-exit',rpath,['exit_code'],1),('receipt-time',rpath,['finished_utc'],'2026-12-04T12:00:00Z'),('receipt-proof',rpath,['proof_acceptance'],True),
  ('absence-group',absencepath,['leaders'],previous['leaders']),('absence-empty',absencepath,['observations'],[]),('absence-raw',absencepath,['observations',0,'raw_stat'],'bad'),
  ('absence-errors',absencepath,['errors'],[{}]),('absence-disappeared',absencepath,['disappeared'],[1]),('absence-members',absencepath,['members'],[{}]),
  ('absence-early',absencepath,['started_utc'],'2026-12-04T10:00:00Z'),('gate-early',gatepath,['issued_utc'],'2026-12-04T11:03:59Z'),('proof-claim',gatepath,['proof_acceptance'],True),
 ]:bad('new-root-'+label,lambda path=path,keys=keys,value=value:gatecall(changed(path,keys,value)))
 bad('new-root-unpinned',lambda:gatecall(digest=''))
 data=copy.deepcopy(records);data[gatepath]['extra']='unknown';bad('new-root-extra-field',lambda:gatecall(data))
 data=copy.deepcopy(records);data[gatepath]['intervening_jobs'][0].update(receipt_refs=[],unrecorded_child_group_identity=True)
 bad('known12663-cannot-have-unrecorded-receipt',lambda:gatecall(data))
 for index,job in enumerate(fakejobs):
  data=copy.deepcopy(records);cp=job['collection']['path'];op=job['outcome']['path'];rp=job['receipt_refs'][0]['path']
  data[gatepath]['intervening_jobs'][index]['exit_code']=1;data[op]['outer_exit_code']=1;data[cp]['tool_result']['exit_code']=1;data[cp]['tool_result']['output']=json.dumps(data[op]);data[rp].update(exit_code=1,status='command_failed')
  good('FICTIONAL-collected-failure-is-scheduling-only-'+str(index),lambda data=data:gatecall(data))
 for label,pid,group in [('latest-group',900020,900010),('later-launcher',900011,900011),('old-HOL-launcher',previous['required_absent_pids'][0],888888),('53314-launcher',previous['required_absent_pids'][-1],888888)]:
  data=copy.deepcopy(records);entry=FakeEntry(pid,group);data[absencepath]['observations'].append(ns['parse_proc_stat'](entry.raw,pid))
  bad('new-root-hidden-'+label,lambda data=data:gatecall(data))
 # Canonical raw spelling must be checked before normalization/byte access.
 for label,path in [('relative','relative'),('outside','/tmp/gate.json'),('parent',str(fakebase)+'/../'+fakebase.name+'/NOT-A-SCHEDULING-GATE.fixture'),('dot',str(fakebase)+'/./NOT-A-SCHEDULING-GATE.fixture'),('double-slash',str(fakebase)+'//NOT-A-SCHEDULING-GATE.fixture')]:
  bad('canonical-'+label,lambda path=path:gatecall(path=path))
 alias=fakebase/'file-alias';alias.symlink_to(Path(gatepath));bad('canonical-file-alias',lambda:gatecall(path=str(alias)))
 directory=fakebase/'directory-alias';directory.symlink_to(fakebase,target_is_directory=True);bad('canonical-directory-alias',lambda:gatecall(path=str(directory/Path(gatepath).name)))
 hard=fakebase/'hardlink';os.link(gatepath,hard);bad('canonical-hardlink',lambda:gatecall());hard.unlink()
 fifo=fakebase/'fifo';os.mkfifo(fifo);bad('canonical-fifo-before-read',lambda:gatecall(path=str(fifo)))
 bad('canonical-directory-leaf',lambda:gatecall(path=str(fakebase)))
 # Actual Snapshot only on temporary fictional files, retaining alias/bytes at finish.
 snapshotns={'os':os,'stat':stat,'Path':Path,'hashlib':hashlib,'json':json,'math':math}
 exec(compile(ast.Module(body=[n for n in snap.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))],type_ignores=[]),'snapshot-fixture','exec'),snapshotns)
 real=snapshotns['Snapshot']();ns['canonical_gate_path'](real,gatepath);real.file(gatepath);real.finish();good('canonical-real-snapshot-positive',lambda:True)
 for mutation in ('bytes','same-byte-replacement','link','retarget'):
  p=fakebase/('late-'+mutation);p.write_text('same');real=snapshotns['Snapshot']();ns['canonical_gate_path'](real,str(p));real.file(p)
  if mutation=='bytes':p.write_text('changed')
  if mutation=='same-byte-replacement':p.unlink();p.write_text('same')
  if mutation=='link':os.link(p,fakebase/'late-new-link')
  if mutation=='retarget':p.unlink();p.symlink_to(Path(gatepath))
  bad('canonical-terminal-'+mutation,real.finish)

# Mathematical producer selection/resource profile and fragment identity.
f6={n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
htext=(C/'evidence/launch-hol-remaining100-actual-v5.py').read_text();ht={n.name:n for n in ast.parse(htext).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
ptext=(C/'evidence/launch-persistent-string-promotion-actual-v5.py').read_text();pt={n.name:n for n in ast.parse(ptext).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assembly=read(E/'assembly.json')
for name in assembly['hol_functions_identical']:assert ast.dump(f6[name],include_attributes=False)==ast.dump(ht[name],include_attributes=False),name
for name in assembly['promotion_functions_identical']:assert ast.dump(f6[name],include_attributes=False)==ast.dump(pt[name],include_attributes=False),name
n=copy.deepcopy(f6['parse_fresh_proc_stat']);n.name='parse_proc_stat';assert ast.dump(n,include_attributes=False)==ast.dump(ht['parse_proc_stat'],include_attributes=False)
n=copy.deepcopy(f6['predecessors_before_execute']);n.name='predecessors';assert ast.dump(n,include_attributes=False)==ast.dump(pt['predecessors'],include_attributes=False)
text=P.read_text();assert text.index('bindings=snapshot.finish()')<text.index("groups=scan_groups(gate['leaders'])")
oldplan=read(C/'remaining100-outer-launch-candidate-v5.json');producer=read(C/'remaining100-linux-plan-v3.json')
assert ns['same_json'](plan['resource_policy'],oldplan['resource_policy']) and ns['same_json'](plan['argv'],producer['launch_argv'])
assert producer['source_count']==100 and producer['expected_export_count']==516 and producer['command_count']==106
assert plan['root_gate_contract']['required_intervening_sessions']==[12663,27377]
for flag in ('authorized','ready','actual_job_started','actual_preflight_observed','proof_acceptance','full_port_complete'):assert plan[flag]is False
for key in ('root_gate_path','root_gate_sha256'):assert plan['root_gate_contract'][key]is None
record={'schema':'hol_outer_v6_pure_tests_v1','source_sha256':sha(P),'plan_sha256':sha(PLAN),'harness_sha256':sha(Path(__file__)),'positive_count':sum(c.get('accepted',False)for c in cases),'negative_count':sum(c.get('rejected',False)for c in cases),'cases':cases,'retained_baseline_groups':82,'future_gate_fixtures':'fictional only; no outcome or authorization','actual_launcher_import_or_execution':False,'actual_preflight':False,'live_proc_build_prefix_object_read':False,'proof_tools_or_lock':False,'proof_acceptance':False,'full_port_complete':False}
print(json.dumps(record,sort_keys=True))
