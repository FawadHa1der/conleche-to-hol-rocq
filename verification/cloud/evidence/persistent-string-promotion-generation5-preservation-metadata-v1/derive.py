"""Finite retained metadata/history census only; no payload hashing or archive work."""
from pathlib import Path
import ast,collections,datetime,hashlib,json,math,os,re,shlex,stat
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';B=Path('/workspace/.proof-native/linux-persistent-string-promotion-v5');O=E/'persistent-string-promotion-actual-launch-v5';H=E/'persistent-string-promotion-generation5-preservation-metadata-v1';L=E/'persistent-string-promotion-gate-materialization-root-launch-v5'
checked={}
def raw(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest()
 if h is not None:assert d==h,(str(p),d,h)
 if str(p)in checked:assert checked[str(p)]==d
 checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p,h=None):raw(p,h);return {'path':str(p),'sha256':checked[str(p)]}
def save(p,v):
 with Path(p).open('x')as f:f.write(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n')
 return ref(p)
rootpath=C/'persistent-string-promotion-v5-failure-root-metadata-disposition-v1.json';root=doc(rootpath,'e4b5843198db776bafa6c439f156937501eca072faeebc172383422b20faf014')
pre=doc(O/'preflight.json','5d68a4a22553a2550a18e8057bfdd602c20575fba80e72a23080189e7398eee5');launch=doc(O/'launch-start.json','1517435cad7d542319cee34767303e2f3a6480904483956d16c85874391951ad');outcome=doc(O/'outer-outcome.json','9a905ef159ee183e24f1b41e8c505c67e990df0356f966bd42a1eb2525e79649')
result=doc(B/'partial-extension-result.json','090587c420ee98c734aeac5f6d26bb78a63795ce19a107ed5b0d52ce268e1b8b');collection=doc(L/'guard-tool-terminal-collection.json','f5cdf9d3b81aa72f68b78e6682891853b1f1da1c7aefe2bced6b80d5df7b6a80')
template=doc(E/'persistent-string-promotion-gate-materialization-source-v2/guard-command-template.json','a1108d21616e03893af9416609a269dc0a81425b1ae1f0885d35fc15decb7cc3')
writer=doc(E/'persistent-string-promotion-gate-materialization-v5/outcome.json','1837007d735af2c55dd0ec623800c55fcf3b667b943f93be09861dea58ec55f7');accept=doc(C/'persistent-string-promotion-gate-materialization-root-actual-acceptance-v5.json','593ab9324f59695171a8810e83a6803b5ee88e5589bc701836cbc45244b9e58c')
assert accept['actual_gate_materialization_accepted']is True and accept['gate']=={'path':outcome['root_gate_path'],'sha256':outcome['root_gate_sha256']} and writer['files']['gate']==accept['gate']
assert writer['captured_input_count']==writer['second_full_read_count']==writer['final_identity_check_count']==4610 and writer['captured_input_bytes']==1469806954
oldpath=E/'persistent-string-promotion-generation4-preservation-source-v2/worker.py';old=raw(oldpath,'08c99863cd63ea8039f6e55cb6ae6a8022cbf4ac1996804869d6872de5037d89');tree=ast.parse(old)
names={'require','canon','same','strict_json','integer','utc','no_acceptance','validate_failed_collection'}
nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in names];assert {n.name for n in nodes}==names
ns={'ROOT':R,'datetime':datetime,'json':json,'math':math,'re':re,'shlex':shlex,'OUTCOME_ORDER':'schema started_utc finished_utc status outer_exit_code producer_exit_code outer_log command_argv expected_request_sha256 root_gate_path root_gate_sha256 proof_acceptance full_port_complete'.split()}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<exact preserved failed collection validator>','exec'),ns)
argv=list(template['argv']);assert len(argv)==9 and argv[-1]is None and argv[-2]==outcome['root_gate_path'];argv[-1]=outcome['root_gate_sha256'];ns['validate_failed_collection'](collection,argv,outcome)
assert collection['session_id']==73700 and len(collection['collections'])==19 and collection['tool_result']['chunk_id']=='b0f3c5'and collection['tool_result']['exit_code']==1
assert outcome['outer_exit_code']==outcome['producer_exit_code']==1 and outcome['status']=='producer_failed'and result['status']=='not_passed'
assert len(result['commands'])==115 and result['commands'][-1]['label']=='compile_AguaLArenaPoolCopy0'
new=[];receipts=[];statuses=collections.Counter();parents=set();declared_inputs={};raw_evidence={}
for item in result['commands']:
 p=Path(item['receipt']);j=doc(p,item['receipt_sha256']);receipts.append({'path':str(p),'sha256':item['receipt_sha256'],'label':item['label']});new.append(j['leader']);statuses[j['status']]+=1;parents.add(j['leader']['ppid'])
 assert j['proof_acceptance']is False and j['full_port_complete']is False
 for q,d in j['inputs'].items():
  assert re.fullmatch('[0-9a-f]{64}',d)
  if q in declared_inputs:assert declared_inputs[q]==d,('conflicting declared command input',q)
  declared_inputs[q]=d
 for q,d in j['evidence_files'].items():raw_evidence[str(p.parent/q)]=d
failed=doc(receipts[-1]['path'],receipts[-1]['sha256'])
assert dict(statuses)=={'command_passed_not_proof_accepted':114,'resource_stopped':1}and parents=={105205}
assert failed['status']=='resource_stopped'and failed['exit_code']==-15 and failed['failure']=='RuntimeError: wall time cap'and failed['elapsed_seconds']>=300
assert failed['policy']['timeout_seconds']==300 and failed['policy']['rss_cap_bytes']==4*2**30 and failed['policy']['reserve_bytes']==7*2**30
assert raw(Path(receipts[-1]['path']).parent/'command.log',failed['evidence_files']['command.log'])==b''
prior=pre['root_scheduling_gate']['leaders'];prior_controls=pre['root_scheduling_gate']['required_absent_pids'];leaders=[*prior,*new]
assert len(prior)==351 and len(prior_controls)==33 and len(leaders)==len({x['pgrp']for x in leaders})==466
rows={x['pid']:x for x in pre['prior_group_scan']['observations']};pid=launch['launcher_pid'];chain=[]
assert pid==105115
while pid!=599:
 assert pid in rows;row=rows[pid];tail=row['raw_stat'].rsplit(')',1)[1].split();ppid=int(tail[1]);chain.append({**row,'ppid_from_raw_stat':ppid});pid=ppid
new_controls=sorted({x['pid']for x in chain}|parents);controls=sorted(set(prior_controls)|set(new_controls))
assert new_controls==[105111,105113,105114,105115,105205]and len(controls)==38
marker_pins={};kinds=collections.Counter();special={}
markers=sorted((B/'compiled').glob('*.json'));assert len(markers)==689
for p in markers:
 j=doc(p);marker_pins[str(p)]=checked[str(p)];kinds[j['kind']]+=1
 if p.stem in ('AguaLArenaPoolCopy0Loop','AguaLArenaPoolCopy0Memory'):special[p.stem]={'path':str(p),'sha256':checked[str(p)],'kind':j['kind']}
assert dict(kinds)=={'reused_partial_certificate':577,'compiled':112}or dict(kinds)=={'compiled':112,'reused_partial_certificate':577}
assert len(special)==2 and all(x['kind']=='compiled'for x in special.values())
# Metadata-only census: never read any generation file content here.
stack=[B];directories=files=bytes_total=0;metadata_rows=[]
while stack:
 p=stack.pop();s=p.lstat();rel='generation'+('/'+str(p.relative_to(B))if p!=B else '')
 metadata_rows.append((rel,s.st_mode,s.st_size,s.st_nlink,s.st_dev,s.st_ino,s.st_mtime_ns,s.st_ctime_ns))
 if stat.S_ISDIR(s.st_mode):
  directories+=1;stack.extend(sorted(p.iterdir(),reverse=True))
 else:
  assert stat.S_ISREG(s.st_mode)and s.st_nlink==1,('unexpected census leaf',rel);files+=1;bytes_total+=s.st_size
census={'schema':'persistent_string_promotion_generation5_metadata_census_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'build':str(B),'file_count':files,'directory_count_including_root':directories,'regular_file_bytes':bytes_total,'metadata_vector_sha256':hashlib.sha256(json.dumps(sorted(metadata_rows),separators=(',',':')).encode()).hexdigest(),'all_census_leaves_single_link_regular':True,'whole_generation_content_hashes_computed':False,'current_process_absence_observed':False,'proof_acceptance':False,'full_port_complete':False}
census_ref=save(H/'generation-census.json',census)
history={'schema':'persistent_string_promotion_generation5_preservation_history_v1','actual_session':73700,'actual_exit_code':1,'prior_gate':accept['gate'],'prior_preflight':ref(O/'preflight.json'),'prior_leaders':prior,'prior_controls':prior_controls,'new_leaders':new,'leaders':leaders,'new_controls':new_controls,'required_absent_pids':controls,'command_receipts':receipts,'observed_per_attempt_control_rows':chain,'producer_control_basis':'All115 receipt leaders explicitly name parent105205; no raw producer observation or PID arithmetic is fabricated.','excluded_persistent_executor':{'pid':599,'scope':'persistent shared executor daemon and ancestors above it excluded, matching root control scope','observed_parent_boundary':True},'root_failure_metadata':ref(rootpath),'retained_census':census_ref,'actual_tool_collection':ref(L/'guard-tool-terminal-collection.json'),'actual_tool_chunks':[x['tool_result']['chunk_id']for x in [collection['start'],*collection['collections']]],'root_control_scope_instruction':'Include every raw-observed per-attempt launcher ancestor below599 and receipt-observed producer105205.','root_control_union_acceptance_required':True,'ordinary_jobs_added_for_metadata':False,'fresh_current_absence_observed':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
history_ref=save(H/'history.json',history)
marker_ref=save(H/'marker-pins.json',{'schema':'persistent_string_promotion_generation5_marker_pins_v1','checked_files':marker_pins,'marker_count':689,'fresh_compiles':112,'original_partial_reuse':577,'successful_repaired_modules':special,'proof_acceptance':False,'full_port_complete':False})
input_ref=save(H/'declared-command-inputs.json',{'schema':'persistent_string_promotion_generation5_declared_command_input_closure_v1','command_receipts':receipts,'declared_inputs':dict(sorted(declared_inputs.items())),'declared_raw_evidence':dict(sorted(raw_evidence.items())),'input_payload_bytes_opened_or_hashes_rechecked':False,'source':'exact115 authenticated receipt metadata maps, with conflicts refused','proof_acceptance':False,'full_port_complete':False})
observation={'schema':'persistent_string_promotion_generation5_preservation_metadata_observation_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'history':history_ref,'census':census_ref,'marker_pins':marker_ref,'declared_command_inputs':input_ref,'checked_files':dict(sorted(checked.items())),'failed_collection_validated_by_exact_preserved_source':True,'actual_guard_session':73700,'actual_guard_exit':1,'command_receipts':115,'command_statuses':dict(statuses),'leaders':466,'controls':38,'markers':689,'fresh_compiles':112,'reused':577,'failed_source_line_observed':None,'empty_failed_command_log':True,'failed_timeout_receipt':receipts[-1],'stop_action':failed['stop_action'],'sampled_peak_group_rss_bytes':failed['sampled_peak_group_rss_bytes'],'minimum_headroom_bytes':failed['minimum_headroom_bytes'],'no_archive_or_payload_replay':True,'whole_generation_content_hashes_computed':False,'fresh_current_absence_observed':False,'whole_generation_preserved':False,'ordinary_job_created':False,'proof_acceptance':False,'full_port_complete':False}
observed_ref=save(H/'observation.json',observation)
print(json.dumps({'history':history_ref,'census':census_ref,'marker_pins':marker_ref,'declared_command_inputs':input_ref,'observation':observed_ref,'checked_metadata_files':len(observation['checked_files']),'leader_count':466,'control_count':38,'file_count':files,'directory_count':directories,'regular_file_bytes':bytes_total,'declared_command_inputs_count':len(declared_inputs),'actual_archive_or_job':False,'full_port_complete':False},sort_keys=True))
