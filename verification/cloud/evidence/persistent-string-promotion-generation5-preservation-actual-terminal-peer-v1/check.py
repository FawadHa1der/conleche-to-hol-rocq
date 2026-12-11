from pathlib import Path
import ast,datetime,hashlib,json,math,re,shlex
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence';A=E/'persistent-string-promotion-generation5-preservation-actual-v1';S=E/'persistent-string-promotion-generation5-preservation-root-source-v1'
PINS={str(A/'tool-terminal-collection.json'):'b45a387a945edda08a5d3cff40dc075cb46be2dcd35d8c97eb844fa9080d7d1c',str(A/'exact-command-request.json'):'9147cb6962e3f7eea3ee2a0d53380595dceb303ca4fbf916b905b0174fa5a7fd',str(A/'outer-outcome.json'):'51b616b36de6f1ad9acdd3801208492eb8cf672474412204589f0001eb6f7ddf',str(A/'launch-start.json'):'dbf86de3c7bb9188f85f9c6dbedaf66d52f8cfc1c6d4cae5726de0f8370d4e4b',str(A/'tool-start-return.json'):'01f7341d9ce168162e0de9dd8cf5f15fe81da2fb2a2ba44ab0179e7fddee57e1',str(A/'tool-poll001-return.json'):'98bb2c493cbb228670f5d9205e7a77a4e3e0927f3134dd005fe0bf20cc31c43f',str(A/'tool-poll002-return.json'):'663aa764901a5d8c718e2cdb3386bc05c7e426c21b4738e9e31153e822c7aa29',str(C/'persistent-string-promotion-generation5-preservation-root-source-review-v1.json'):'49302f723a68e89f03e2b109e1a2deafab8894fd9dbed9a5437adac1632fb5c5',str(S/'launch.py'):'aca32de3871608c89ec2b37d5e4040ac984abd77962f9cf27d98d315de99aacf',str(S/'command-template.json'):'543c9a437030a82c007e54e06e988daabde2d621a59e7d9ebd0507cf6a09e8c8'}
checked={};raws={};cases=[]
def need(v,m):
 if not v:raise ValueError(m)
def check(m,v):need(v,m);cases.append(m)
def pairs(items):
 d={}
 for k,v in items:need(k not in d,'duplicate JSON key');d[k]=v
 return d
def reject(v):raise ValueError('nonfinite JSON constant '+v)
def floating(v):v=float(v);need(math.isfinite(v),'finite JSON float');return v
def strict(b):return json.loads(b.decode('utf-8'),object_pairs_hook=pairs,parse_constant=reject,parse_float=floating)
def same(a,b):return json.dumps(a,sort_keys=True,separators=(',',':'),allow_nan=False)==json.dumps(b,sort_keys=True,separators=(',',':'),allow_nan=False)
def doc(p):return strict(raws[str(p)])
def utc(v):
 need(type(v)is str,'UTC text');d=datetime.datetime.fromisoformat(v);need(d.utcoffset()==datetime.timedelta(0),'UTC timezone');return d
for p,h in PINS.items():
 raw=Path(p).read_bytes();need(len(raw)<=4*2**20,'finite authorized metadata/source leaf');need(hashlib.sha256(raw).hexdigest()==h,'exact authorized pin');raws[p]=raw;checked[p]=h
check('exact finite ten authorized source/metadata leaves authenticated',len(checked)==10)
collection=doc(A/'tool-terminal-collection.json');request=doc(A/'exact-command-request.json');outcome=doc(A/'outer-outcome.json');start=doc(A/'launch-start.json');rootpath=C/'persistent-string-promotion-generation5-preservation-root-source-review-v1.json';review=doc(rootpath);template=doc(S/'command-template.json')
check('exact closed full11 collection fields',set(collection)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split()))
check('exact generation5 collection and actual session64642',collection['schema']==template['actual_tool_collection_schema']=='promotion_generation5_preservation_actual_tool_terminal_collection_v1'and type(collection['session_id'])is int and collection['session_id']==64642 and collection['direct_tool_terminal_collected']is True)
check('collection acceptance flags false',collection['proof_acceptance']is False and collection['full_port_complete']is False)
expected=list(template['argv']);check('reviewed exact9 template remains inert',len(expected)==9 and expected[-1]is None and template['actual_dispatch_performed_by_template']is False)
expected[-1]=PINS[str(rootpath)]
check('expected argv anchored to reviewed source and root review',expected[5:]==[str(S/'launch.py'),PINS[str(S/'launch.py')],str(rootpath),PINS[str(rootpath)]])
check('actual exact command request equals independent template projection',set(request)=={'argv','cmd','cwd'}and same(request['argv'],expected)and request['cmd']==shlex.join(expected)and request['cwd']==template['cwd']=='/workspace/conleche-to-hol-rocq')
check('closed launch start scope',set(start)=={'schema','recorded_utc','launcher_pid','root_review_sha256','proof_acceptance','full_port_complete'}and start['schema']=='promotion_generation5_preservation_start_v1'and type(start['launcher_pid'])is int and start['launcher_pid']>0 and start['root_review_sha256']==PINS[str(rootpath)]and start['proof_acceptance']is False and start['full_port_complete']is False)
check('root review authenticates launcher and source scope only',review['issuer']=='root'and review['source_review_passed']is True and review['actual_preservation_authorized_after_fresh_serial_admission']is True and review['checked_files'].get(str(S/'launch.py'))==PINS[str(S/'launch.py')]and review['proof_acceptance']is False and review['full_port_complete']is False and review['usable_as_origin']is False)
check('retained source review did not claim actual archive acceptance',review['actual_archive_created']is False and review['whole_generation_preservation_accepted']is False and review['fresh_absence_observed']is False)
check('exact start and two poll vector',type(collection['collections'])is list and len(collection['collections'])==2)
calls=[collection['start'],*collection['collections']];separate=[doc(A/n)for n in ('tool-start-return.json','tool-poll001-return.json','tool-poll002-return.json')]
check('every complete preserved return equals separate retained file',all(same(a,b)for a,b in zip(calls,separate)))
check('exact ordered chunks and no fabricated poll timestamps',[c['tool_result']['chunk_id']for c in calls]==['6f4053','6456f6','4282c6']and all(set(c)=={'tool','arguments','tool_result'}for c in calls))
args=calls[0]['arguments'];check('actual start dispatch exactly template-derived',calls[0]['tool']=='exec_command'and args=={'cmd':shlex.join(expected),'workdir':'/workspace/conleche-to-hol-rocq','yield_time_ms':1000,'max_output_tokens':3000})
for index,call in enumerate(calls):
 result=call['tool_result'];need(type(result['chunk_id'])is str and type(result['output'])is str,'raw output metadata');need(type(result['original_token_count'])is int and result['original_token_count']>=0,'token count');need(type(result['wall_time_seconds'])in (int,float)and math.isfinite(result['wall_time_seconds'])and result['wall_time_seconds']>=0,'raw elapsed')
 required={'chunk_id','output','original_token_count','wall_time_seconds'}|({'session_id'}if index<2 else{'exit_code'})
 need(set(result)==required,'raw result field set')
 if index<2:need(type(result['session_id'])is int and result['session_id']==64642 and result['output']=='','active empty-output returns preserved')
 else:need(type(result['exit_code'])is int and result['exit_code']==0,'actual final exit0')
 if index:need(call['tool']=='write_stdin'and call['arguments']=={'session_id':64642,'chars':'','yield_time_ms':1000,'max_output_tokens':3000},'complete same-session passive polls')
cases.append('all raw returns checked including no early terminal and exact final exit0')
check('top terminal equals final preserved poll',all(same(collection[k],calls[-1][k])for k in ('tool','arguments','tool_result')))
check('closed successful outer outcome',set(outcome)==set('schema started_utc finished_utc outer_exit_code status command_argv attempt receipt_sha256 proof_acceptance usable_as_origin full_port_complete runner_status'.split())and outcome['schema']==template['outer_outcome_schema']=='promotion_generation5_preservation_outer_outcome_v1'and type(outcome['outer_exit_code'])is int and outcome['outer_exit_code']==0 and outcome['status']==outcome['runner_status']=='command_passed_not_proof_accepted')
check('outer acceptance flags remain false',all(outcome[k]is False for k in ('proof_acceptance','full_port_complete','usable_as_origin')))
check('receipt descriptor shape only; receipt path not opened',re.fullmatch('[0-9a-f]{64}',outcome['receipt_sha256'])is not None and str(Path(outcome['attempt']))==outcome['attempt']and outcome['attempt'].startswith('/workspace/.proof-native/persistent-string-promotion-generation5-preservation-jobs-v1/'))
check('worker argv ties to root reviewed worker without opening it',len(outcome['command_argv'])==7 and outcome['command_argv'][:5]==expected[:5]and outcome['command_argv'][5:]==[review['worker']['path'],review['worker']['sha256']])
output=''.join(c['tool_result']['output']for c in calls)
check('actual stdout equals exact sorted default-separator launcher encoding',output==json.dumps(outcome,sort_keys=True)+'\n'and same(strict(output.encode()),outcome))
check('persisted outcome equals exact reviewed save encoding',raws[str(A/'outer-outcome.json')]==(json.dumps(outcome,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())
check('source stdout expression unchanged and unexecuted',"print(json.dumps(outcome,sort_keys=True))"in raws[str(S/'launch.py')].decode())
times=[utc(review['recorded_utc']),utc(start['recorded_utc']),utc(outcome['started_utc']),utc(outcome['finished_utc']),utc(collection['recorded_utc'])]
check('all available root/start/outcome/collection UTC chronology ordered',times==sorted(times))
result={'schema':'generation5_preservation_actual_terminal_peer_check_v1','actual_terminal_and_dispatch_verified':True,'checks':cases,'passed':len(cases),'checked_files':checked,'actual_session_id':64642,'ordered_tool_chunks':['6f4053','6456f6','4282c6'],'actual_terminal_exit_code':0,'complete_named_start_and_poll_returns_verified':True,'actual_stdout_bytes':len(output.encode()),'available_utc_sequence':[d.isoformat()for d in times],'individual_poll_utc_timestamps_present':False,'individual_poll_utc_chronology_claimed':False,'chronology_scope':'Exact ordered named returns/session transitions and rootreview<=launch-start<=outer-start<=outer-finish<=collection UTC only. The preserved poll records have no per-poll UTC field; none was inferred or added.','root_review_map_followed':False,'worker_receipt_resources_inventory_archive_payload_or_process_accessed':False,'proof_acceptance':False,'full_port_complete':False}
print(json.dumps(result,sort_keys=True))
