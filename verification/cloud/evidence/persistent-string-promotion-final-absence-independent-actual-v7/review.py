"""Independent retained-metadata absence review, no process/payload/operational reads."""
import ast,copy,datetime,hashlib,json,math,re,shlex
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-absence-independent-actual-v7'
O=E/'persistent-string-promotion-final-absence-root-launch-v7';A=E/'persistent-string-promotion-final-absence-v7'
D=E/'persistent-string-promotion-boundary-bindings-v7';S=E/'persistent-string-promotion-final-absence-source-v6'
checked={};checks=[];buffer={}
def ck(v,label):
 assert v,label
 checks.append(label)
def read(p,d=None):
 p=str(p)
 if p not in buffer:buffer[p]=Path(p).read_bytes()
 raw=buffer[p];sha=hashlib.sha256(raw).hexdigest();ck(d is None or sha==d,'SHA '+p);checked[p]=sha;return raw
def doc(p,d=None):return json.loads(read(p,d))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def canon(v):return json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False)
def utc(v):
 ck(type(v)is str,'timestamp text')
 t=datetime.datetime.fromisoformat(v);ck(t.utcoffset()==datetime.timedelta(0),'UTC timestamp');return t
def selected(raw,names,context):
 nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)and n.name in names]
 ck({n.name for n in nodes}==names,'exact selected pure functions '+','.join(sorted(names)))
 ns=dict(context);exec(compile(ast.Module(body=nodes,type_ignores=[]),'<selected-pure-validation>','exec'),ns);return ns
def save(p,v):
 raw=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(raw)
 return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
def rejects(f,label):
 try:f()
 except (ValueError,RuntimeError,AssertionError,TypeError,KeyError):checks.append(label)
 else:raise AssertionError(label)
rootpath=C/'persistent-string-promotion-final-absence-root-actual-terminal-review-v4.json'
root=doc(rootpath,'8a6372795924708bfe7b502ed7a10bf32b8b77f4610a204cd25e159128908702')
ck(root['issuer']=='root'and root['strict_raw_absence_reparsed']is True and root['full_actual_collection_verified']is True,'root completed actual metadata confirmation')
ck(len(root['checked_files'])==20,'exact root finite20 map')
for p,d in root['checked_files'].items():read(p,d)
collection=doc(O/'tool-terminal-collection.json','c09abb2b34dc41d19dad6de288cde5664031e81e5c54229911c1e8bed68bc206')
outcome=doc(A/'outcome.json');raw=doc(A/'raw-scan.json')
absence=doc(A/'root-one-shot-absence.json','64dd4eecbd9b884c94f40582fc979f65118e88764cbc186c5c8cb009eec575f3')
start=doc(O/'start.json');request=doc(O/'command-request.json')
activationpath=C/'persistent-string-promotion-final-absence-root-disposition-v7.json'
activation=doc(activationpath)
prepared=doc(D/'preparation-result.json','17c55c7691eb3e40f272f3ddd073c0bb3cecabbc3250f527e3c1d10c7a74dc09')
history_raw=read(D/'post-disposition-history.json','a7e86a942bd95309e02c330f6e582288865d738ddcb340b30abd840887b01dab');history=json.loads(history_raw)
acceptpath=C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json'
accepted=doc(acceptpath,'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1')
sourcepeerpath=C/'persistent-string-promotion-final-absence-launch-independent-source-review-v7.json'
sourcepeer=doc(sourcepeerpath,'29cf678bddb7c52482a608ed6a2b642937726d434c74a46c575f8d0a60bab99b')
ck(sourcepeer['source_review_passed']is True and sourcepeer['blocking_findings']==[],'frozen concrete launch source review clear')
read(O/'issue-request.py',sourcepeer['issue_source']['sha256'])
ck(sourcepeer['confirm_source']==ref(O/'confirm-scan.py'),'exact confirmed reviewed helper')
template=doc(S/'command-template.json','e5c7ba843329f498362bd815e9686ddd4cdb8816b469b84c5f5644c75d88182c')
argv=list(template['argv']);ck(len(argv)==9 and argv[-1]is None,'source template exact9 argv placeholder')
ck(argv[5]==str(S/'collector.py')and argv[6]==argv[7]==checked[str(S/'collector.py')],'authenticated exact source-buffer argv')
argv[-1]=checked[str(activationpath)]
ck(request['arguments']==start['arguments']==collection['arguments'],'exact requested/start/terminal argument equality')
ck(canon(start)==canon(collection['start']),'exact raw start retained')
ck(request['root_request']==ref(activationpath)and request['actual_preparation_acceptance']==ref(acceptpath),'requested activation and accepted preparation refs')
term_path=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'
terminal=selected(read(term_path,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'),set('require canon same strict_json integer utc no_acceptance validate_collection'.split()),{'ROOT':str(R),'json':json,'math':math,'datetime':datetime,'shlex':shlex})
ck(collection['schema']=='persistent_string_promotion_final_absence_actual_tool_terminal_collection_v1','scan collection schema')
adapted=dict(collection);adapted['schema']='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'
terminal['validate_collection'](adapted,argv,outcome);checks.append('reviewed pure full11 terminal validator accepts actual exact return')
ck(collection['session_id']is None and collection['collections']==[],'synchronous null tool session no polls')
ck(collection['tool_result']['chunk_id']=='ac1724'and type(collection['tool_result']['exit_code'])is int and collection['tool_result']['exit_code']==0,'actual ac1724 primitive zero terminal')
for mutation,label in [('exit','boolean zero rejected'),('output','altered stdout rejected'),('session','invented session rejected')]:
 bad=copy.deepcopy(adapted)
 if mutation=='exit':
  bad['start']['tool_result']['exit_code']=False;bad['tool_result']['exit_code']=False
 elif mutation=='output':
  bad['start']['tool_result']['output']+=' ';bad['tool_result']['output']+=' '
 else:bad['session_id']=1
 rejects(lambda bad=bad:terminal['validate_collection'](bad,argv,outcome),label)
fields='schema issuer started_utc finished_utc source root_activation prepared_result status raw_scan_available raw_scan files absence_validated actual_preparation_revalidated command_child_spawned compiler_launch_authorized proof_acceptance full_port_complete error traceback'
ck(set(outcome)==set(fields.split()),'exact complete outcome envelope')
ck(outcome['status']=='absence_validated_not_proof_accepted'and outcome['issuer']=='root','root non-proof absence outcome')
ck(outcome['raw_scan_available']is True and outcome['absence_validated']is True and outcome['error']is None and outcome['traceback']is None,'successful retained absence facts')
ck(all(outcome[k]is False for k in ('actual_preparation_revalidated','command_child_spawned','compiler_launch_authorized','proof_acceptance','full_port_complete')),'outcome authority and child exclusions')
ck(outcome['source']==ref(S/'collector.py')and outcome['root_activation']==ref(activationpath)and outcome['prepared_result']==ref(D/'preparation-result.json'),'outcome exact source/activation/preparation joins')
ck(accepted['issuer']=='root'and accepted['actual_full_preparation_accepted']is True and accepted['actual_tool_terminal_collected']is True and type(accepted['actual_tool_terminal_exit_code'])is int and accepted['actual_tool_terminal_exit_code']==0,'prior actual preparation acceptance')
ck(accepted['preparation_result']==ref(D/'preparation-result.json')and accepted['history']==ref(D/'post-disposition-history.json'),'accepted full history and preparation joins')
ck(prepared['history_ref']==ref(D/'post-disposition-history.json')and canon(prepared['history'])==canon(history),'full embedded prepared history exact')
ck((json.dumps(history,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()==history_raw,'complete prepared-history canonical bytes')
ck(prepared['complete_input_refs'][str(D/'post-disposition-history.json')]==checked[str(D/'post-disposition-history.json')],'prepared-history input map pin')
ck(len(prepared['complete_input_refs'])==13201 and accepted['complete_input_count_with_history']==13201,'complete metadata input count only')
ck(len(history['jobs'])==11 and history['issuer']=='root'and history['all_jobs_since_disposition_listed']is True and history['all_command_receipts_listed']is True,'eleven complete prepared jobs')
ck([(i,len(j['receipt_refs']))for i,j in enumerate(history['jobs'])if j['session_id']is None]==[(3,1)],'genuine null-session job retained')
sessions=[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]
ck(canon(prepared['post_disposition_sessions'])==canon(sessions),'ten exact positive job sessions')
ck(sorted(j['session_id']for j in history['jobs']if j['session_id']is not None)==sessions,'complete prepared session coverage')
leaders=prepared['leaders'];pids=prepared['required_absent_pids']
ck(len(leaders)==585 and len(pids)==59,'585 leader /59 control census')
ck(all(set(x)==set('pid pgrp ppid rss_bytes start_ticks state'.split())for x in leaders),'typed leader identity fields')
ck(all(type(x[k])is int and x[k]>0 for x in leaders for k in ('pid','pgrp','start_ticks')),'primitive positive leader identity')
ck(all(type(x[k])is int and x[k]>=0 for x in leaders for k in ('ppid','rss_bytes')),'nonnegative leader process/accounting metadata')
ck(all(x['pid']==x['pgrp']and type(x['state'])is str and len(x['state'])==1 and x['state']in 'RSDZTWtXxKWPI'for x in leaders),'leader own group and Linux state')
ck(len({x['pgrp']for x in leaders})==585,'unique complete leader groups')
ck(all(type(x)is int and x>0 for x in pids)and pids==sorted(set(pids)),'unique sorted typed control vector')
ck(history['all_known_control_pids']==pids,'full history control union equality')
ck(set(activation)==set('schema issuer issued_utc source root_source_review prepared_result actual_preparation_accepted no_intervening_command_jobs proof_acceptance full_port_complete'.split()),'exact10 activation fields')
ck(activation['schema']=='persistent_string_promotion_final_absence_root_disposition_v1'and activation['issuer']=='root','root activation schema')
ck(activation['actual_preparation_accepted']is True and activation['no_intervening_command_jobs']is True,'root actual preparation and serial assertion')
ck(activation['source']==ref(S/'collector.py')and activation['prepared_result']==ref(D/'preparation-result.json'),'activation exact source/prepared')
srpath=C/'persistent-string-promotion-final-absence-root-source-review-v6.json'
sr=doc(srpath,'898cc35d82679aaffcc5a79a75dbc7ce1c89eb5143f41a9f50362ed14689fc3a')
ck(activation['root_source_review']==ref(srpath)and sr['source_review_passed']is True and sr['blocking_findings']==[],'activation current source clearance')
ck(all(sr['checked_files'].get(p)==d for p,d in root['checked_files'].items()if p in [str(S/'collector.py'),str(C/'linux_job.py'),str(E/'hol-remaining100-success-portable-source-v2/worker.py'),str(E/'guard-hol-remaining100-completed-audit-v3.py'),str(E/'hol-remaining100-success-portable-outer-source-v2/launcher.py'),str(E/'launch-persistent-string-promotion-actual-v6.py'),str(E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py')]),'root clearance covers exact collector SOURCE_PINS')
ck(0<=(utc(outcome['started_utc'])-utc(activation['issued_utc'])).total_seconds()<=120,'activation120s freshness at actual scan start')
ck(canon(outcome['raw_scan'])==canon(raw),'retained outcome/raw scan byte-value identity')
ck(outcome['files']=={'absence':ref(A/'root-one-shot-absence.json'),'raw_scan':ref(A/'raw-scan.json')},'retained output file exact descriptors')
ck(set(raw)==set('started_utc finished_utc groups observations members errors disappeared'.split()),'exact7 raw scan keys')
ck(raw['members']==raw['errors']==raw['disappeared']==[],'no recorded member/error/disappeared rows')
ck(raw['groups']==sorted(x['pgrp']for x in leaders),'raw complete group vector')
ck(type(raw['observations'])is list and len(raw['observations'])==149,'149 actual retained observation rows')
worker=E/'hol-remaining100-success-portable-source-v2/worker.py'
parser=selected(read(worker,'7168d6004360732d37a0f91d2bc3fab5d7e97e53816bb30b88aef0118d5ecab2'),{'require','parse_fresh_proc_stat'},{'re':re})
seen=set();groups=set(raw['groups']);controls=set(pids)
for i,row in enumerate(raw['observations']):
 ck(set(row)==set('pid pgrp start_ticks state raw_stat'.split()),'closed retained stat row '+str(i))
 parsed=parser['parse_fresh_proc_stat'](str(row['pid']),row['raw_stat'])
 ck(canon(parsed)==canon(row),'pure raw Linux stat identity reparse '+str(i))
 ck(row['pid']not in seen and row['pgrp']not in groups and row['pid']not in controls,'recorded distinct process excludes target groups/controls '+str(i));seen.add(row['pid'])
expected={**raw,'schema':'persistent_string_promotion_root_one_shot_absence_v7','issuer':'root','leaders':leaders,'required_absent_pids':pids,'proof_acceptance':False,'full_port_complete':False}
ck(canon(absence)==canon(expected),'entire absence record equals raw observations plus exact prepared vectors')
times=[accepted['recorded_utc'],activation['issued_utc'],outcome['started_utc'],raw['started_utc'],raw['finished_utc'],outcome['finished_utc'],collection['recorded_utc'],root['recorded_utc']]
parsed_times=[utc(x)for x in times];ck(all(x<=y for x,y in zip(parsed_times,parsed_times[1:])),'accepted preparation through root confirmation chronology')
ck(utc(prepared['latest_history_utc'])<=utc(raw['started_utc'])<=utc(raw['finished_utc'])<=utc(outcome['finished_utc']),'recorded absence bounded by prepared history and actual finish')
ck(root['final_absence']==ref(A/'root-one-shot-absence.json')and root['tool_terminal_collection']==ref(O/'tool-terminal-collection.json'),'root acceptance exact absence/collection joins')
ck(root['group_count']==585 and root['control_pid_count']==59 and root['raw_observation_count']==149,'root metadata counts independently matched')
ck(root['actual_tool_session']is None and type(root['actual_tool_terminal_exit_code'])is int and root['actual_tool_terminal_exit_code']==0,'root exact synchronous zero terminal')
ck(all(root[k]is False for k in ('new_scan_performed_by_metadata_helper','independent_actual_boundary_accepted','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete')),'root actual review excludes broader authority')
ck(all(v[k]is False for v in [activation,accepted,sourcepeer,prepared,history]for k in ('proof_acceptance','full_port_complete')),'all joined evidence proof/full flags false')
read(Path(__file__))
record={'schema':'persistent_string_promotion_final_absence_independent_retained_actual_review_v7','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'held_draft_independent','retained_metadata_review_passed':True,'blocking_findings':[],'root_actual_review':ref(rootpath),'actual_tool_terminal_collection':ref(O/'tool-terminal-collection.json'),'final_absence':ref(A/'root-one-shot-absence.json'),'raw_scan':ref(A/'raw-scan.json'),'prepared_result':ref(D/'preparation-result.json'),'prepared_history':ref(D/'post-disposition-history.json'),'concrete_source_review':ref(sourcepeerpath),'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'actual_terminal_chunk':'ac1724','actual_tool_session':None,'actual_terminal_exit_code':0,'complete_job_count':11,'positive_sessions':sessions,'genuine_null_job_preserved':True,'complete_input_declarations':13201,'leader_groups':585,'control_pids':59,'retained_process_observations':149,'retained_members_errors_disappeared':[0,0,0],'strict_full11_exact_return_verified':True,'all_retained_stat_rows_purely_reparsed':True,'source_and_prepared_metadata_join_verified':True,'scope':'Independent bounded retained source/JSON metadata verification. The observed absence describes the recorded scan interval, not a new/current physical observation. Root serial-history assertion and accepted preparation are authenticated, not independently reconstructed from new process state. Declared input payloads and native files were not dereferenced; no operational module or issuer/confirmer/scanner entry point executed.','independent_physical_reobservation_performed':False,'new_process_scan_performed':False,'current_process_absence_observed_by_this_review':False,'declared_payloads_read':False,'operational_entrypoints_executed':False,'execution_authorization':False,'independent_actual_boundary_accepted':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
rr=save(H/'review.json',record);print(json.dumps({'review':rr,'checks':len(checks),'checked_files':len(checked),'retained_metadata_review_passed':True,'full_port_complete':False},sort_keys=True))

