import ast,copy,datetime,hashlib,json,math,pathlib,shlex
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-generation6-completed-history-prefix-v2';H1=E/'persistent-string-promotion-generation6-completed-history-prefix-v1';OWN=pathlib.Path(__file__).parent
checked={};checks=[]
helperpath=E/'persistent-string-promotion-generation6-completed-history-prefix-independent-v1/review.py'
priorreviewpath=helperpath.parent/'review.json';priorreview=json.loads(priorreviewpath.read_text())
assert hashlib.sha256(priorreviewpath.read_bytes()).hexdigest()=='c45909b1d2e8a657674b95670a4a7644169bcf6dc2dececa683191faa5c283ed'
source=helperpath.read_bytes();assert hashlib.sha256(source).hexdigest()==priorreview['checked_files'][str(helperpath)]
names={'need','raw','doc','ref','load','flag','utc','terminal'}
nodes=[n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)and n.name in names];assert len(nodes)==len(names)
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<reviewer finite metadata functions>','exec'),globals())
raw(helperpath);doc(priorreviewpath,'c45909b1d2e8a657674b95670a4a7644169bcf6dc2dececa683191faa5c283ed')
manifest=doc(H/'manifest.json','a86e4919ede58a0403b062f3af3f9590e9809f2eef62c21c40a0202492d14c78');freeze=doc(H/'freeze.json','b1ec382486b5eee3d88f7c7799e81a8a91b461b638a742f40912db42ac226009')
need(freeze['manifest']['sha256']==checked[str(H/'manifest.json')],'author freeze binds exact manifest')
for p,h in manifest['checked_source_and_retained_metadata'].items():
 need(str(C)+'/' in p and pathlib.Path(p).suffix in ('.json','.py'),'finite source/metadata only');raw(p,h)
need(len(manifest['checked_source_and_retained_metadata'])==27 and sum(pathlib.Path(p).stat().st_size for p in manifest['checked_source_and_retained_metadata'])==manifest['total_bytes'],'author27-file source/metadata closure')
h=doc(H/'history.json','bf5389e0dde209262cc0a4ab9d8c28b40c494d1712d659e79c3f11fdafce089f')
status=doc(H/'partial-admission-status.json','36345506abb7c223ec959476bceec09dd5e56262073d85d11702b8956f4140b5')
vectors=doc(H/'vectors.json','3bf0f07628b30e9dcc8fb3122587422173bf5b1cf206e673dd936ab9467b5919')
protocol=doc(H/'direct-job-protocol.json','57d0dbef53b421e8bf00ea2b3161a45f7f5c07384586f142f70efc829c3ba5d2')
h1=doc(H1/'history.json','5059f19454b60494578f1c62d94fb7f1605a4a68aa4ea71a69cd9ec3cf54b0d9');v1=doc(H1/'vectors.json','44ac6bc98bd6de1b4d5ca6686f00a197684bc3a3649d09526ac1ebe8072a3704')
need(priorreview['source_metadata_review_passed']is True and priorreview['blocking_findings']==[] and priorreview['history']==ref(H1/'history.json'),'independent prior nine-prefix review joined')
need(set(h)==set(h1) and h['schema']=='persistent_string_promotion_completed_prefix_with_direct_linux_job_v1' and h['schema']!=h1['schema'],'distinct closed10 metadata schema for direct job')
need(h['jobs'][:9]==h1['jobs'] and h['root_disposition']==h1['root_disposition'] and len(h['jobs'])==10,'all nine prior completed jobs unchanged')
need(h['issuer']=='source_candidate' and h['all_jobs_since_disposition_listed']is False and h['all_command_receipts_listed']is True,'not a complete root-issued runtime history')
job=h['jobs'][9]
need(set(job)==set('actual_command_count all_command_receipts_listed collection collection_schema control_pids exit_code raw_command_exit_code receipt_refs role runner_status session_id terminal_protocol'.split()),'exact12 direct-job fields with no outer/start/preservation')
need(job['role']=='direct_linux_job_diagnostic' and job['terminal_protocol']=='direct_linux_job_cli_v1' and job['session_id']==42707 and job['exit_code']==1 and job['raw_command_exit_code']==-15 and job['runner_status']=='resource_stopped','exact diagnostic type and two distinct exit codes')
need(job['actual_command_count']==1 and job['all_command_receipts_listed']is True and job['receipt_refs']==[protocol['receipt']] and job['collection']==protocol['collection'],'one actual receipt and exact actual collection')
collection=load(job['collection']);receipt=load(protocol['receipt']);request=load(protocol['exact_command_request'])
need(job['collection_schema']==collection['schema']=='pool_copy0_v6_timing_diagnostic_actual_tool_terminal_collection_v1','actual custom collection schema')
need(checked[protocol['receipt']['path']]=='7394d85f24acdefbed3025fa5fa153dfdbc6de8eed4b10989d7a7157b3a79834' and checked[protocol['collection']['path']]=='9eee0a03bb256814c6fa26f00fe8b8d3e457ceb1adeb045cd40b1a0990464d08','root-supplied exact terminal and receipt pins')
need(receipt['status']=='resource_stopped' and receipt['exit_code']==-15 and receipt['failure']=='RuntimeError: wall time cap' and receipt['elapsed_seconds']==300.1148986480039,'exact diagnostic wall-time stop')
need(receipt['leader']=={'pgrp':140062,'pid':140062,'ppid':140059,'rss_bytes':0,'start_ticks':5168069,'state':'R'},'actual recorded diagnostic leader')
expected={'attempt':str(pathlib.Path(protocol['receipt']['path']).parent),'status':receipt['status'],'failure':receipt['failure']}
need(protocol['stdout_envelope']==expected and protocol['outer_envelope_exists']is False and protocol['v7_ordinary_runtime_validator_supports_this_row']is False,'protocol explicitly lacks ordinary outer and runtime support')
need(collection['start']['tool']==request['tool']=='exec_command' and collection['start']['arguments']==request['arguments'],'actual dispatch exactly matches independently pinned command request')
need(checked[protocol['exact_command_request']['path']]=='f19b6307c62b910b293b2c0aa6fc989fa99511a3ed00c056a1e07f063353d12b','independent command request pin')
argv=shlex.split(request['arguments']['cmd'])
terminal(collection,42707,1,['04dfc4','b6dcc6','b778ad','1749b8','f00f71'],argv,expected)
need(''.join(x['tool_result']['output']for x in[collection['start'],*collection['collections']])==json.dumps(expected)+'\n','exact direct-runner three-field stdout encoding')
need(protocol['actual_chunk_ids']==['04dfc4','b6dcc6','b778ad','1749b8','f00f71'],'protocol exact five raw calls')
O=E/'pool-copy0-v6-timing-root-controls-v1'
for call,name in zip([collection['start'],*collection['collections']],['diagnostic-start.json','diagnostic-poll-001.json','diagnostic-poll-002.json','diagnostic-poll-003.json','diagnostic-poll-004.json']):need(doc(O/name)==call,'retained actual wrapper equality '+name)
rootsource=load(protocol['root_source_review']);copyroot=load(protocol['copy_root_acceptance']);copied=load(protocol['retained_copy_manifest']);proposal=load(protocol['reviewed_proposal'])
need(rootsource['source_review_passed']is True and rootsource['issuer']=='root' and rootsource['compiler_argv']==request['compiler_argv']==receipt['command'],'reviewed compiler command joins request and actual receipt')
need(request['copy_manifest']['sha256']==protocol['retained_copy_manifest']['sha256']==copyroot['copy_manifest']['sha256'],'actual copy acceptance and retained manifest join')
need(copyroot['copied_input_hashes_and_recorded_identities_rechecked']is True and copyroot['copy_terminal_exit_code']==0 and copied['diagnostic_only_no_acceptance']is True,'copy evidence accepted only for diagnostic inputs')
need(len(copied['input_sha256'])==587 and copied['copied_file_count']==587 and copied['destination']==receipt['cwd'],'copied declaration count and isolated diagnostic cwd')
expected_inputs={**copied['input_sha256'],request['copy_manifest']['path']:request['copy_manifest']['sha256']}
need(receipt['inputs']==expected_inputs and len(expected_inputs)==588,'exact587 copied-input declarations plus copy manifest declaration; no payload dereference')
need(receipt['executable']==proposal['exact_executable_expected'],'separate executable descriptor equals reviewed proposal')
need(receipt['runner_sha256']==checked[str(C/'linux_job.py')]=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6','exact linux_job source')
for k in ('timeout_seconds','rss_cap_bytes','reserve_bytes'):need(receipt['policy'][k]==rootsource[k],'unchanged reviewed resource policy '+k)
obs=load(vectors['root_ancestry_observation'])
need(checked[vectors['root_ancestry_observation']['path']]=='2566fcacd2f4a6567df1535e24a6a73b5e26815ca8bfb151bd4481bcf46d461b','exact historical root live-control observation')
ancestry=obs['recorded_worker_ancestry'];need([x['pid']for x in ancestry]==[140062,140059,140058,140057,140055,599] and [x['ppid']for x in ancestry]==[140059,140058,140057,140055,599,0],'complete recorded worker ancestry')
for row in ancestry:
 tail=row['raw_stat'][row['raw_stat'].rfind(')')+2:].split()
 need(int(row['raw_stat'].split(' ',1)[0])==row['pid'] and tail[0]==row['state'] and int(tail[1])==row['ppid'] and int(tail[2])==row['pgrp'] and int(tail[19])==row['start_ticks'],'raw ancestry identity '+str(row['pid']))
need(all(ancestry[0][k]==receipt['leader'][k]for k in ('pid','ppid','pgrp','start_ticks')),'historically observed leader matches actual receipt identity')
need(vectors['diagnostic_recorded_ancestry']==ancestry and vectors['diagnostic_task_controls']==job['control_pids']==sorted(x['pid']for x in ancestry[1:-1])==[140055,140057,140058,140059],'exact four task controls; exclude persistent599')
need(vectors['leaders']==v1['leaders']+[receipt['leader']] and len(vectors['leaders'])==584,'one exact completed diagnostic leader added')
controls=sorted(set(v1['required_absent_pids'])|set(job['control_pids']));need(vectors['required_absent_pids']==h['all_known_control_pids']==controls and len(controls)==55 and 599 not in controls,'exact55-control union')
need(sum(len(j['receipt_refs'])for j in h['jobs'])==350 and 234+350==584 and h['jobs'][3]['session_id']is None and len(h['jobs'][3]['receipt_refs'])==1,'234baseline plus350 receipts; genuine null job unchanged')
need(status['history']==protocol['history']==vectors['history']==ref(H/'history.json') and status['direct_job_protocol']==ref(H/'direct-job-protocol.json') and status['vectors']==ref(H/'vectors.json'),'mandatory sidecar/protocol/vector exact hash closure')
need(status['mandatory_for_any_interpretation_of_history']is True and status['diagnostic42707_terminal_incorporated']is True and status['included_completed_job_count']==10,'explicit bounded ten-job status')
for k in ('complete_for_future_admission','current_absence_observed','execution_authorization','root_history_issued','runtime_history_validator_must_accept','all_intervening_or_subsequent_jobs_claimed_complete'):need(status[k]is False,'false authority '+k)
for d in (h,status,vectors,protocol,manifest,freeze,collection,receipt,request,rootsource,copyroot,copied,obs):flag(d)
need(protocol['native_input_hashes_are_declarations_not_rehashed_here']is True and protocol['execution_authorization']is False,'metadata protocol does not claim physical replay or launch authority')
helper=raw(E/'persistent-string-promotion-recovery-gate-source-v11/recovery_operational_v11.py','df8bb6ce5aeab71a49c9ce675f7655a7e1bf6d791cb016cecddc7298585d56b1')
fn=next(n for n in ast.parse(helper).body if isinstance(n,ast.FunctionDef)and n.name=='later_history')
def exact(d,keys,label):need(set(d)==set(keys.split()),label)
ns={'v11_history_require_activation':lambda:None,'exact':exact,'need':need,'same':lambda a,b:a==b}
exec(compile(ast.Module(body=[fn],type_ignores=[]),'<pure unsupported history schema rejection>','exec'),ns)
class Reader:
 def __init__(self,v):self.value=v
 def doc(self,d):return self.value
for value in (h,{**h,'issuer':'root','all_jobs_since_disposition_listed':True}):
 try:ns['later_history'](Reader(value),{}, {'disposition':h['root_disposition']},None,None)
 except AssertionError as ex:need(str(ex)=='post-disposition history authority','existing runtime rejects unsupported schema even if authority flags forged')
 else:raise AssertionError('unsupported direct history admitted')
raw(__file__)
review={'schema':'persistent_string_promotion_generation6_completed_history_prefix_independent_review_v2','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'held_draft_independent','history':ref(H/'history.json'),'mandatory_status':ref(H/'partial-admission-status.json'),'vectors':ref(H/'vectors.json'),'direct_job_protocol':ref(H/'direct-job-protocol.json'),'prior_independent_review':ref(priorreviewpath),'source_metadata_review_passed':True,'blocking_findings':[],'ten_completed_jobs_internally_complete':True,'complete_for_future_admission':False,'current_absence_observed':False,'execution_authorization':False,'root_history_issued':False,'native_payloads_read':False,'archive_decoded':False,'runtime_validation_performed':False,'pure_runtime_rejection_checks':2,'check_count':len(checks),'checks':checks,'checked_files':dict(sorted(checked.items())),'proof_acceptance':False,'full_port_complete':False}
with (OWN/'review.json').open('x')as f:json.dump(review,f,sort_keys=True,indent=2);f.write('\n')
raw(OWN/'review.json');print(json.dumps({'status':'passed','review':ref(OWN/'review.json'),'checks':len(checks),'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
