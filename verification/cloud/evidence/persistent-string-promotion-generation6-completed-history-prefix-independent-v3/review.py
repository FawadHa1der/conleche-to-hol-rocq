import ast,datetime,hashlib,json,math,pathlib,shlex
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-generation6-completed-history-prefix-v3';H2=E/'persistent-string-promotion-generation6-completed-history-prefix-v2';OWN=pathlib.Path(__file__).parent
checked={};checks=[]
priorpath=E/'persistent-string-promotion-generation6-completed-history-prefix-independent-v2/review.json';prior=json.loads(priorpath.read_text())
assert hashlib.sha256(priorpath.read_bytes()).hexdigest()=='bca9ec40fc862cbbc8c7cbd8a14cd47bdc053a7960ff4e59c73d3737e19ccd4f'
helperpath=E/'persistent-string-promotion-generation6-completed-history-prefix-independent-v1/review.py';src=helperpath.read_bytes();assert hashlib.sha256(src).hexdigest()==prior['checked_files'][str(helperpath)]
names={'need','raw','doc','ref','load','flag','utc','terminal'};nodes=[n for n in ast.parse(src).body if isinstance(n,ast.FunctionDef)and n.name in names];assert len(nodes)==len(names)
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure finite reviewer functions>','exec'),globals())
raw(helperpath);doc(priorpath,'bca9ec40fc862cbbc8c7cbd8a14cd47bdc053a7960ff4e59c73d3737e19ccd4f')
manifest=doc(H/'manifest.json','a4aa147f1ed106f24db664043d79a1b9d442e6125250fc0a4330c84234ba3688');freeze=doc(H/'freeze.json','26c225a92d78ebde4f40396e99638a46545a219d64039089d180ee159ec7d0fc')
need(freeze['manifest']['sha256']==checked[str(H/'manifest.json')],'exact author freeze/manifest join')
for p,h in manifest['checked_source_and_retained_metadata'].items():
 need(p.startswith(str(C)+'/')and pathlib.Path(p).suffix in('.json','.py'),'finite source/metadata only');raw(p,h)
need(len(manifest['checked_source_and_retained_metadata'])==26 and sum(pathlib.Path(p).stat().st_size for p in manifest['checked_source_and_retained_metadata'])==manifest['total_bytes'],'complete26-file frozen source/metadata closure')
h=doc(H/'history.json','e7e6c9947258fc5e18eaa69b96161601c90100591c972bf0a95c39936bb50cb5');status=doc(H/'partial-admission-status.json','7656bb7f8394dad95433841ca0e5222a9fb3e8396a1c0ddf45733ca4625856f7')
vectors=doc(H/'vectors.json','8f2fafc0d07114b59f3c99773dac89d65b02d150f5866e858cef312b9c1e2c69');protocol=doc(H/'direct-job-protocol.json','fdcc90a22267da0f28e0ca41ec86b4b44002497ad0106aeb343e72912e2d342b')
old=doc(H2/'history.json','bf5389e0dde209262cc0a4ab9d8c28b40c494d1712d659e79c3f11fdafce089f');oldv=doc(H2/'vectors.json','3bf0f07628b30e9dcc8fb3122587422173bf5b1cf206e673dd936ab9467b5919')
need(prior['source_metadata_review_passed']is True and prior['blocking_findings']==[]and prior['history']==ref(H2/'history.json'),'independent prior-ten review join')
need(set(h)==set(old)and h['schema']==old['schema']=='persistent_string_promotion_completed_prefix_with_direct_linux_job_v1'and h['jobs'][:10]==old['jobs']and len(h['jobs'])==11 and h['root_disposition']==old['root_disposition'],'closed metadata schema; first ten jobs/root disposition unchanged')
need(h['issuer']=='source_candidate'and h['all_jobs_since_disposition_listed']is False and h['all_command_receipts_listed']is True,'candidate authority and incomplete admission retained')
j=h['jobs'][10];need(set(j)==set(old['jobs'][9])and len(j)==12,'unchanged direct12-field protocol without invented outer/start/preservation')
need(j['role']=='direct_linux_job_diagnostic'and j['terminal_protocol']=='direct_linux_job_cli_v1'and j['session_id']==46293 and j['exit_code']==j['raw_command_exit_code']==0 and j['runner_status']=='command_passed_not_proof_accepted','isolated direct diagnostic success only')
need(j['actual_command_count']==1 and j['all_command_receipts_listed']is True and j['receipt_refs']==[protocol['receipt']]and j['collection']==protocol['collection'],'one exact actual receipt/collection')
coll=load(j['collection']);receipt=load(protocol['receipt']);request=load(protocol['exact_command_request']);root=load(protocol['root_source_and_copy_review']);copied=load(protocol['retained_copy_manifest']);proposal=load(protocol['previous_reviewed_cli_interface'])
need(checked[j['collection']['path']]=='aad1c1d684ec2d126cb84cea3639917c3cbf74e52fa31fcfa5ef277152a2ffb9'and checked[protocol['receipt']['path']]=='45971252036f7b16b0a9c9a66a34e4124339fce56f3d455bfc6011ae2cfbdd6f','exact root-supplied actual pins')
need(j['collection_schema']==coll['schema']=='pool_copy0_v6_qed_factor_diagnostic_actual_tool_terminal_collection_v1','exact custom collection schema')
need(receipt['exit_code']==0 and receipt['failure']is None and receipt['status']==j['runner_status']and receipt['elapsed_seconds']==protocol['elapsed_seconds']==2.692760077996354,'actual successful diagnostic receipt')
need(receipt['leader']=={'pgrp':142476,'pid':142476,'ppid':142473,'rss_bytes':0,'start_ticks':5253079,'state':'R'},'exact actual leader identity')
need(coll['start']['tool']==request['tool']=='exec_command'and coll['start']['arguments']==request['arguments'],'actual dispatch equals separately pinned request')
need(checked[protocol['exact_command_request']['path']]=='60bd81007922267a846b978d9114bd53854213b3873e5cbe611760689fca3457','exact reviewed dispatch request')
out={'attempt':str(pathlib.Path(protocol['receipt']['path']).parent),'status':receipt['status'],'failure':None}
terminal(coll,46293,0,['995fab','02cbfa'],shlex.split(request['arguments']['cmd']),out)
need(protocol['stdout_envelope']==out and ''.join(x['tool_result']['output']for x in[coll['start'],*coll['collections']])==json.dumps(out)+'\n','exact direct-runner three-field stdout encoding')
O=E/'pool-copy0-v6-qed-factor-root-controls-v1'
for x,name in zip([coll['start'],*coll['collections']],['diagnostic-start.json','diagnostic-poll-001.json']):need(doc(O/name)==x,'retained actual wrapper '+name)
need(protocol['actual_chunk_ids']==['995fab','02cbfa']and protocol['outer_envelope_exists']is False and protocol['isolated_module_success_only']is True and protocol['whole_target_kernel_or_endpoint_accepted']is False and protocol['v7_runtime_validator_supports_this_row']is False,'no invented ordinary outer or kernel/endpoint/runtime credit')
need(request['root_review']==protocol['root_source_and_copy_review']and root['issuer']=='root'and root['source_review_passed']is True and root['copy_verified']is True,'root source/copy acceptance joins exact request')
sourcepeer=load(root['peer']);need(sourcepeer['source_review_passed']is True and sourcepeer['blocking_findings']==[]and copied['independent_source_review']==root['peer'],'independent source peer joins copy/root metadata')
need(root['candidate_sha256']==copied['candidate']['sha256']==sourcepeer['candidate']['sha256']=='809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617','exact isolated candidate source declaration')
need(request['copy_manifest']['sha256']==root['copy_manifest']['sha256']==protocol['retained_copy_manifest']['sha256']=='7311007cacb4280899351a6722a0af971531bcd17e995d421e780b61669406f2','exact new retained manifest closure')
need(receipt['command']==request['compiler_argv']==proposal['compiler_argv']and receipt['executable']==proposal['exact_executable_expected'],'unchanged reviewed compiler command and executable declaration')
need(receipt['runner_sha256']==checked[str(C/'linux_job.py')]=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6','same supervisor source')
for key in('timeout_seconds','rss_cap_bytes','reserve_bytes'):need(receipt['policy'][key]==root[key],'same reviewed resource policy '+key)
need(receipt['inputs']=={**copied['input_sha256'],request['copy_manifest']['path']:request['copy_manifest']['sha256']}and len(receipt['inputs'])==588,'exact587 copied declarations plus copy manifest; no native reads')
oldcopy=doc(E/'pool-copy0-v6-timing-root-controls-v1/retained-diagnostic-input-manifest.json','a23a7713d04668bc676328426f5df48d92eabcf98b8022b722e7adb36c8bc2c0')
oldmap={str(pathlib.Path(p).relative_to(oldcopy['destination'])):v for p,v in oldcopy['input_sha256'].items()};newmap={str(pathlib.Path(p).relative_to(receipt['cwd'])):v for p,v in copied['input_sha256'].items()}
need(len(newmap)==len(oldmap)==copied['copied_file_count']==587 and set(oldmap)==set(newmap),'same587 relative copied-input names')
need([k for k in oldmap if oldmap[k]!=newmap[k]]==['AguaLArenaPoolCopy0.v']and newmap['AguaLArenaPoolCopy0.v']==root['candidate_sha256'],'only declared Pool source hash changes;586 dependency hashes identical')
need(copied['canonical_source_modified']is False and copied['old_timing_context_modified']is False and copied['usable_as_origin']is False,'copy metadata preserves original context and denies origin')
observation=load(vectors['root_ancestry_observation']);need(checked[vectors['root_ancestry_observation']['path']]=='93e535c7cff89bb3e0b0a72a677b1064716d46ce88fcc7c6e180e859602ade02','exact root historical ancestry observation')
rows=observation['recorded_worker_ancestry'];need([x['pid']for x in rows]==[142476,142473,142472,142471,142469,599]and[x['ppid']for x in rows]==[142473,142472,142471,142469,599,0],'full recorded ancestry with persistent-service boundary')
for row in rows:
 tail=row['raw_stat'][row['raw_stat'].rfind(')')+2:].split();need(int(row['raw_stat'].split(' ',1)[0])==row['pid']and tail[0]==row['state']and int(tail[1])==row['ppid']and int(tail[2])==row['pgrp']and int(tail[19])==row['start_ticks'],'raw ancestry identity '+str(row['pid']))
need(all(rows[0][k]==receipt['leader'][k]for k in('pid','ppid','pgrp','start_ticks'))and observation['attempt']==out['attempt'],'ancestry matches actual recorded worker and attempt')
need(vectors['candidate_diagnostic_recorded_ancestry']==rows and vectors['candidate_diagnostic_task_controls']==j['control_pids']==sorted(x['pid']for x in rows[1:-1])==[142469,142471,142472,142473],'exact four new controls exclude599')
need(vectors['leaders']==oldv['leaders']+[receipt['leader']]and len(vectors['leaders'])==585,'one successful diagnostic leader extends585-vector')
need(vectors['required_absent_pids']==h['all_known_control_pids']==sorted(set(oldv['required_absent_pids'])|set(j['control_pids']))and len(h['all_known_control_pids'])==59 and 599 not in h['all_known_control_pids'],'exact59-control union')
need(sum(len(x['receipt_refs'])for x in h['jobs'])==351 and 234+351==585 and h['jobs'][3]['session_id']is None and len(h['jobs'][3]['receipt_refs'])==1,'351 completed receipts plus234 earlier baseline; genuine null remains')
need(status['history']==protocol['history']==vectors['history']==ref(H/'history.json')and status['direct_job_protocol']==ref(H/'direct-job-protocol.json')and status['vectors']==ref(H/'vectors.json'),'mandatory status/protocol/vector hash closure')
need(status['included_completed_job_count']==11 and status['candidate_diagnostic46293_terminal_incorporated']is True and status['mandatory_for_any_interpretation_of_history']is True and status['root_review_and_admission_pending']is True,'bounded eleven-job status remains mandatory/pending')
for k in('complete_for_future_admission','current_absence_observed','execution_authorization','root_history_issued','runtime_history_validator_must_accept','all_intervening_or_subsequent_jobs_claimed_complete'):need(status[k]is False,'false authority '+k)
for d in(h,status,vectors,protocol,manifest,freeze,coll,receipt,request,root,sourcepeer,copied,observation):flag(d)
need(protocol['native_input_hashes_are_declarations_not_rehashed_here']is True and protocol['execution_authorization']is False,'metadata-only declared inputs and no authority')
helper=raw(E/'persistent-string-promotion-recovery-gate-source-v11/recovery_operational_v11.py','df8bb6ce5aeab71a49c9ce675f7655a7e1bf6d791cb016cecddc7298585d56b1');fn=next(n for n in ast.parse(helper).body if isinstance(n,ast.FunctionDef)and n.name=='later_history')
def exact(d,keys,label):need(set(d)==set(keys.split()),label)
ns={'v11_history_require_activation':lambda:None,'exact':exact,'need':need,'same':lambda a,b:a==b};exec(compile(ast.Module(body=[fn],type_ignores=[]),'<pure unsupported-prefix rejection>','exec'),ns)
class Reader:
 def __init__(self,v):self.v=v
 def doc(self,d):return self.v
for v in(h,{**h,'issuer':'root','all_jobs_since_disposition_listed':True}):
 try:ns['later_history'](Reader(v),{}, {'disposition':h['root_disposition']},None,None)
 except AssertionError as ex:need(str(ex)=='post-disposition history authority','frozen V11 rejects unsupported direct-prefix schema')
 else:raise AssertionError('unsupported prefix admitted')
raw(__file__)
report={'schema':'persistent_string_promotion_generation6_completed_history_prefix_independent_review_v3','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'held_draft_independent','history':ref(H/'history.json'),'mandatory_status':ref(H/'partial-admission-status.json'),'vectors':ref(H/'vectors.json'),'direct_job_protocol':ref(H/'direct-job-protocol.json'),'prior_independent_review':ref(priorpath),'source_metadata_review_passed':True,'blocking_findings':[],'eleven_completed_jobs_internally_complete':True,'complete_for_future_admission':False,'whole_target_kernel_or_endpoint_accepted':False,'current_absence_observed':False,'execution_authorization':False,'root_history_issued':False,'native_payloads_read':False,'archive_decoded':False,'runtime_validation_performed':False,'pure_runtime_rejection_checks':2,'check_count':len(checks),'checks':checks,'checked_files':dict(sorted(checked.items())),'proof_acceptance':False,'full_port_complete':False}
with(OWN/'review.json').open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
raw(OWN/'review.json');print(json.dumps({'status':'passed','review':ref(OWN/'review.json'),'checks':len(checks),'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
