"""Independent failed-capture accountability; metadata reads and selected lstat only."""
import ast,copy,datetime,hashlib,json,re,shlex,stat,subprocess
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-'
H=E/(P+'capture-v7-census-refusal-v1');O=Path(__file__).parent;L=E/(P+'boundary-preparation-root-launch-v7');A=E/(P+'boundary-preparation-v7');checked={};checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and stat.S_ISREG(s.st_mode)and s.st_size<=16*2**20
 b=p.read_bytes();t=p.lstat();assert all(getattr(s,k)==getattr(t,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 d=sha(b);assert h is None or d==h,(str(p),d,h);assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def utc(s):
 d=datetime.datetime.fromisoformat(s.replace('Z','+00:00'));assert d.utcoffset()==datetime.timedelta(0);return d
def check(n,v):
 assert v,n
 checks.append(n)
def write(p,v):
 with Path(p).open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
rootpath=C/(P+'boundary-preparation-v7-census-failure-root-disposition-v1.json');root=doc(rootpath,'153e53053a671d7a7951114246d860364f7560177a40a391d0b34a2219335b10')
for p,h in root['checked_files'].items():read(p,h)
check('all21 root failure metadata/source pins match',len(root['checked_files'])==21)
collection=doc(L/'tool-terminal-collection.json');outcome=doc(A/'outcome.json');command=doc(L/'command-request.json');requestpath=C/(P+'boundary-preparation-root-disposition-v7.json');request=doc(requestpath)
template=doc(E/(P+'boundary-preparation-source-v6/command-template.json'),'b40d35be08ab40643e65c0f2ceeff6b010d95d7405bd33e2cc7f05faca20c405');argv=copy.deepcopy(template['argv']);assert argv[8]is None;argv[8]=checked[str(requestpath)]
def verify_terminal(c):
 assert set(c)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split())
 assert c['schema']=='persistent_string_promotion_boundary_preparation_actual_tool_terminal_collection_v1'and type(c['session_id'])is int and c['session_id']==39652
 assert c['direct_tool_terminal_collected']is True and c['proof_acceptance']is False and c['full_port_complete']is False
 start=c['start'];assert set(start)=={'tool','arguments','tool_result'}and start['tool']=='exec_command'and start['arguments']==command['arguments']
 assert shlex.split(start['arguments']['cmd'])==argv and start['arguments']['workdir']==str(R)
 sr=start['tool_result'];assert sr['chunk_id']=='b97134'and type(sr['session_id'])is int and sr['session_id']==39652 and sr['output']==''and 'exit_code'not in sr
 assert type(c['collections'])is list and len(c['collections'])==1
 poll=c['collections'][0];assert set(poll)=={'tool','arguments','tool_result','recorded_utc'}and poll['tool']=='write_stdin'
 assert poll['arguments']=={'session_id':39652,'chars':'','yield_time_ms':10000,'max_output_tokens':12000}
 terminal=poll['tool_result'];assert terminal['chunk_id']=='b4f40a'and type(terminal['exit_code'])is int and terminal['exit_code']==1 and 'session_id'not in terminal
 assert {k:c[k]for k in ('tool','arguments','tool_result')}=={k:poll[k]for k in ('tool','arguments','tool_result')}
 assert len(terminal['output'].splitlines())==1 and json.loads(terminal['output'])==outcome
 assert utc(request['issued_utc'])<=utc(outcome['started_utc'])<=utc(outcome['finished_utc'])<=utc(poll['recorded_utc'])<=utc(c['recorded_utc'])
verify_terminal(collection);check('exact39652 full11 failure terminal start and sole timed poll validated',True)
check('raw retained start and poll equal collection entries',doc(L/'start.json')==collection['start']and doc(L/'poll-001.json')==collection['collections'][0])
mutations=[('boolean session',lambda c:c.__setitem__('session_id',True)),('replayed session',lambda c:c.__setitem__('session_id',64642)),('missing timed poll field',lambda c:c['collections'][0].pop('recorded_utc')),('extra poll replay',lambda c:c['collections'].append(copy.deepcopy(c['collections'][0]))),('boolean exit',lambda c:c['collections'][0]['tool_result'].__setitem__('exit_code',True)),('false successful exit',lambda c:c['collections'][0]['tool_result'].__setitem__('exit_code',0)),('different terminal chunk',lambda c:c['collections'][0]['tool_result'].__setitem__('chunk_id','fake')),('stdout mismatch',lambda c:c['collections'][0]['tool_result'].__setitem__('output','{}\n')),('top-last mismatch',lambda c:c.__setitem__('tool','exec_command')),('nonempty poll stdin',lambda c:c['collections'][0]['arguments'].__setitem__('chars','x'))]
for label,mutation in mutations:
 bad=copy.deepcopy(collection);mutation(bad)
 try:verify_terminal(bad)
 except (AssertionError,KeyError,ValueError,TypeError):check('reject terminal mutation '+label,True)
 else:raise AssertionError('accepted '+label)
check('exact reviewed loader source and request handoff',len(argv)==9 and argv[5]==request['source']['path']and argv[6]==argv[7]==request['source']['sha256']and sha(argv[4].encode())=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'and len(argv[4].encode())==2394 and outcome['source_arguments']==[argv[5],argv[7],argv[8]]and request['source']['sha256']=='cc76dc0d3001ae121c5b234a8a98c463fd3327b544cf8d77ce311a9c77cfdd00')
check('request and outcome bind exact issued request',command['root_request']==outcome['root_request']==ref(requestpath)and set(request)==set('schema issuer issued_utc source binding materializer materializer_root_source_review runner_root_source_review proof_acceptance full_port_complete'.split())and request['issuer']=='root'and request['proof_acceptance']is False and request['full_port_complete']is False)
for k in ('source','binding','materializer','materializer_root_source_review','runner_root_source_review'):read(request[k]['path'],request[k]['sha256'])
runnerroot=doc(request['runner_root_source_review']['path']);matroot=doc(request['materializer_root_source_review']['path']);binding=doc(request['binding']['path']);source=read(request['source']['path']).decode()
check('issued request follows exact root source clearances and binding',all(utc(d['recorded_utc'])<=utc(request['issued_utc'])for d in (runnerroot,matroot,binding))and all(d['source_review_passed']is True and d['blocking_findings']==[]for d in (runnerroot,matroot)))
check('preflight refusal has zero full-pass reads and no preparation',outcome['error']=={'type':'ValueError','message':'exact selected input byte census'}and outcome['failure_observation']is None and all(type(outcome[k])is int and outcome[k]==0 for k in ('captured_input_count','captured_input_bytes','second_full_read_count','final_identity_check_count'))and all(outcome[k]is False for k in ('full_production_prepare_returned','fixed_outputs_complete','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete')))
nodes={n.name:ast.get_source_segment(source,n)for n in ast.parse(source).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
check('unchanged runner raises census before first pass and MAT call',"need(total==EXPECTED_BYTES,'exact selected input byte census')"in nodes['preflight']and nodes['main'].index('preflight(binding[\'input_refs\'])')<nodes['main'].index("with(ATTEMPT/'first-pass.jsonl')")<nodes['main'].index('full_prepare(materializer_source,binding,buffers)')and 'line 133, in preflight' in outcome['traceback'])
check('only four diagnostic outcome files exist',set(outcome['files'])=={'checked_input_refs','declared_input_refs','metadata_capture','source_arguments'}and {p.name for p in A.iterdir()}=={'checked-input-refs.json','declared-input-refs.json','metadata-capture.json','source-arguments.json','outcome.json'})
for value in outcome['files'].values():read(value['path'],value['sha256'])
check('empty checked map and exact7570 declared map retained',doc(A/'checked-input-refs.json')=={}and doc(A/'declared-input-refs.json')==binding['input_refs']and len(binding['input_refs'])==7570)
metadata=doc(A/'metadata-capture.json');sourceargs=doc(A/'source-arguments.json');bootstrap=[sourceargs['bootstrap_source_observation']]+metadata
check('six metadata reads and separate source bootstrap are distinguished from full-pass payload count',len(metadata)==6 and sourceargs['argv']==outcome['source_arguments']and sourceargs['source']==request['source']and all(row['completed']is True and row['error']is None and row['observed_sha256']==row['expected_sha256']==checked[row['path']]and type(row['bytes_observed'])is int and row['bytes_observed']==row['identity']['size']for row in bootstrap))
absent_paths=[E/(P+'boundary-bindings-v6'),A/'first-pass.jsonl',A/'second-pass.jsonl',A/'input-inventory.json']
absence=[]
for p in absent_paths:
 try:p.lstat()
 except FileNotFoundError:absence.append(str(p))
 else:raise AssertionError('unexpected output '+str(p))
check('fixed preparation outputs gate and full-pass journals absent',len(absence)==4)
issue=doc(L/'issue-tool-return.json');resource=doc(L/'resource-observation.json');issued=json.loads(issue['tool_result']['output'])
check('retained issuer exit zero binds request and historical resource metadata',issue['tool_result']['exit_code']==0 and issued['root_request']==ref(requestpath)and issued['command_request_path']==str(L/'command-request.json')and issued['resource']==resource and utc(resource['recorded_utc'])<=utc(request['issued_utc']))
check('retained admission resources exceeded unchanged source thresholds',min(resource['host_available_bytes'],resource['cgroup_available_bytes'])>=11*2**30 and resource['disk_free_bytes']>=4*2**30 and resource['compiler_admission']is False)

restoration=doc(H/'restoration.json');held=restoration['preserved_new_source'];restored=Path(restoration['restored_path']);historical=read(restored,'f339b4b5da80409383360928742a783b7c1c5010b04aa20a9f7f93c6cbfc2f9d');collision=read(held['path'],'580877dc857fad4731279903a903574911ef9464bcba49438c838f5859960ad5')
check('historical source and held colliding bytes authenticated',len(historical)==restoration['restored_bytes']==6075 and len(collision)==held['bytes']==8828 and restoration['restored_sha256']==sha(historical))
git_results=[]
def git(args):
 command=['git','-C',str(R),*args];r=subprocess.run(command,capture_output=True,check=False);assert r.returncode==0
 git_results.append({'argv':command,'exit_code':r.returncode,'stdout':r.stdout.decode(),'stderr':r.stderr.decode()});return r.stdout
commit=git(['rev-parse','2c937305^{commit}']).decode().strip();relative=str(restored.relative_to(R));oldgit=git(['show',commit+':'+relative])
check('read-only Git exact historical blob equals restored current source',re.fullmatch('[0-9a-f]{40}',commit)is not None and oldgit==historical and restoration['historical_git_commit']=='2c937305')
write(O/'git-restoration-evidence.json',{'schema':'promotion_capture_v7_independent_git_restoration_evidence_v1','resolved_historical_commit':commit,'path':relative,'historical_blob_sha256':sha(oldgit),'historical_blob_bytes':len(oldgit),'commands':git_results,'read_only_git':True,'proof_acceptance':False,'full_port_complete':False})
read(O/'git-restoration-evidence.json')
prior=doc(root['superseded_selection_root_review']['path'],root['superseded_selection_root_review']['sha256'])
check('retained historical mismatch is explicit and superseded',prior['checked_files'][str(restored)]==held['sha256']and binding['input_refs'][str(restored)]==sha(historical)and root['superseded_review_not_authority_for_new_admission']is True and root['superseded_selection_root_review']['sha256']=='e0de38303eef9f7a96276b7aac8c0812f2a43172f0e46cd99581b1c60d20b39f')
check('2753-byte source collision exactly explains root reported byte excess',len(collision)-len(historical)==2753 and restoration['observed_stat_bytes_after_overwrite']-restoration['failed_expected_stat_bytes']==2753 and restoration['failed_expected_stat_bytes']==1638318523)
restoretool=doc(H/'restoration-tool-return.json');failuretool=doc(H/'failure-review-tool-return.json','79cd7f9d8f22a1bd9d5681250b497ae6025b5eb10a2fe6e3063ab47c96aec599')
check('exact restoration receipt preserves source and record',restoretool['tool']=='exec_command'and restoretool['arguments']['workdir']==str(R)and restoretool['tool_result']['chunk_id']=='ba495c'and restoretool['tool_result']['exit_code']==0 and json.loads(restoretool['tool_result']['output'])==restoration)
check('exact root failure-review receipt binds disposition',failuretool['tool']=='exec_command'and failuretool['arguments']['workdir']==str(R)and failuretool['tool_result']['chunk_id']=='76f8ad'and failuretool['tool_result']['exit_code']==0 and json.loads(failuretool['tool_result']['output'])=={'disposition':str(rootpath),'sha256':checked[str(rootpath)],'checked_files':21,'actual_full_preparation_accepted':False,'full_port_complete':False})
check('failure chronology precedes restoration and disposition',utc(collection['recorded_utc'])<=utc(restoration['recorded_utc'])<=utc(root['recorded_utc']))

# Authorized current lstat census only: do not open, hash, or follow selected payloads.
census=doc(E/(P+'boundary-selection-v7-draft/leaf-size-metadata-final.json'),'20a25daef3056ebffb5a06f36ec9a727238ebe315efd06666a73128af8e858b6');assert set(census['leaves'])==set(binding['input_refs'])
observed={};started=datetime.datetime.now(datetime.timezone.utc).isoformat()
for p,row in sorted(census['leaves'].items()):
 assert p.startswith(str(R)+'/')or p.startswith('/workspace/.proof-native/')or p.startswith('/workspace/.proof-linux/')or p=='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
 s=Path(p).lstat();assert stat.S_ISREG(s.st_mode)and s.st_size==row['size'];observed[p]={'bytes':s.st_size,'regular_file':True}
total=sum(row['bytes']for row in observed.values());check('current7570 stat-only sizes match retained original census',len(observed)==7570 and total==census['total_stat_bytes']==1638318523)
stat_record={'schema':'promotion_capture_v7_independent_restored_stat_census_v1','started_utc':started,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'binding':request['binding'],'retained_census':ref(E/(P+'boundary-selection-v7-draft/leaf-size-metadata-final.json')),'entries':observed,'input_count':len(observed),'total_stat_bytes':total,'comparison':'Only regular-file type and byte size compared; historical inode/mtime/ctime/ancestor identity and current content SHA not asserted.','selected_payloads_opened':False,'selected_payload_hashes_reverified':False,'proof_acceptance':False,'full_port_complete':False}
write(O/'current-stat-census.json',stat_record);read(O/'current-stat-census.json');read(__file__)
result={'schema':'promotion_capture_v7_census_failure_independent_checks_v1','reviewer':'gen5_actual_peer_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checks':checks,'checks_passed':len(checks),'checked_files':checked,'failure_accountability_review_passed':True,'blocking_findings':[],'tool_session':39652,'tool_terminal_exit_code':1,'full_pass_payload_read_count':0,'retained_bootstrap_source_read_count':1,'retained_metadata_read_count':6,'stat_only_current_input_count':7570,'stat_only_current_total_bytes':total,'outputs_observed_absent':absence,'historical_git_commit':commit,'actual_prepare_called':False,'actual_full_preparation_accepted':False,'selected_payload_hashes_reverified':False,'current_process_absence_observed':False,'failed_runner_created_ordinary_proof_job':False,'gate_issued':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'limitations':['Failure transcript does not print the failed observed stat total; the root recorded total is arithmetically consistent with the authenticated2753-byte source collision, not independently re-observed at failure time.','Current census compares sizes only. This is not a complete payload hash, inode/ancestor identity or current process-absence audit.','The root claim of one overwritten path across two recent commits is not replayed as a whole-repository history audit. The named source restoration is compared byte-for-byte with exact historical Git.']}
write(O/'results.json',result)
print(json.dumps({'checks_passed':len(checks),'checked_files':len(checked),'failure_accountability_review_passed':True,'stat_count':7570,'stat_bytes':total,'actual_full_preparation_accepted':False,'full_port_complete':False}))
