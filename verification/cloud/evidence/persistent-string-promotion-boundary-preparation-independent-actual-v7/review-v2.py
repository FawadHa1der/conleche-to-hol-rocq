"""Read exact retained actual-capture metadata only. Never follow captured payload paths."""
import ast,collections,copy,datetime,hashlib,json,math,re,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';A=E/'persistent-string-promotion-boundary-preparation-v9';L=E/'persistent-string-promotion-boundary-preparation-root-launch-v9';D=E/'persistent-string-promotion-boundary-bindings-v7';H=E/'persistent-string-promotion-boundary-preparation-source-v8';S=E/'persistent-string-promotion-boundary-selection-v9-draft';O=Path(__file__).parent
counts=collections.Counter();checked={};observations={};cache={}
BIG={str(A/'input-inventory.json'):18683999,str(A/'first-pass.jsonl'):13510852,str(A/'second-pass.jsonl'):13510852,str(D/'preparation-result.json'):2679584}
def check(label,value,detail=''):
 if not value:raise AssertionError(label+': '+str(detail))
 counts[label]+=1
def strict(raw):
 def pairs(items):
  out={}
  for k,v in items:
   if k in out:raise ValueError('duplicate key '+k)
   out[k]=v
  return out
 def fail(v):raise ValueError('nonfinite '+v)
 def floating(v):
  f=float(v)
  if not math.isfinite(f):raise ValueError('nonfinite float')
  return f
 return json.loads(raw.decode(),object_pairs_hook=pairs,parse_constant=fail,parse_float=floating)
def canonical(v):return (json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def same(a,b):return canonical(a)==canonical(b)
def ident(s):return {k:getattr(s,'st_'+k)for k in ['mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns']}
def read(p,h=None):
 p=Path(p);rawpath=str(p)
 check('finite source or retained metadata domain',p.is_relative_to(C) and p.suffix in('.json','.jsonl','.py','.md'),p)
 if rawpath in cache:
  check('repeat expected digest',h is None or checked[rawpath]==h,p);return cache[rawpath]
 before=p.lstat();limit=32*2**20 if rawpath in BIG else 16*2**20
 check('bounded regular metadata before open',stat.S_ISREG(before.st_mode)and before.st_nlink==1 and before.st_size<=limit,p)
 if rawpath in BIG:check('exact authorized larger artifact size',before.st_size==BIG[rawpath],p)
 with p.open('rb')as f:
  import os
  check('retained metadata opened identity',ident(os.fstat(f.fileno()))==ident(before),p);raw=f.read(limit+1);check('retained metadata open stable',ident(os.fstat(f.fileno()))==ident(before),p)
 check('retained metadata final stable',len(raw)==before.st_size and ident(p.lstat())==ident(before),p)
 digest=hashlib.sha256(raw).hexdigest();check('retained metadata hash',h is None or digest==h,p);checked[rawpath]=digest;observations[rawpath]={'bytes':len(raw),'read_limit_bytes':limit,'identity':ident(before)};cache[rawpath]=raw;return raw
def doc(p,h=None):return strict(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def byref(d):
 check('closed source/metadata descriptor',type(d)is dict and set(d)=={'path','sha256'});return doc(d['path'],d['sha256'])
def utc(v):
 check('UTC text',type(v)is str);t=datetime.datetime.fromisoformat(v);check('UTC offset',t.utcoffset()==datetime.timedelta(0));return t
rootpath=C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json';root=doc(rootpath,'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1')
collection=doc(L/'tool-terminal-collection.json','ec8b06e87f5ef977888cbd9a9fed3e1bad962f7b61df2eedb481b27ecac8c2c4');outcome=doc(A/'outcome.json','da59e56b51a4073a0ad41b5f7c0fd5d472c1042977aafc064a272ab14517eb2d')
contract=doc(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json','c1ee8589d378819348a9ef8636e57e041a3674981dcb237ee54c0b80541fb231')
check('closed24 actual acceptance schema',set(root)==set(contract['exact_fields'])and len(root)==24 and root['schema']==contract['future_record_schema']and root['issuer']=='root'and contract['future_record_path']==str(rootpath))
for k in contract['required_true_fields']:check('root true attestation',root[k]is True,k)
for k in contract['required_false_fields']:check('root false authority',root[k]is False,k)
check('root typed observed count/session',type(root['actual_tool_session'])is int and root['actual_tool_session']==15924 and type(root['actual_tool_terminal_exit_code'])is int and root['actual_tool_terminal_exit_code']==0 and all(type(root[k])is int for k in ['input_count','input_bytes_per_pass','complete_input_count_with_history']))
check('root exact13200/13201/1930776005',root['input_count']==13200 and root['complete_input_count_with_history']==13201 and root['input_bytes_per_pass']==1930776005)
# Enumerate all29 permitted root metadata paths independently, not arbitrary nested input maps.
expected={E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py',D/'post-disposition-history.json',D/'preparation-result.json',E/'persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py',E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json',S/'boundary-bindings.draft.json',S/'history-selection.json',C/'persistent-string-promotion-boundary-builder-root-source-review-v7.json',C/'persistent-string-promotion-boundary-preparation-root-disposition-v9.json',C/'persistent-string-promotion-boundary-preparation-root-source-review-v8.json'}
expected|={L/n for n in ['command-request.json','start.json','tool-terminal-collection.json','poll-001.json','poll-002.json','poll-003.json','poll-004.json']}
expected|={H/n for n in ['acceptance/confirm-preparation.candidate.py','command-template.json','prepare.py','terminal-collection-contract.json']}
expected|={A/n for n in ['checked-input-refs.json','declared-input-refs.json','first-pass.jsonl','second-pass.jsonl','input-inventory.json','metadata-capture.json','outcome.json','source-arguments.json']}
check('exact closed29 root retained metadata pins',len(expected)==29 and set(root['checked_files'])=={str(p)for p in expected})
for p in sorted(expected):read(p,root['checked_files'][str(p)])
sourcepeer=doc(C/'persistent-string-promotion-boundary-preparation-independent-source-review-v8.json','098b984950d6c350d9b957e29896b91341dc459e3fa3594cc703a09e156c2b18')
requestpath=C/'persistent-string-promotion-boundary-preparation-root-disposition-v9.json';request=doc(requestpath);runnerroot=byref(request['runner_root_source_review']);matroot=byref(request['materializer_root_source_review']);binding=byref(request['binding']);template=doc(H/'command-template.json');terminal=doc(H/'terminal-collection-contract.json');requesttemplate=doc(H/'root-request-template.json','22582f8a5761517bae31e62081c6a31361ad881e68f15530b372d066ef3a608c')
expected_request=copy.deepcopy(requesttemplate);expected_request['issued_utc']=request['issued_utc'];expected_request['runner_root_source_review']=request['runner_root_source_review'];check('request only reviewed late fields filled',same(expected_request,request))
check('source peer exact captured source',sourcepeer['source_review_passed']is True and sourcepeer['blocking_findings']==[] and sourcepeer['source']==request['source']==ref(H/'prepare.py'))
for review in [runnerroot,matroot]:check('root source authority',review['issuer']=='root'and review['source_review_passed']is True and review['blocking_findings']==[] and review['proof_acceptance']is False and review['full_port_complete']is False)
for descriptor in [request['source'],request['materializer'],request['materializer_root_source_review']]:check('runner root exact source join',runnerroot['checked_files'].get(descriptor['path'])==descriptor['sha256'])
check('materializer root source join',matroot['checked_files'].get(request['materializer']['path'])==request['materializer']['sha256'])
argv=copy.deepcopy(template['argv']);check('reviewed command nine args',len(argv)==9 and argv[8]is None and argv[5:8]==[str(H/'prepare.py'),checked[str(H/'prepare.py')],checked[str(H/'prepare.py')]]);argv[8]=checked[str(requestpath)]
check('exact actual capture collection schema',collection['schema']=='persistent_string_promotion_boundary_preparation_actual_tool_terminal_collection_v1')
post=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py';postsource=read(post).decode();names=set('require canon same strict_json integer utc no_acceptance validate_collection'.split());nodes=[n for n in ast.parse(postsource).body if isinstance(n,ast.FunctionDef)and n.name in names];check('exact selected pure terminal validator',set(n.name for n in nodes)==names)
ns={'ROOT':str(R),'json':json,'math':math,'datetime':datetime,'shlex':shlex};exec(compile(ast.Module(body=nodes,type_ignores=[]),str(post),'exec'),ns);adapted=dict(collection);adapted['schema']='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1';ns['validate_collection'](adapted,argv,outcome);check('full11 exact timed terminal validator passed',True)
check('closed capture full11 and exact4 polls',set(collection)==set(terminal['collection_fields'])and len(collection)==11 and len(collection['collections'])==4 and type(collection['session_id'])is int and collection['session_id']==15924)
check('exact saved actual start',same(collection['start'],doc(L/'start.json')))
for i,poll in enumerate(collection['collections'],1):check('exact saved actual poll',same(poll,doc(L/('poll-%03d.json'%i)))and set(poll)==set(terminal['poll_fields']),i)
check('command-request exact dispatch',same(doc(L/'command-request.json')['arguments'],collection['start']['arguments']))
terminal_result=collection['collections'][-1]['tool_result'];check('actual terminal1833f7 exit0',terminal_result['chunk_id']=='1833f7'and type(terminal_result['exit_code'])is int and terminal_result['exit_code']==0)
chunks=[collection['start']['tool_result']['chunk_id']]+[p['tool_result']['chunk_id']for p in collection['collections']]
rawstdout=collection['start']['tool_result']['output']+''.join(p['tool_result']['output']for p in collection['collections']);check('stdout exact persisted outcome bytes',rawstdout.encode()==read(A/'outcome.json'))
check('closed actual outcome and file keys',set(outcome)==set(terminal['successful_outcome_fields'])and set(outcome['files'])==set(terminal['successful_file_keys']))
for k in ['error','traceback','failure_observation']:check('no capture error',outcome[k]is None,k)
for k in ['full_production_prepare_returned','fixed_outputs_complete']:check('completed full preparation',outcome[k]is True,k)
for k in ['gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete']:check('actual outcome false authority',outcome[k]is False,k)
for k in ['captured_input_count','second_full_read_count','final_identity_check_count']:check('actual complete13200 census',type(outcome[k])is int and outcome[k]==13200,k)
check('actual complete byte census',type(outcome['captured_input_bytes'])is int and outcome['captured_input_bytes']==1930776005)
check('actual source argv and request binding',same(outcome['source_arguments'],[argv[5],argv[7],argv[8]])and outcome['root_request']==ref(requestpath))
for d in outcome['files'].values():read(d['path'],d['sha256'])
check('root terminal/result/history links',root['tool_terminal_collection']==ref(L/'tool-terminal-collection.json')and root['preparation_result']==outcome['files']['preparation_result']and root['history']==outcome['files']['history'])
pins=binding['input_refs'];declared=doc(A/'declared-input-refs.json');captured=doc(A/'checked-input-refs.json');inventory=doc(A/'input-inventory.json')
check('exact full input hash map metadata',type(pins)is dict and len(pins)==13200 and same(pins,declared)and same(pins,captured)and set(inventory)==set(pins))
check('same persisted declared and checked bytes',read(A/'declared-input-refs.json')==read(A/'checked-input-refs.json'))
IDENTITY=set('mode uid gid dev ino nlink size mtime_ns ctime_ns'.split());ANCESTOR={'mode','dev','ino','nlink'};ROW={'path','expected_sha256','identity','ancestors','observed_sha256','bytes_observed','completed','error'}
def canonical_descriptor(p,h):
 check('canonical declared metadata path',type(p)is str and p.startswith('/')and str(Path(p))==p and '\x00'not in p and '\\'not in p and all(v not in ('','.','..','.env')and not v.endswith('.env')for v in p[1:].split('/')),p)
 check('primitive declared SHA256',type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,p)
def inventory_row(p,row,h):
 canonical_descriptor(p,h);check('inventory exact row fields',type(row)is dict and set(row)=={'path','expected_sha256','identity','ancestors'},p);check('inventory same path/digest',row['path']==p and row['expected_sha256']==h,p)
 identity=row['identity'];check('inventory primitive identity',type(identity)is dict and set(identity)==IDENTITY and all(type(v)is int for v in identity.values()),p);check('inventory regular single-link bounded leaf',stat.S_ISREG(identity['mode'])and identity['nlink']==1 and 0<=identity['size']<=256*2**20,p)
 ancestors=row['ancestors'];check('complete retained ancestor names',type(ancestors)is dict and set(ancestors)=={str(x)for x in Path(p).parents},p)
 for name,entry in ancestors.items():check('primitive retained directory identity',type(entry)is dict and set(entry)==ANCESTOR and all(type(v)is int for v in entry.values())and stat.S_ISDIR(entry['mode'])and entry['nlink']>=1,name)
 return identity['size']
total=0
for p,row in inventory.items():total+=inventory_row(p,row,pins[p])
check('inventory exact total under2GiB',total==1930776005 and total<=2*2**30)
journals={}
for name in ['first-pass.jsonl','second-pass.jsonl']:
 raw=read(A/name);check('journal newline framing',raw.endswith(b'\n'));rows=raw.splitlines();check('journal exact13200 rows',len(rows)==13200,name);total=0
 for path,line in zip(sorted(pins),rows):
  row=strict(line);check('journal closed completed row',type(row)is dict and set(row)==ROW and row['completed']is True and row['error']is None,path);check('journal sorted exact path and hashes',row['path']==path and row['observed_sha256']==row['expected_sha256']==pins[path],path)
  check('journal typed byte size',type(row['bytes_observed'])is int and row['bytes_observed']==inventory[path]['identity']['size'],path);check('journal exact leaf and ancestor identity',same(row['identity'],inventory[path]['identity'])and same(row['ancestors'],inventory[path]['ancestors']),path);total+=row['bytes_observed']
 check('journal exact complete byte total',total==1930776005,name);journals[name]={'rows':len(rows),'bytes_observed':total,'retained_file_bytes':len(raw),'sha256':checked[str(A/name)]}
check('both journal retained bytes identical',read(A/'first-pass.jsonl')==read(A/'second-pass.jsonl'))
prepared=doc(D/'preparation-result.json');history=doc(D/'post-disposition-history.json');selected=doc(S/'history-selection.json')
check('closed14 prepared schema',set(prepared)==set('schema history history_ref complete_input_refs leaders required_absent_pids latest_history_utc post_disposition_sessions archive_representation physical_identity_or_current_absence_observed gate_issued compiler_launch_authorized proof_acceptance full_port_complete'.split())and prepared['schema']=='persistent_string_promotion_v8_boundary_preparation_v1')
check('prepared history exact retained raw and descriptor',same(prepared['history'],history)and read(D/'post-disposition-history.json')==canonical(history)and prepared['history_ref']==ref(D/'post-disposition-history.json'))
check('complete13201 map adds only exact history',type(prepared['complete_input_refs'])is dict and same(prepared['complete_input_refs'],{**pins,str(D/'post-disposition-history.json'):checked[str(D/'post-disposition-history.json')]}))
check('closed V12 history schema',set(history)==set('schema issuer recorded_utc root_disposition jobs all_jobs_since_disposition_listed all_command_receipts_listed all_known_control_pids proof_acceptance full_port_complete'.split())and history['schema']=='persistent_string_promotion_post_disposition_history_v12'and history['issuer']=='root')
check('history same selected11jobs controls root timestamp',same(history['jobs'],binding['post_disposition_jobs'])and same(history['all_known_control_pids'],binding['all_known_control_pids'])and history['root_disposition']==binding['auditor_bundle']['root_disposition']and history['recorded_utc']==binding['recorded_utc']and len(history['jobs'])==11)
sessions=sorted({j['session_id']for j in history['jobs']if j['session_id']is not None});check('ten actual positive sessions and one null',sessions==[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]and sum(j['session_id']is None for j in history['jobs'])==1 and same(prepared['post_disposition_sessions'],sessions))
check('exact585 leaders59control vector',same(prepared['leaders'],selected['leaders'])and len(prepared['leaders'])==585 and same(prepared['required_absent_pids'],selected['control_pids'])and prepared['required_absent_pids']==sorted(binding['all_known_control_pids'])and len(prepared['required_absent_pids'])==59)
check('latest history and exact prepared archive projection',prepared['latest_history_utc']==history['recorded_utc'] and same(prepared['archive_representation'],{**binding['archive_representation'],'archive_decoded':False,'proof_acceptance':False,'full_port_complete':False}))
for k in ['all_jobs_since_disposition_listed','all_command_receipts_listed']:check('history completeness flags retained',history[k]is True,k)
for k in ['physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete']:check('preparation false authority',prepared[k]is False,k)
for k in ['proof_acceptance','full_port_complete']:check('history false authority',history[k]is False,k)
sourceargs=doc(A/'source-arguments.json');metadata=doc(A/'metadata-capture.json');check('source arguments exact',same(sourceargs['argv'],outcome['source_arguments'])and sourceargs['source']==request['source']and sourceargs['proof_acceptance']is False and sourceargs['full_port_complete']is False)
expected_meta=[request['source'],ref(requestpath),request['runner_root_source_review'],request['materializer_root_source_review'],request['binding'],request['materializer']]
check('exact six bootstrap metadata observations',len(metadata)==6 and [r['path']for r in metadata]==[v['path']for v in expected_meta])
for row,d in zip(metadata,expected_meta):
 check('bootstrap retained complete row',set(row)==ROW and row['completed']is True and row['error']is None and row['expected_sha256']==row['observed_sha256']==d['sha256']and type(row['bytes_observed'])is int and row['bytes_observed']==len(read(d['path'],d['sha256'])),d['path'])
 inventory_row(row['path'],{k:row[k]for k in ['path','expected_sha256','identity','ancestors']},d['sha256']);check('bootstrap observed byte size',row['bytes_observed']==row['identity']['size'])
boot=sourceargs['bootstrap_source_observation'];check('initial source bootstrap exact leaf',set(boot)==ROW and boot['path']==request['source']['path']and boot['expected_sha256']==boot['observed_sha256']==request['source']['sha256']and boot['completed']is True and boot['error']is None and type(boot['bytes_observed'])is int and boot['bytes_observed']==len(read(H/'prepare.py'))and same(boot['identity'],metadata[0]['identity']))
# Bootstrap ancestor link counts may legitimately change when the owned attempt directory is created; no equality to later ancestors is invented.
check('capture request/provenance/terminal chronology',max(utc(x['recorded_utc'])for x in [binding,runnerroot,matroot])<=utc(request['issued_utc'])<=utc(outcome['started_utc'])<=utc(outcome['finished_utc'])<=utc(collection['recorded_utc'])<=utc(root['recorded_utc']))
acceptcall=doc(L/'acceptance-tool-return.json');check('root acceptance exact retained session/terminal',acceptcall['start']['result']['session_id']==63105 and acceptcall['terminal']['arguments']['session_id']==63105 and acceptcall['terminal']['result']['chunk_id']=='2bf11c'and type(acceptcall['terminal']['result']['exit_code'])is int and acceptcall['terminal']['result']['exit_code']==0)
acceptout=strict(acceptcall['terminal']['result']['output'].encode());check('root acceptance tool exact output hash/count',acceptout['path']==str(rootpath)and acceptout['sha256']==checked[str(rootpath)]and acceptout['checked_files']==29 and acceptout['input_count']==13200 and acceptout['input_bytes_per_pass']==1930776005 and acceptout['prepared_result']==root['preparation_result']and acceptout['history']==root['history'])
check('acceptance exact candidate command',shlex.split(acceptcall['start']['arguments']['cmd'])==['PYTHONDONTWRITEBYTECODE=1','python3','verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v8/acceptance/confirm-preparation.candidate.py']and acceptcall['start']['arguments']['workdir']==str(R))
issue=doc(L/'issue-tool-return.json');resource=doc(L/'resource-observation.json');quiescence=doc(L/'writer-quiescence.json');issueout=strict(issue['result']['output'].encode());check('root issuer recorded output links',issue['result']['exit_code']==0 and issueout['root_request']==ref(requestpath)and same(issueout['resource'],resource))
check('retained resource constraints',all(type(resource[k])is int for k in ['cgroup_available_bytes','cgroup_current_bytes','cgroup_limit_bytes','host_available_bytes','disk_free_bytes'])and resource['cgroup_available_bytes']==resource['cgroup_limit_bytes']-resource['cgroup_current_bytes']and min(resource['host_available_bytes'],resource['cgroup_available_bytes'])>=11*2**30 and resource['disk_free_bytes']>=4*2**30)
check('retained quiescence narrow scope',quiescence['issuer']=='root'and quiescence['last_ordinary_proof_audit_or_archive_session']==46293 and quiescence['physical_process_scan_performed']is False and quiescence['root_control_file_writes_only_during_capture']is True)
check('retained resource/quiescence chronology',utc(quiescence['recorded_utc'])<=utc(resource['recorded_utc'])<=utc(request['issued_utc']))
for k in ['gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete']:check('quiescence false authority',quiescence[k]is False,k)
read(__file__)
result={'schema':'persistent_string_promotion_capture_v9_independent_actual_metadata_checks_v1','check_count':sum(counts.values()),'check_categories':dict(counts),'checked_files':checked,'metadata_read_observations':observations,'actual_capture_metadata_review_passed':True,'blocking_findings':[],'root_acceptance':ref(rootpath),'actual_capture_session':15924,'actual_terminal_chunk':'1833f7','actual_terminal_exit_code':0,'actual_complete_tool_chunks':chunks,'actual_input_count':13200,'actual_input_bytes_per_pass':1930776005,'actual_complete_input_count_with_history':13201,'journals':journals,'actual_preparation_result':ref(D/'preparation-result.json'),'actual_history':ref(D/'post-disposition-history.json'),'jobs':11,'leaders':585,'control_pids':59,'positive_sessions':sessions,'scope':'Independent retained metadata authentication, complete timed terminal validation, all inventory and both journal rows, exact preparation/history and source/request joins. No physical13200 input contents or stat identities reread; no production entrypoint invoked.32MiB limit applies only four explicitly named existing capture metadata artifacts; other reads16MiB.','physical_input_reread_or_stat_performed':False,'actual_prepare_or_capture_executed_by_reviewer':False,'current_process_absence_observed':False,'independent_actual_boundary_review_accepted':False,'gate_issued':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'results.json').open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'status':'passed','checks':result['check_count'],'retained_metadata_files':len(checked),'result_sha256':hashlib.sha256((O/'results.json').read_bytes()).hexdigest(),'actual_input_count':13200,'actual_input_bytes_per_pass':1930776005,'physical_input_reread_or_stat_performed':False,'full_port_complete':False},sort_keys=True))
