"""Finite independent source checks and explicitly fictional provenance tests."""
import ast,builtins,copy,datetime,hashlib,io,json,math,shlex,stat,types
from pathlib import Path
HERE=Path(__file__).parent; SOURCE=HERE.parent/'validate_failure.draft01.py'; E=HERE.parent.parent
BASE=E/'persistent-string-promotion-v13-initial-capture-failure-metadata-source-v1/validate_failure.draft03.py'
ADAPTER=E/'persistent-string-promotion-boundary-preparation-v11-collection-adapter-v1/recollect.draft01.py'
INPUTS=HERE.parent/'INPUTS.json'
raw=SOURCE.read_bytes(); historical=BASE.read_bytes(); adapter=ADAPTER.read_bytes(); inputs_raw=INPUTS.read_bytes()
checks=[]; rejected=[]; guard_attempts=[]
def sha(raw):return hashlib.sha256(raw).hexdigest()
def check(v,label):
 if not v:raise AssertionError(label)
 checks.append(label)
def reject(fn,label):
 try:fn()
 except (ValueError,TypeError,KeyError,UnicodeError):rejected.append(label);checks.append(label)
 else:raise AssertionError('unexpected acceptance: '+label)
def forbid(*args,**kwargs):guard_attempts.append('forbidden capability');raise AssertionError('forbidden capability')
def functions(raw):
 tree=ast.parse(raw);return tree,{n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
tree,defs=functions(raw); _,olddefs=functions(historical);_,adapterdefs=functions(adapter)
def segment(raw,node):return ast.get_source_segment(raw.decode(),node)
check(sha(raw)=='bcf49db17956143b672eda352d2d815aaaa9349f9c944989bad22ec96b1296ee'and len(raw)==24701,'selected candidate exact SHA and size')
check(sha(historical)=='4c449c03102a5d74ded4f2a7425dfe36f120fef8b5ada5e772b3acf1857eb0ac','historical baseline exact SHA')
check(sha(adapter)=='689a59a9e6bd0939ad24c0c7e1980f0fa22cb433022d7e6bc148963626348547','reviewed adapter source exact SHA')
check(sha(inputs_raw)=='6c76d3700cf6acf532f0cc8b236a52a8c54fb600194406d79f05b80964bbd54d'and len(inputs_raw)==11066,'fixed INPUTS exact SHA and length')
unchanged=['need','sha','canonical','strict','integer','utc','no_authority','descriptor','check_identity','check_ancestors','check_observed','failure_collection_helper','validate_metadata']
for name in unchanged:check(segment(raw,defs[name])==segment(historical,olddefs[name]),'historical function bytes conserved: '+name)
for name in ['identity','read_fixed']:check(segment(raw,defs[name])==segment(adapter,adapterdefs[name]),'reviewed adapter function bytes copied: '+name)
check(set(defs)-set(olddefs)=={'identity','read_fixed','validate_recollection'},'only three intended new functions')
check({n for n in olddefs if segment(historical,olddefs[n])!=segment(raw,defs[n])}=={'validate_documents','main'},'only two historical function bodies changed')
config=json.loads(inputs_raw); refs=config['refs'];paths=[v['path']for v in refs.values()]
check(len(refs)==len(set(paths))==34,'fixed34 distinct metadata refs')
check(sum(r['bytes']for r in refs.values())==41697320,'fixed aggregate metadata bytes41697320')
check(all(type(r['bytes'])is int and 0<=r['bytes']<=16*2**20 for r in refs.values()),'every fixed metadata leaf within16MiB')
check(sum(r['bytes']for r in refs.values())<=128*2**20,'fixed aggregate below128MiB')
check(all(set(r)=={'path','sha256','bytes'}and type(r['sha256'])is str and len(r['sha256'])==64 and all(c in '0123456789abcdef'for c in r['sha256'])for r in refs.values()),'closed exact fixed descriptors')
check(all(p.startswith('/workspace/conleche-to-hol-rocq/verification/cloud/')and str(Path(p))==p and '\\'not in p and all(x not in ('.','..','.env')and not x.endswith('.env')for x in Path(p).parts)for p in paths),'canonical cloud metadata-only path set')
check(config['future_root_failure_record']not in paths and str(SOURCE)not in paths and str(INPUTS)not in paths,'future disposition and self/config outside metadata refs')
check(config['expected_session']==85836 and config['expected_exit_code']==1 and config['expected_input_count']==15721 and config['expected_input_bytes']==1879160269,'fixed actual failure census contract')
check(config['expected_error']=={'type':'KeyError','message':"'source_root'"}and config['previous_missing_dependency']['sha256']=='f8f4e89bf5feb503fe58c9a2230005dd04c4bda571a1d1df9a4f1747bd7f1f3c','current failure distinct from historical missing dependency')
main=segment(raw,defs['main']);doc=segment(raw,defs['validate_documents']);helper=segment(raw,defs['failure_collection_helper']);recollection=segment(raw,defs['validate_recollection'])
check(".lstat("not in main and "read_fixed(ref['path'],ref['sha256'],ref['bytes'])"in main,'main only finite pinned reader; no output absence probes')
check("'output_absence_checked':False"in main and "with p.open('xb')"in main,'root output records no absence check and writes exclusively')
check("'output_absence_checked':False"in doc and "'current_physical_identity_accepted':False"in doc and "'physical_payload_reread_performed':False"in doc,'failure facts cannot claim current physical acceptance')
check("len(collection['collections'])==2"in doc and "collection['collections']==[docs['poll1'],poll]"in doc,'two ordered actual polls remain mandatory')
check("result['exit_code'] == 0"in helper and "result['exit_code'] == 1"in helper and "text.count(needle)==1"in helper,'exact historical helper with one terminal success-to-failure predicate')
check("line 2196, in v13_generation7_template_argv"in doc and "line 2299, in v13_generation7_collected_pair"in doc and "line 610, in prepare"in doc,'specific G7/MAT failure locations retained')
check("get(config['previous_missing_dependency']['path'])==config['previous_missing_dependency']['sha256']"in doc and "get(refs['error_source']['path'])==refs['error_source']['sha256']"in doc,'prior freeze and current failing source selected-presence checks')
check("utc(outcome['finished_utc'])<=utc(poll['recorded_utc'])<=utc(collection['recorded_utc'])"in doc,'strict failure chronology unchanged')
allowed=['need','sha','canonical','strict','integer','utc','no_authority','descriptor','check_identity','check_ancestors','check_observed','validate_recollection']
extracted=ast.Module(body=[defs[n]for n in allowed],type_ignores=[])
check(not any(isinstance(n,ast.Attribute)and n.attr in {'now','utcnow','open','read_bytes','stat','lstat','resolve'}for n in ast.walk(extracted)),'extracted functions have no clock or physical IO calls')
check(not any(isinstance(n,ast.Name)and n.id in {'validate_documents','validate_metadata','read_fixed','main','failure_collection_helper'}for n in ast.walk(extracted)),'extracted functions do not call actual validators or reader')
class FictionalDateTime(datetime.datetime):
 now=classmethod(forbid);utcnow=classmethod(forbid)
ns={'ROOT':'/workspace/conleche-to-hol-rocq','json':json,'math':math,'hashlib':hashlib,'datetime':types.SimpleNamespace(datetime=FictionalDateTime,timedelta=datetime.timedelta),'shlex':shlex,'Path':Path,'stat':stat,'IDENTITY':set('mode uid gid dev ino nlink size mtime_ns ctime_ns'.split())}
for name in ['validate_documents','validate_metadata','read_fixed','main','failure_collection_helper']:ns[name]=forbid
exec(compile(extracted,str(SOURCE)+':fictional-pure-extraction','exec'),ns)
roles=['original_collection','original_poll1','original_poll','start','outcome','poll1','poll','collection','recollection_provenance','recollection_source','terminal_contract']
fictional_refs={r:{'path':'/fictional-unissued/'+r+'.json','sha256':sha(('fictional '+r).encode()),'bytes':100+i}for i,r in enumerate(roles)}
fictional_config={'refs':fictional_refs}
oldtime='2001-02-03 04:05:06 UTC';newtimes=['2001-02-03T04:05:07+00:00','2001-02-03T04:05:08+00:00','2001-02-03T04:05:09+00:00']
p1={'tool':'fictional_tool','arguments':{'session_id':85836,'fictional':True},'tool_result':{'chunk_id':'29201f','output':'fictional unissued interim'},'recorded_utc':oldtime}
p2={'tool':'fictional_tool','arguments':{'session_id':85836,'fictional':True},'tool_result':{'chunk_id':'f02e9f','exit_code':1,'output':'fictional unissued failure'},'recorded_utc':oldtime}
old={'schema':'fictional_full11','recorded_utc':oldtime,'session_id':85836,'tool':p2['tool'],'arguments':p2['arguments'],'tool_result':p2['tool_result'],'start':{'fictional':True},'collections':[p1,p2],'direct_tool_terminal_collected':True,'proof_acceptance':False,'full_port_complete':False}
n1=copy.deepcopy(p1);n1['recorded_utc']=newtimes[0];n2=copy.deepcopy(p2);n2['recorded_utc']=newtimes[1];new=copy.deepcopy(old);new['collections']=[n1,n2];new['recorded_utc']=newtimes[2]
false_provenance=['new_timestamps_are_original_call_return_instants','original_clock_precision_recovered_or_inferred','original_bytes_modified','tool_invocation_repeated','execution_authorization','proof_acceptance','full_port_complete','actual_full_preparation_accepted']
def output_map(roles):return {fictional_refs[r]['path']:{k:fictional_refs[r][k]for k in ['sha256','bytes']}for r in roles}
original_roles=[('collection','original_collection'),('poll1','original_poll1'),('poll2','original_poll'),('start','start'),('outcome','outcome')]
prov={'schema':'promotion_v13_retry_failure_retained_return_recollection_v1','event_kind':'fresh root recording of already retained actual returns','original_inputs':{r:fictional_refs[t]for r,t in original_roles},'original_recorded_utc':{'poll1':oldtime,'poll2':oldtime,'collection':oldtime},'new_wrapper_recorded_utc':dict(zip(['poll1','poll2','collection'],newtimes)),'original_actual_arguments_results_session_order_conserved':True,'actual_session':85836,'actual_terminal_chunk':'f02e9f','actual_terminal_exit_code':1,'new_wrapper_files':output_map(['poll1','poll','collection']),**{k:False for k in false_provenance}}
preservation_false=['execution_authorization','proof_acceptance','full_port_complete','failure_metadata_accepted','actual_full_preparation_accepted','current_process_absence_observed']
preserved={'issuer':'root','actual_session':85836,'actual_exit_code':1,'original_clock_form_collection_wrappers_preserved':True,'exact_stdout_matches_persisted_failure_outcome':True,'artifacts':output_map([r for _,r in original_roles]),**{k:False for k in preservation_false}}
root={'issuer':'root','source_review_passed':True,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False,'checked_files':{fictional_refs[r]['path']:fictional_refs[r]['sha256']for r in ['recollection_source','terminal_contract']},'strict_failure_chronology_and_parser_unchanged':True,'timestamps_are_new_construction_events_not_original_call_return_instants':True,'actual_failure_metadata_accepted':False,'actual_full_preparation_accepted':False,'recorded_utc':'2001-02-03T04:05:05+00:00'}
emitted={'fresh_retained_wrappers':output_map(['poll1','poll','collection','recollection_provenance']),'actual_original_session':85836,'actual_original_terminal_exit_code':1,**{k:False for k in ['actual_full_preparation_accepted','execution_authorization','proof_acceptance','full_port_complete','tool_invocation_repeated']}}
argv=['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B',fictional_refs['recollection_source']['path'],'--source-sha256',fictional_refs['recollection_source']['sha256']]
receipt={'tool':'exec_command','arguments':{'cmd':shlex.join(argv),'workdir':'/workspace/conleche-to-hol-rocq','yield_time_ms':1000,'max_output_tokens':3000},'result':{'exit_code':0,'chunk_id':'232f6f','output':json.dumps(emitted)}}
fictional_docs={'original_collection':old,'collection':new,'original_poll1':p1,'original_poll':p2,'poll1':n1,'poll':n2,'recollection_provenance':prov,'outcome':{'finished_utc':'2001-02-03T04:05:06.500000+00:00'},'preservation_inventory':preserved,'recollection_root':root,'recollection_receipt':receipt}
def mutated(path,value):
 c,d=copy.deepcopy((fictional_config,fictional_docs));target=d
 for key in path[:-1]:target=target[key]
 target[path[-1]]=value
 return lambda:ns['validate_recollection'](c,d)
before=copy.deepcopy((fictional_config,fictional_docs)); oldopen=builtins.open;oldio=io.open
try:
 builtins.open=forbid;io.open=forbid
 check(ns['validate_recollection'](fictional_config,fictional_docs)is None,'fictional complete recollection provenance accepted')
 check((fictional_config,fictional_docs)==before,'fictional provenance validation is nonmutating')
 for k in false_provenance:reject(mutated(['recollection_provenance',k],True),'reject provenance authority or precision claim '+k)
 for k in preservation_false:reject(mutated(['preservation_inventory',k],True),'reject preservation authority '+k)
 mutations=[(['recollection_provenance','schema'],'wrong'),(['recollection_provenance','event_kind'],'original receipt timestamp'),(['recollection_provenance','original_actual_arguments_results_session_order_conserved'],False),(['recollection_provenance','actual_session'],True),(['recollection_provenance','actual_terminal_exit_code'],True),(['recollection_provenance','actual_terminal_chunk'],'foreign'),(['recollection_provenance','original_inputs'],{}),(['recollection_provenance','original_recorded_utc'],{}),(['recollection_provenance','new_wrapper_recorded_utc'],{}),(['recollection_provenance','new_wrapper_files'],{}),(['original_poll1','tool'],'changed'),(['poll','tool_result','output'],'changed'),(['collection','start'],{'changed':True}),(['collection','proof_acceptance'],True),(['preservation_inventory','issuer'],'peer'),(['preservation_inventory','actual_exit_code'],True),(['preservation_inventory','artifacts'],{}),(['recollection_root','issuer'],'peer'),(['recollection_root','source_review_passed'],False),(['recollection_root','blocking_findings'],['blocked']),(['recollection_root','checked_files'],{}),(['recollection_root','strict_failure_chronology_and_parser_unchanged'],False),(['recollection_root','timestamps_are_new_construction_events_not_original_call_return_instants'],False),(['recollection_root','actual_failure_metadata_accepted'],True),(['recollection_root','proof_acceptance'],True),(['recollection_root','recorded_utc'],'2001-02-04T00:00:00+00:00'),(['outcome','finished_utc'],'2001-02-04T00:00:00+00:00'),(['recollection_receipt','tool'],'wrong'),(['recollection_receipt','arguments','cmd'],'wrong'),(['recollection_receipt','arguments','yield_time_ms'],1001),(['recollection_receipt','result','exit_code'],True),(['recollection_receipt','result','chunk_id'],'foreign'),(['recollection_receipt','result','output'],'{"x":1,"x":2}')]
 for path,value in mutations:reject(mutated(path,value),'fictional mutation rejected: '+'.'.join(path))
 for key in ['actual_full_preparation_accepted','execution_authorization','proof_acceptance','full_port_complete','tool_invocation_repeated']:
  e=copy.deepcopy(emitted);e[key]=True;reject(mutated(['recollection_receipt','result','output'],json.dumps(e)),'reject actual receipt stdout authority '+key)
 for key,value in [('actual_original_session',True),('actual_original_terminal_exit_code',True),('fresh_retained_wrappers',{})]:
  e=copy.deepcopy(emitted);e[key]=value;reject(mutated(['recollection_receipt','result','output'],json.dumps(e)),'reject actual receipt stdout identity/map '+key)
 c,d=copy.deepcopy((fictional_config,fictional_docs));d['recollection_receipt']['result']['session_id']=1;reject(lambda:ns['validate_recollection'](c,d),'reject asynchronous adapter receipt')
 c,d=copy.deepcopy((fictional_config,fictional_docs));d['collection']['collections'].reverse();reject(lambda:ns['validate_recollection'](c,d),'reject reversed fresh polls')
 for value in [True,-1,0.5,'1']:reject(lambda v=value:ns['integer'](v),'exact integer rejects '+repr(value))
 for value in [b'{"a":1,"a":2}',b'NaN',b'1e999']:reject(lambda v=value:ns['strict'](v),'strict rejects '+repr(value))
 for value in ['2001-02-03 04:05:06 UTC','2001-02-03T04:05:06','2001-02-03T04:05:06+01:00']:reject(lambda v=value:ns['utc'](v),'strict UTC rejects '+value)
finally:builtins.open=oldopen;io.open=oldio
check(guard_attempts==[],'no attempted actual validation, reader, IO or clock capability')
report={'schema':'independent_retry_failure_verifier_source_review_v1','source':{'path':str(SOURCE),'sha256':sha(raw),'bytes':len(raw)},'inputs_contract':{'path':str(INPUTS),'sha256':sha(inputs_raw),'bytes':len(inputs_raw),'metadata_paths':34,'metadata_bytes':41697320,'max_metadata_leaf_bytes':max(r['bytes']for r in refs.values())},'result':'pass within source-only and fictional-helper scope','check_count':len(checks),'semantic_rejection_count':len(rejected),'checks':checks,'rejected_cases':rejected,'conserved_historical_functions':unchanged,'copied_reviewed_adapter_functions':['identity','read_fixed'],'changed_historical_functions':['validate_documents','main'],'fictional_tests_only':True,'fictional_provenance_positive_cases':1,'actual_validate_documents_called':False,'actual_validate_metadata_called':False,'actual_read_fixed_called':False,'actual_main_called':False,'actual_selected_metadata_or_payload_read':False,'actual_output_absence_checked':False,'forbidden_call_attempts':guard_attempts,'source_citations':{n:{'line':defs[n].lineno,'end_line':defs[n].end_lineno,'sha256':sha(segment(raw,defs[n]).encode())}for n in ['failure_collection_helper','read_fixed','validate_recollection','validate_documents','validate_metadata','main']},'limitations':['The fictional recollection fixture exercises only validate_recollection; its fictional protocol fields are not a positive actual full11 or complete failure-validation fixture.','No actual current metadata bytes beyond selected source/config and reviewed baseline/adapter source were read. Actual journal, inventory and retained-return validation belongs to root.','The copied bounded filesystem reader is conserved and inspected statically; no physical filesystem race or absence test was performed.','The original capture failed with KeyError after first pass. Neither this source review nor a future failure-metadata disposition can establish preparation/proof success.'],'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
(HERE/'review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
review_raw=(HERE/'review.json').read_bytes();print(json.dumps({'checks':len(checks),'semantic_rejections':len(rejected),'forbidden_calls':guard_attempts,'review':{'path':str(HERE/'review.json'),'sha256':sha(review_raw),'bytes':len(review_raw)},'full_port_complete':False},sort_keys=True))
