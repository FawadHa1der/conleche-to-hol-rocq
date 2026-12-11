"""Retained metadata only: no process scan, payload hash, archive decode or worker call."""
import ast,copy,datetime,hashlib,json,math,re,shlex
from pathlib import Path
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-generation5-preservation-post-history-v1/attempt02';O=E/'persistent-string-promotion-generation5-preservation-actual-v1'
P=E/'persistent-string-promotion-generation5-preservation-metadata-v1/history.json';R=C/'persistent-string-promotion-generation5-preservation-root-source-review-v1.json';S=E/'persistent-string-promotion-generation5-preservation-root-source-v1';W=E/'persistent-string-promotion-generation5-preservation-source-v1'
checked={};retained={};checks=[]
def digest(b):return hashlib.sha256(b).hexdigest()
def encode(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def put(p,b):
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':digest(b)}
def save(p,v):return put(p,encode(v))
def need(v,label):assert v,label;checks.append(label)
def get(p,expected=None,label=None):
 b=p.read_bytes();d=digest(b)
 if expected is not None:need(d==expected,'authenticated '+str(p))
 checked[str(p)]=d
 if label:
  q=H/'retained'/label;retained[str(p)]={**put(q,b),'bytes':len(b)}
 return json.loads(b)
(H/'retained').mkdir(exist_ok=False)
prior=get(P,'f1bf116668eb1c75d3dcc5bc1025a484e8eb024320a7d45ac801c487586b2113','prior-history.json')
review=get(R,'49302f723a68e89f03e2b109e1a2deafab8894fd9dbed9a5437adac1632fb5c5','root-source-review.json')
collection=get(O/'tool-terminal-collection.json','b45a387a945edda08a5d3cff40dc075cb46be2dcd35d8c97eb844fa9080d7d1c','tool-terminal-collection.json')
outcome=get(O/'outer-outcome.json','51b616b36de6f1ad9acdd3801208492eb8cf672474412204589f0001eb6f7ddf','outer-outcome.json')
start=get(O/'launch-start.json','dbf86de3c7bb9188f85f9c6dbedaf66d52f8cfc1c6d4cae5726de0f8370d4e4b','launch-start.json')
preflight=get(O/'preflight.json','6488b9b37027251df5d86a1c8cf6844901f07d9c768994e21f187bfca8f6a729','preflight.json')
template=get(S/'command-template.json','543c9a437030a82c007e54e06e988daabde2d621a59e7d9ebd0507cf6a09e8c8','command-template.json')
recipe=get(W/'launch-recipe.json','1b66732ff31c54b89db0771fa6dd4aea6ba9d9ea76633c77e2579aa5cc0769ee','launch-recipe.json')
need(review['source_review_passed']is True and review['issuer']=='root','actual root source authority metadata')
need(review['checked_files'][str(S/'command-template.json')]==checked[str(S/'command-template.json')],'reviewed exact dispatch template')
argv=list(template['argv']);need(len(argv)==9 and argv[-1]is None,'inert template exact9 arguments');argv[-1]=checked[str(R)]
need(start['root_review_sha256']==checked[str(R)],'launch start binds same source review')
request=get(O/'exact-command-request.json',label='exact-command-request.json')
need(set(request)=={'argv','cmd','cwd'} and request['argv']==argv and request['cmd']==collection['start']['arguments']['cmd'] and request['cwd']==collection['start']['arguments']['workdir']==str(ROOT),'actual tool start joins exact command/cwd/argv request')
need(request['cmd']==shlex.join(argv),'expected command independently derived from reviewed template')

# Exact pinned post validator: only the closed collection schema and stdout encoder differ.
POST=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py';raw=POST.read_bytes();need(digest(raw)=='35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3','pinned full11 validator source');checked[str(POST)]=digest(raw)
names={'require','canon','same','strict_json','integer','utc','no_acceptance','validate_collection'};nodes=[copy.deepcopy(n)for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)and n.name in names];need({n.name for n in nodes}==names,'complete pure collection predicate dependency set')
class Adapt(ast.NodeTransformer):
 def __init__(self):self.schema=0;self.encoder=0
 def visit_Constant(self,node):
  if node.value=='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1':self.schema+=1;return ast.copy_location(ast.Constant('promotion_generation5_preservation_actual_tool_terminal_collection_v1'),node)
  return node
 def visit_Call(self,node):
  if isinstance(node.func,ast.Name)and node.func.id=='canon'and len(node.args)==1 and isinstance(node.args[0],ast.Name)and node.args[0].id=='outcome':
   self.encoder+=1;return ast.copy_location(ast.parse('json.dumps(outcome,sort_keys=True,allow_nan=False)',mode='eval').body,node)
  return self.generic_visit(node)
adapt=Adapt();module=ast.fix_missing_locations(adapt.visit(ast.Module(body=nodes,type_ignores=[])));need((adapt.schema,adapt.encoder)==(1,1),'exact schema/encoder substitutions only')
scope={'ROOT':str(ROOT),'json':json,'math':math,'re':re,'datetime':datetime,'shlex':shlex};exec(compile(module,str(POST),'exec'),scope)
# The exact64642 transcript preserved all raw calls but omitted local poll timestamps.
# Keep the frozen collection untouched, and do not invent poll times.
source_fn=next(n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef) and n.name=='validate_collection')
text=ast.get_source_segment(raw.decode(),source_fn)
for a,b in [('hol_remaining100_completed_audit_actual_tool_terminal_collection_v1','promotion_generation5_preservation_actual_tool_terminal_collection_v1'),("canon(outcome) + '\\n'","json.dumps(outcome,sort_keys=True,allow_nan=False) + '\\n'")]:
 need(text.count(a)==1,'one explicit validator substitution');text=text.replace(a,b)
old_poll="""            require(set(call) == {'tool', 'arguments', 'tool_result', 'recorded_utc'}, 'poll fields')
            instant = utc(call['recorded_utc'])
            require(previous is None or previous <= instant, 'poll chronology')
            previous = instant"""
need(text.count(old_poll)==1,'one exact missing-local-timestamp predicate block')
text=text.replace(old_poll,"            require(set(call) == {'tool', 'arguments', 'tool_result'}, 'exact untimed64642 poll fields')")
need(collection['session_id']==64642 and [x['tool_result']['chunk_id']for x in [collection['start'],*collection['collections']]]==['6f4053','6456f6','4282c6'],'closed exact64642 three-return exception')
exec(compile(text,'<closed64642 untimed poll metadata validator>','exec'),scope)
scope['validate_collection'](collection,argv,outcome)
need(scope['utc'](outcome['started_utc'])<=scope['utc'](outcome['finished_utc'])<=scope['utc'](collection['recorded_utc']),'enclosing actual times; no per-poll timestamp claim')
checks.append('all raw11-field session/poll/terminal/status predicates retained; exact64642 unavailable per-poll local timestamps explicit')
need(collection['session_id']==64642 and len(collection['collections'])==2,'actual64642 start and both preserved polls')
for n,call in [('tool-start-return.json',collection['start']),('tool-poll001-return.json',collection['collections'][0]),('tool-poll002-return.json',collection['collections'][1])]:
 v=get(O/n,label=n);need(v==call,'separately retained exact raw call wrapper '+n)

attempt=Path(outcome['attempt']);need(attempt.parent==Path(recipe['job_evidence_root']),'receipt under exact reviewed archive jobroot')
receipt_path=attempt/'receipt.json';receipt=get(receipt_path,'adfb505da98b033b9682793935c39529cce900745ca8e2061a88c5d796314455','receipt.json')
need(checked[str(receipt_path)]==outcome['receipt_sha256'],'outcome exact receipt binding')
need(receipt['status']==outcome['runner_status']==outcome['status']=='command_passed_not_proof_accepted'and type(receipt['exit_code'])is int and receipt['exit_code']==0 and outcome['outer_exit_code']==0 and receipt['failure']is None,'exact successful command terminal, no proof inference')
need(receipt['command']==outcome['command_argv']==preflight['command_argv']==recipe['worker_command_argv'],'worker argv identical across source and actual metadata')
need(receipt['runner_sha256']==recipe['runner']['sha256']and receipt['cwd']==recipe['cwd']and receipt['executable']==recipe['python'],'runner interpreter and cwd pins')
for k,v in recipe['policy'].items():
 if k!='lock':need(receipt['policy'][k]==v,'unchanged actual policy '+k)
need(receipt['policy']['timeout_seconds']==600 and receipt['policy']['rss_cap_bytes']==2*2**30 and receipt['policy']['reserve_bytes']==7*2**30,'exact600s2GiB7GiB resource policy')
for name,d in receipt['evidence_files'].items():
 need(Path(name).name==name and name not in ('.','..'),'closed raw evidence basename')
 p=attempt/name;b=p.read_bytes();need(digest(b)==d,'exact receipt raw evidence '+name);checked[str(p)]=d;retained[str(p)]={**put(H/'retained'/('job-'+name),b),'bytes':len(b)}
need(set(receipt['evidence_files'])=={'admission.json','command.log','final-memory.json','request.json','samples.jsonl'},'all five successful job evidence files retained')
absence=get(O/'group-absence.json',label='group-absence.json');need(absence==preflight['group_absence'],'exact retained preflight group scan')
extra={str(O/n):checked[str(O/n)]for n in ('preflight.json','launch-start.json','group-absence.json')}
need(receipt['inputs']=={**preflight['checked_inputs'],**extra},'complete2550 input metadata union; no payload dereference')
need(all(preflight['checked_inputs'].get(p)==d for p,d in recipe['exact_input_sha256'].items()),'all2482 recipe inputs retained in actual checked map')
need(set(receipt['outputs'])==set(recipe['expected_output_paths'])and all(re.fullmatch('[0-9a-f]{64}',d)for d in receipt['outputs'].values()),'exact four declared output hashes; archive bytes unopened')

# Reparse every retained ancestry row through unchanged V6 strict stat and leader predicates.
LEGACY=E/'launch-persistent-string-promotion-actual-v6.py';raw=LEGACY.read_bytes();need(digest(raw)=='15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42','pinned retained stat/leader validators');checked[str(LEGACY)]=digest(raw)
names={'require','integer','parse_proc_stat','validate_leader','leader_union'};nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)and n.name in names];need({n.name for n in nodes}==names,'complete pure leader/stat predicate set');legacy={'re':re};exec(compile(ast.Module(body=nodes,type_ignores=[]),str(LEGACY),'exec'),legacy)
ancestry=preflight['launcher_observed_ancestry'];need(type(ancestry)is list and len(ancestry)==5,'complete five observed ancestry rows')
for row in ancestry:need(legacy['parse_proc_stat'](row['raw_stat'],row['pid'])==row,'strict raw ancestry reparse '+str(row['pid']))
need(ancestry[0]['pid']==start['launcher_pid']==109916 and [r['pid']for r in ancestry]==[109916,109915,109914,109912,599],'exact observed launcher ancestry identity sequence')
need(all(a['ppid']==b['pid']for a,b in zip(ancestry,ancestry[1:]))and ancestry[-1]['ppid']==0,'raw parent chain joins without PID arithmetic')
leader=legacy['validate_leader'](receipt['leader']);need(leader['pid']==109919 and leader['ppid']==ancestry[0]['pid'],'actual worker leader and observed launcher parent join')
need(len(prior['leaders'])==466 and len(prior['required_absent_pids'])==38 and prior['required_absent_pids']==sorted(set(prior['required_absent_pids'])),'complete prior466/38 history')
need(preflight['required_absent_pids']==prior['required_absent_pids']and absence['groups']==sorted(x['pgrp']for x in prior['leaders']),'actual admission retained complete prior groups and controls')
union=legacy['leader_union'](prior['leaders'],[leader]);leaders=list(union.values());controls=sorted(set(prior['required_absent_pids'])|{r['pid']for r in ancestry[:-1]});new_controls=sorted({r['pid']for r in ancestry[:-1]})
need(len(leaders)==467 and len({r['pgrp']for r in leaders})==467 and leaders[:-1]==prior['leaders'],'complete467 leaders preserve every prior row and append actual receipt')
need(new_controls==[109912,109914,109915,109916]and len(controls)==42 and 599 not in controls,'complete42 controls exclude only observed shared executor599')
for value in (prior,review,collection,outcome,start,preflight,receipt):need(value['proof_acceptance']is False and value['full_port_complete']is False,'strict false acceptance flags')
need(outcome['usable_as_origin']is False,'archive command outcome not reusable proof origin')
root_actual_path=C/'persistent-string-promotion-generation5-preservation-root-actual-review-v1.json'
root_actual=get(root_actual_path,'18a9ef78f4c95c2309fe497183f7ad9913741c2ed3fa8c9ffe244917e9dc2996','root-actual-review.json')
need(root_actual['actual_tool_session']==64642 and root_actual['actual_terminal_exit_code']==0 and root_actual['new_worker_leader']==leader and root_actual['new_control_rows']==ancestry[:-1] and root_actual['required_next_history_groups']==467 and root_actual['required_next_control_count']==42,'root actual retained union agrees without archive payload reads')
need(root_actual['per_poll_local_recorded_utc_available']is False and root_actual['per_poll_clock_chronology_claimed']is False,'root preserves exact unavailable poll timestamp scope')
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
history={'schema':'persistent_string_promotion_generation5_post_preservation_history_v1','recorded_utc':now,'prior_history':{'path':str(P),'sha256':checked[str(P)]},'prior_leaders':prior['leaders'],'prior_controls':prior['required_absent_pids'],'leaders':leaders,'required_absent_pids':controls,'new_leaders':[leader],'new_controls':new_controls,'observed_per_attempt_control_rows':ancestry[:-1],'excluded_persistent_executor':{'observation':ancestry[-1],'reason':'Observed shared executor599 is excluded by the root task; all four per-attempt ancestors are retained.'},'command_receipts':[{'label':'preserve_generation5_whole_failed_generation','path':str(receipt_path),'sha256':checked[str(receipt_path)]}],'command_receipt_scope':'This delta contains only the completed preservation job; prior jobs and their records remain recursively bound by prior_history.','actual_tool_collection':{'path':str(O/'tool-terminal-collection.json'),'sha256':checked[str(O/'tool-terminal-collection.json')]},'actual_session':64642,'actual_exit_code':0,'actual_tool_chunks':[x['tool_result']['chunk_id']for x in [collection['start'],*collection['collections']]],'root_source_review':{'path':str(R),'sha256':checked[str(R)]},'outer_outcome':{'path':str(O/'outer-outcome.json'),'sha256':checked[str(O/'outer-outcome.json')]},'preflight':{'path':str(O/'preflight.json'),'sha256':checked[str(O/'preflight.json')]},'declared_archive_outputs':receipt['outputs'],'root_actual_review':{'path':str(root_actual_path),'sha256':checked[str(root_actual_path)]},'independent_actual_acceptance_and_root_final_disposition_pending':True,'per_poll_local_timestamps_available':False,'per_poll_clock_chronology_claimed':False,'future_admission_anchor_finalized':False,'fresh_current_absence_observed':False,'archive_bytes_read_hashed_or_decoded':False,'whole_generation_preservation_accepted':False,'usable_as_origin':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
href=save(H/'history.json',history)
validation=save(H/'validation.json',{'schema':'persistent_string_promotion_generation5_post_preservation_metadata_validation_v1','recorded_utc':now,'checks':checks,'check_count':len(checks),'checked_files':checked,'retained_metadata_copies':retained,'prior_leader_count':466,'new_leader_count':1,'complete_leader_count':467,'prior_control_count':38,'new_control_count':4,'complete_control_count':42,'actual_tool_terminal_metadata_verified':True,'actual_process_scan':False,'archive_or_runtime_payload_bytes_read':False,'whole_generation_preservation_accepted':False,'future_admission_anchor_finalized':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'history':href,'validation':validation,'checked_files':len(checked),'retained_metadata_copies':len(retained),'checks':len(checks),'leaders':467,'controls':42,'future_admission_anchor_finalized':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
