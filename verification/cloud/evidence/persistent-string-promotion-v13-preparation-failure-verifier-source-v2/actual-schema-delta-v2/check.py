"""Narrow source delta, actual bounded schema inventory, fictional predicate tests."""
import ast,builtins,copy,hashlib,io,json,math,shlex
from pathlib import Path
HERE=Path(__file__).parent;P=HERE.parent
S=P/'validate_failure.draft02.py';OLD=P/'validate_failure.draft01.py';I=P/'INPUTS.draft02.json';OI=P/'INPUTS.json'
raw=S.read_bytes();old=OLD.read_bytes();iraw=I.read_bytes();oiraw=OI.read_bytes();config=json.loads(iraw);oldconfig=json.loads(oiraw)
checks=[];rejections=[];forbidden=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def check(v,label):
 if not v:raise AssertionError(label)
 checks.append(label)
def reject(fn,label):
 try:fn()
 except(ValueError,TypeError,KeyError):rejections.append(label);checks.append(label)
 else:raise AssertionError('unexpected acceptance: '+label)
def forbid(*a,**k):forbidden.append('forbidden capability');raise AssertionError('forbidden capability')
check(sha(raw)=='95e889cf96301299c6eb8dacb45385074bcc17daa9661e05abc48000eea0f569'and len(raw)==25574,'selected02 exact source SHA/size')
check(sha(old)=='bcf49db17956143b672eda352d2d815aaaa9349f9c944989bad22ec96b1296ee','unselected01 preserved exactly')
check(sha(iraw)=='992789f13ac60101ec928a7cfec582ddb2814cf0395a0d978eef65e1aaae9219'and len(iraw)==12768,'selected02 INPUTS SHA/size')
check(sha(oiraw)=='6c76d3700cf6acf532f0cc8b236a52a8c54fb600194406d79f05b80964bbd54d','historical INPUTS unchanged')
def defs(b):return {n.name:n for n in ast.parse(b).body if isinstance(n,ast.FunctionDef)}
d=defs(raw);o=defs(old)
def seg(b,n):return ast.get_source_segment(b.decode(),n)
unchanged=[]
for n in o:
 if n not in ['validate_documents','main']:
  check(seg(raw,d[n])==seg(old,o[n]),'function bytes unchanged from01: '+n);unchanged.append(n)
check(set(d)==set(o),'no added or deleted function')
oldmain=seg(old,o['main']);newmain=seg(raw,d['main'])
check(newmain==oldmain.replace('validate_failure.draft01.py','validate_failure.draft02.py'),'main only selected filename retarget')
added=set(config)-set(oldconfig)
check(added=={'expected_recorded_quiescent_agent_pairs','expected_recorded_quiescence_declaration','expected_recorded_source_admission_pins'},'exact three new fixed recorded quiescence fields')
check({k:v for k,v in config.items()if k not in added}==oldconfig,'all preexisting fixed INPUTS fields unchanged')
check(len(config['refs'])==34 and config['refs']==oldconfig['refs'],'all34 fixed metadata refs unchanged')
check(sum(r['bytes']for r in config['refs'].values())==41697320,'unchanged finite aggregate41697320B')
body=d['validate_documents'].body
def assignment(name):return next(i for i,n in enumerate(body)if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets))
ia=assignment('issuer_args');ib=assignment('issued');qa=assignment('quiet')
qb=next(i for i in range(qa,len(body))if any(isinstance(n,ast.Constant)and n.value=='actual chronology'for n in ast.walk(body[i])))
issuer_nodes=body[ia:ib];quiet_nodes=body[qa:qb]
oldbody=o['validate_documents'].body
def oldassignment(name):return next(i for i,n in enumerate(oldbody)if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets))
oia=oldassignment('issuer_args');oib=oldassignment('issued');oqa=oldassignment('quiet');oqb=next(i for i in range(oqa,len(oldbody))if any(isinstance(n,ast.Constant)and n.value=='actual chronology'for n in ast.walk(oldbody[i])))
def normalized(nodes):return [ast.dump(n,include_attributes=False)for n in nodes]
check(normalized(body[:ia])==normalized(oldbody[:oia]),'all semantic statements before issuer envelope unchanged')
check(normalized(body[ib:qa])==normalized(oldbody[oib:oqa]),'issuer stdout joins between changed blocks unchanged')
check(normalized(body[qb:])==normalized(oldbody[oqb:]),'strict chronology and final failure facts unchanged after quiescence')
def function(name,args,nodes):return ast.FunctionDef(name=name,args=ast.arguments(posonlyargs=[],args=[ast.arg(arg=a)for a in args],kwonlyargs=[],kw_defaults=[],defaults=[]),body=copy.deepcopy(nodes)+[ast.Return(value=ast.Constant(value=True))],decorator_list=[])
module=ast.Module(body=[d[n]for n in ['need','integer','no_authority']]+[function('fictional_issuer',['receipt','refs'],issuer_nodes),function('fictional_quiet',['docs','config','refs'],quiet_nodes)],type_ignores=[]);ast.fix_missing_locations(module)
check(not any(isinstance(n,ast.Name)and n.id in {'validate_documents','validate_metadata','read_fixed','main'}for n in ast.walk(module)),'extracted fictional blocks cannot invoke actual validator or reader')
ns={'ROOT':'/workspace/conleche-to-hol-rocq','shlex':shlex}
for n in ['validate_documents','validate_metadata','read_fixed','main']:ns[n]=forbid
exec(compile(module,str(S)+':fictional-delta-extract','exec'),ns)
refs={'issuer':{'path':'/fictional-unissued/issuer.py','sha256':'1'*64},'capture_root':{'path':'/fictional-unissued/capture-root.json','sha256':'2'*64}}
args={'cmd':shlex.join(['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B',refs['issuer']['path'],'--root-source-review-sha256',refs['capture_root']['sha256']]),'workdir':ns['ROOT'],'max_output_tokens':3000}
receipt={'arguments':args};pairs=[['fictional-root','fictional-peer']];decl='Fictional unissued declaration';pins={v['path']:v['sha256']for v in refs.values()}
fc={'expected_recorded_quiescent_agent_pairs':pairs,'expected_recorded_quiescence_declaration':decl,'expected_recorded_source_admission_pins':pins}
quiet={'schema':'promotion_v13_root_source_writer_quiescence_v1','issuer':'root','recorded_utc':'2001-01-01T00:00:00+00:00','explicit_quiescent_agent_pairs':pairs,'last_ordinary_job_session_id':87576,'root_other_proof_or_capture_session_running':False,'fresh_physical_process_absence_claim':False,'declaration':decl,'checked_source_admission_pins':pins,'proof_acceptance':False,'full_port_complete':False}
oldopen=builtins.open;oldio=io.open
try:
 builtins.open=forbid;io.open=forbid
 check(ns['fictional_issuer'](receipt,refs)is True,'fictional exact three-key issuer accepted')
 for k,v in [('yield_time_ms',1000),('workdir','/foreign'),('cmd','foreign'),('max_output_tokens',True),('max_output_tokens',0)]:
  r=copy.deepcopy(receipt);r['arguments'][k]=v;reject(lambda r=r:ns['fictional_issuer'](r,refs),'fictional issuer rejects '+k+'='+repr(v))
 for k in args:
  r=copy.deepcopy(receipt);del r['arguments'][k];reject(lambda r=r:ns['fictional_issuer'](r,refs),'fictional issuer rejects missing '+k)
 check(ns['fictional_quiet']({'quiescence':quiet},fc,refs)is True,'fictional exact actual-shaped quiescence accepted')
 for k,v in [('schema','old'),('issuer','peer'),('last_ordinary_job_session_id',True),('last_ordinary_job_session_id',87575),('root_other_proof_or_capture_session_running',True),('fresh_physical_process_absence_claim',True),('proof_acceptance',True),('full_port_complete',True),('explicit_quiescent_agent_pairs',[]),('declaration','changed'),('checked_source_admission_pins',{})]:
  q=copy.deepcopy(quiet);q[k]=v;reject(lambda q=q:ns['fictional_quiet']({'quiescence':q},fc,refs),'fictional quiescence rejects '+k)
 for k in quiet:
  q=copy.deepcopy(quiet);del q[k];reject(lambda q=q:ns['fictional_quiet']({'quiescence':q},fc,refs),'fictional quiescence rejects missing '+k)
 for k in ['physical_process_scan_performed','root_control_file_writes_only_during_capture','gate_issued','compiler_launch_authorized','last_ordinary_proof_audit_or_archive_session']:
  q=copy.deepcopy(quiet);q[k]=False;reject(lambda q=q:ns['fictional_quiet']({'quiescence':q},fc,refs),'fictional quiescence rejects invented legacy field '+k)
 for role in refs:
  q,c=copy.deepcopy((quiet,fc));q['checked_source_admission_pins'][refs[role]['path']]='f'*64;c['expected_recorded_source_admission_pins']=q['checked_source_admission_pins'];reject(lambda q=q,c=c:ns['fictional_quiet']({'quiescence':q},c,refs),'fictional matching record/config still rejects foreign known pin '+role)
finally:builtins.open=oldopen;io.open=oldio
check(not forbidden,'zero actual validator/reader/IO attempts during fictional tests')
# Explicitly authorized actual metadata key/schema inspection only. No candidate function runs here.
roles=['capture_root','collection','command_request','command_template','issue_receipt','materializer_root','metadata_capture','original_collection','original_poll','original_poll1','outcome','poll','poll1','preservation_inventory','quiescence','recollection_provenance','recollection_receipt','recollection_root','request','resource','source_arguments','start','terminal_contract']
actual={};observed={};shapes={}
for role in roles:
 ref=config['refs'][role];check(ref['bytes']<=65536,'small metadata inspection cap '+role);b=Path(ref['path']).read_bytes();check(len(b)==ref['bytes']and sha(b)==ref['sha256'],'small metadata exact descriptor '+role);value=json.loads(b);actual[role]=value;observed[ref['path']]={k:ref[k]for k in ['sha256','bytes']};shapes[role]={'type':type(value).__name__,'keys':sorted(value)if type(value)is dict else None,'schema':value.get('schema')if type(value)is dict else None}
check(set(actual['issue_receipt']['arguments'])=={'cmd','workdir','max_output_tokens'},'actual issuer exact three argument keys observed')
check(set(actual['quiescence'])==set(quiet),'actual quiescence exact eleven keys observed')
check(actual['quiescence']['explicit_quiescent_agent_pairs']==config['expected_recorded_quiescent_agent_pairs']and actual['quiescence']['declaration']==config['expected_recorded_quiescence_declaration']and actual['quiescence']['checked_source_admission_pins']==config['expected_recorded_source_admission_pins'],'three added fixed expected values match actual recorded metadata')
# Inspect literal subscript availability, without evaluating any verifier predicates.
maps={'validate_documents':{'docs':actual,'refs':config['refs'],'config':config,'outcome':actual['outcome'],'collection':actual['collection'],'start':actual['start'],'poll':actual['poll'],'request':actual['request'],'command':actual['command_template'],'cmd':actual['command_request'],'source_args':actual['source_arguments'],'resource':actual['resource'],'receipt':actual['issue_receipt'],'issuer_args':actual['issue_receipt']['arguments'],'issued':json.loads(actual['issue_receipt']['result']['output']),'quiet':actual['quiescence']},'validate_recollection':{'docs':actual,'refs':config['refs'],'config':config,'old':actual['original_collection'],'new':actual['collection'],'original_polls':[actual['original_poll1'],actual['original_poll']],'new_polls':[actual['poll1'],actual['poll']],'provenance':actual['recollection_provenance'],'preserved':actual['preservation_inventory'],'root':actual['recollection_root'],'receipt':actual['recollection_receipt'],'args':actual['recollection_receipt']['arguments'],'result':actual['recollection_receipt']['result'],'emitted':json.loads(actual['recollection_receipt']['result']['output'])}}
accesses=[];missing=[];skipped=[]
for fname,env in maps.items():
 for n in ast.walk(d[fname]):
  if not isinstance(n,ast.Subscript):continue
  node=n;path=[]
  while isinstance(node,ast.Subscript)and isinstance(node.slice,ast.Constant)and type(node.slice.value)in [str,int]:path.insert(0,node.slice.value);node=node.value
  if not isinstance(node,ast.Name)or node.id not in env:continue
  if node.id=='docs'and path and path[0]not in actual:skipped.append({'line':n.lineno,'path':[node.id]+path,'reason':'large/excluded or dynamic-role input'});continue
  value=env[node.id]
  try:
   for key in path:value=value[key]
  except(KeyError,IndexError,TypeError):missing.append({'line':n.lineno,'path':[node.id]+path})
  else:accesses.append({'line':n.lineno,'path':[node.id]+path})
check(missing==[],'all statically resolvable small-envelope literal accesses exist')
report={'schema':'independent_retry_failure_actual_schema_delta_review_v2','selected_source':{'path':str(S),'sha256':sha(raw),'bytes':len(raw)},'fixed_inputs':{'path':str(I),'sha256':sha(iraw),'bytes':len(iraw)},'source_review_passed':True,'blocking_findings':[],'check_count':len(checks),'semantic_rejection_count':len(rejections),'checks':checks,'rejected_cases':rejections,'unchanged_function_bodies':unchanged,'actual_small_metadata_observed_pins':observed,'actual_small_metadata_shapes':shapes,'literal_access_inventory':accesses,'literal_access_missing':missing,'literal_access_explicit_skips':skipped,'literal_access_scope':'Resolvable constant-key/index accesses through explicit small-document aliases only; dynamic per-row identity/ancestor fields and full semantic predicates are outside this schema inspection.','historical_unselected_review':{'path':str(P/'independent-v1/review-final.json'),'sha256':'27007f0c7afe0b14bb2834184243d2e00f5cd9726f6d4ce2f0205cf6b52aaf8c','limitation':'Source/fictional-only report did not inspect actual issuer/quiescence envelopes; candidate01 is unselected and preserved.'},'actual_schema_inspection_authorized':True,'actual_validate_documents_called':False,'actual_validate_metadata_called':False,'actual_reader_called':False,'actual_main_called':False,'actual_journal_inventory_or_binding_read':False,'actual_payload_read':False,'actual_absence_checked':False,'forbidden_call_attempts':forbidden,'limitations':['This is bounded actual key/schema compatibility inspection plus fictional changed-predicate tests, not actual failure acceptance.','The historical01 provenance/reader/helper reviews are inherited only where exact source bytes are conserved.','Large binding/declared/checked maps, inventory and journal were excluded; root alone performs complete metadata validation.','Observed nested references were inspected as data only; their arbitrary referenced paths were not followed.'],'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
(HERE/'review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');rr=(HERE/'review.json').read_bytes();print(json.dumps({'review':{'path':str(HERE/'review.json'),'sha256':sha(rr),'bytes':len(rr)},'checks':len(checks),'semantic_rejections':len(rejections),'actual_small_envelopes':len(actual),'literal_accesses':len(accesses),'missing_literal_accesses':missing,'forbidden_calls':forbidden,'full_port_complete':False},sort_keys=True))
