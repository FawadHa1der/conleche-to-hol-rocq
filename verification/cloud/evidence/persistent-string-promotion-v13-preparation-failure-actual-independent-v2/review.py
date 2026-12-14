"""Independent finite actual receipt/output review; never rereads the34 leaves."""
import ast,datetime,hashlib,json,math,shlex
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';HERE=Path(__file__).parent
O=E/'persistent-string-promotion-v13-preparation-failure-root-v2';S=E/'persistent-string-promotion-v13-preparation-failure-verifier-source-v2'
FIXED={
 'start':(O/'actual-start.json','6c0c0a81ad07c22396d9a87fd7de71a907caa712e7d74c8eca98fb7338fd6847',651),
 'poll':(O/'actual-poll-001.json','5dd1c7fddf922b22192692585b277dd97559b9a07265b699726357e5400a30eb',754),
 'collection':(O/'actual-tool-collection.json','73583f4c2fed5d6cfa88df256b30f238cb37347d279145c6526056198faac57a',2502),
 'disposition':(C/'persistent-string-promotion-boundary-preparation-root-failure-disposition-v11.json','0956aba6e7d51ade0699d6a75fde0262b01b7f50a766e43104fa2805dbe94f0d',9402),
 'source':(S/'validate_failure.draft02.py','95e889cf96301299c6eb8dacb45385074bcc17daa9661e05abc48000eea0f569',25574),
 'inputs':(S/'INPUTS.draft02.json','992789f13ac60101ec928a7cfec582ddb2814cf0395a0d978eef65e1aaae9219',12768),
 'root_clearance':(C/'persistent-string-promotion-v13-preparation-failure-verifier-root-source-review-v2.json','aceaf55b309f62ea3daba57016fad67ad258832664cd7674993c9e5478542eca',None),
 'source_manifest':(S/'manifest.json','87200864380684950d74e4d656dd9d1393e8a8e24cb45aaa1435b4ec402f71c5',26866),
 'source_allowlist':(S/'commit-allowlist.txt','457a8e55dafa76df56878603623eb894b5a0088b0e4d1c4f0bcfcd7bcdbbb175',None)}
checks=[];observed={};buffers={}
def check(v,label):
 if not v:raise AssertionError(label)
 checks.append(label)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def strict(raw):
 def pairs(items):
  value={}
  for key,v in items:
   if key in value:raise ValueError('duplicate key')
   value[key]=v
  return value
 def bad(v):raise ValueError('nonfinite')
 def number(v):
  n=float(v)
  if not math.isfinite(n):raise ValueError('nonfinite number')
  return n
 return json.loads(raw.decode(),object_pairs_hook=pairs,parse_constant=bad,parse_float=number)
for role,(path,digest,size)in FIXED.items():
 raw=path.read_bytes();check(len(raw)<=65536 and sha(raw)==digest and(size is None or len(raw)==size),'exact finite metadata/source pin '+role);buffers[role]=raw;observed[str(path)]={'sha256':digest,'bytes':len(raw)}
docs={k:strict(v)for k,v in buffers.items()if FIXED[k][0].suffix=='.json'}
start=docs['start'];poll=docs['poll'];collection=docs['collection'];disposition=docs['disposition'];config=docs['inputs'];root=docs['root_clearance'];manifest=docs['source_manifest']
source_descriptor={'path':str(FIXED['source'][0]),'sha256':FIXED['source'][1]};input_descriptor={'path':str(FIXED['inputs'][0]),'sha256':FIXED['inputs'][1]};disposition_descriptor={'path':str(FIXED['disposition'][0]),'sha256':FIXED['disposition'][1]}
check(set(start)==set(poll)=={'tool','arguments','result'},'closed actual start and poll envelopes')
expected_argv=['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B',source_descriptor['path'],'--source-sha256',source_descriptor['sha256']]
check(start['tool']=='exec_command'and start['arguments']=={'cmd':shlex.join(expected_argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':4000},'exact root actual reviewed-source invocation')
sr=start['result'];pr=poll['result']
check(set(sr)=={'chunk_id','session_id','original_token_count','output','wall_time_seconds'},'closed started asynchronous result')
check(type(sr['session_id'])is int and sr['session_id']==40853 and sr['chunk_id']=='a847cf'and sr['output']=='','exact actual start40853/a847cf with empty stdout')
check(poll['tool']=='write_stdin'and poll['arguments']=={'session_id':40853,'chars':'','yield_time_ms':1000,'max_output_tokens':4000},'exact actual collection call for same session')
check(set(pr)=={'chunk_id','exit_code','original_token_count','output','wall_time_seconds'},'closed terminal poll with no surviving session')
check(type(pr['exit_code'])is int and pr['exit_code']==0 and pr['chunk_id']=='fe4aa5','actual metadata-validator terminal exit0/fe4aa5')
for role,result in [('start',sr),('poll',pr)]:
 check(type(result['original_token_count'])is int and result['original_token_count']>=0,'recorded token count exact integer '+role)
 check(type(result['wall_time_seconds'])in (int,float)and math.isfinite(result['wall_time_seconds'])and result['wall_time_seconds']>=0,'finite recorded wall time '+role)
check(set(collection)=={'schema','session_id','start','collections','terminal','proof_acceptance','full_port_complete'},'closed finite validator tool collection')
check(collection['schema']=='promotion_v13_failure_metadata_validator_actual_tool_collection_v1'and type(collection['session_id'])is int and collection['session_id']==40853,'validator collection role/session')
check(collection['start']==start and collection['collections']==[poll]and collection['terminal']==poll,'all actual collection nested returns exact saved envelope joins')
check(collection['proof_acceptance']is False and collection['full_port_complete']is False,'tool collection does not grant proof authority')
emitted=strict(pr['output'].encode())
check(set(emitted)=={'root_failure_disposition','actual_tool_session','actual_tool_terminal_exit_code','first_pass_metadata_verified','actual_full_preparation_accepted','full_port_complete'},'closed actual stdout disposition envelope')
check(pr['output']==json.dumps(emitted,sort_keys=True)+'\n','exact selected-source stdout serialization and no prefix/suffix')
check(emitted['root_failure_disposition']==disposition_descriptor,'actual stdout authenticates exact emitted disposition bytes')
check(type(emitted['actual_tool_session'])is int and emitted['actual_tool_session']==85836 and type(emitted['actual_tool_terminal_exit_code'])is int and emitted['actual_tool_terminal_exit_code']==1,'stdout distinguishes original failed capture85836/exit1 from validator40853/exit0')
check(emitted['first_pass_metadata_verified']is True and emitted['actual_full_preparation_accepted']is False and emitted['full_port_complete']is False,'stdout reports first-pass metadata only')
check(root['schema']=='promotion_v13_failure_verifier_root_source_review_v2'and root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[],'exact authenticated root source clearance role')
check(root['selected_source']=={**source_descriptor,'bytes':25574},'root clearance exact selected source')
for role in ['source','inputs','source_manifest']:
 check(root['checked_files'][str(FIXED[role][0])]==FIXED[role][1],'root clearance selected metadata pin '+role)
for key in ['actual_validator_invoked_by_this_review','failure_metadata_review_passed','actual_full_preparation_accepted','execution_authorization','proof_acceptance','full_port_complete']:check(root[key]is False,'source clearance limited scope '+key)
check(root['metadata_input_count']==34 and root['metadata_input_bytes']==41697320,'root source clearance finite input contract')
check(disposition['schema']=='promotion_v13_retry_capture_root_failure_disposition_v2'and disposition['issuer']=='root'and disposition['blocking_findings']==[],'authenticated emitted root failure disposition role')
check(disposition['validator']==source_descriptor and disposition['fixed_metadata_inputs']==input_descriptor,'disposition exact selected validator and fixed metadata config')
refs=config['refs'];expected_checked={r['path']:r['sha256']for r in refs.values()}
check(len(refs)==len(expected_checked)==34 and disposition['checked_files']==expected_checked,'emitted checked_files exactly34 fixed INPUTS hashes without rereading leaves')
check(not(set(expected_checked)&set(observed)),'none of the34 underlying metadata leaves read by this review')
check(sum(r['bytes']for r in refs.values())==41697320,'fixed34 declared byte contract matches source clearance')
for key,value in [('captured_input_count',15721),('captured_input_bytes',1879160269),('second_full_read_count',0),('final_identity_check_count',0),('actual_tool_session',85836),('actual_tool_terminal_exit_code',1)]:check(type(disposition[key])is int and disposition[key]==value,'exact disposition counter '+key)
for key in ['failure_metadata_review_passed','first_pass_metadata_verified','exact_traceback_verified','prior_missing_dependency_present_in_binding','fresh_retained_collection_used','original_actual_returns_preserved']:check(disposition[key]is True,'root recorded failure-metadata fact '+key)
false_keys=['actual_full_preparation_accepted','current_physical_identity_accepted','current_process_absence_observed','output_absence_checked','physical_payload_reread_performed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete']
for key in false_keys:check(disposition[key]is False,'root disposition preserves nonacceptance '+key)
check(disposition['failure_kind']=='v13_generation7_template_missing_source_root_key'and disposition['error_source']=={k:refs['error_source'][k]for k in ['path','sha256']},'specific retained G7 source_root failure classification')
check(disposition['absence_scope']=='No output-path, process-absence or selected-payload identity observation is performed.','disposition explicitly disclaims absence/physical identity checks')
# Inspect literal emitted record keys, without executing any selected source code.
tree=ast.parse(buffers['source']);functions={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
facts=functions['validate_documents'].body[-1].value
record=next(n.value for n in functions['main'].body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='record'for t in n.targets))
expected_fields={k.value for k in facts.keys if isinstance(k,ast.Constant)}|{k.value for k in record.keys if isinstance(k,ast.Constant)}
check(set(disposition)==expected_fields,'closed disposition fields exactly match selected source literal output schema')
rt=datetime.datetime.fromisoformat(root['recorded_utc']);dt=datetime.datetime.fromisoformat(disposition['recorded_utc'])
check(rt.utcoffset()==dt.utcoffset()==datetime.timedelta(0)and rt<=dt,'recorded source clearance precedes emitted disposition in UTC')
lines=buffers['source_allowlist'].decode().splitlines();check(len(lines)==len(set(lines))==49,'original finite source allowlist remains49 unique paths')
check(lines==manifest['own_packet_allowlist']and manifest['offline_checked_files'][str(FIXED['source_allowlist'][0])]==FIXED['source_allowlist'][1],'source49 allowlist exactly matches unchanged frozen manifest')
check(all(line.startswith(str(S.relative_to(R))+'/')for line in lines),'original source allowlist does not expand into actual review package')
check(FIXED['source_allowlist'][0].read_bytes()==buffers['source_allowlist'],'source allowlist bytes unchanged throughout independent review')
report={'schema':'independent_retry_failure_actual_receipt_review_v2','issuer':'independent_peer','independent_actual_receipt_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'selected_source':{**source_descriptor,'bytes':25574},'fixed_metadata_inputs':{**input_descriptor,'bytes':12768},'root_source_clearance':{'path':str(FIXED['root_clearance'][0]),**observed[str(FIXED['root_clearance'][0])]},'authenticated_root_failure_disposition':{**disposition_descriptor,'bytes':9402},'observed_finite_files':observed,'actual_validator_session':40853,'actual_validator_start_chunk':'a847cf','actual_validator_terminal_chunk':'fe4aa5','actual_validator_exit_code':0,'original_failed_capture_session':85836,'original_failed_capture_exit_code':1,'root_reported_first_pass_metadata_verified':True,'root_reported_input_count':15721,'root_reported_input_bytes':1879160269,'root_disposition_checked_map_matches_exact34_inputs':True,'selected_source_allowlist_paths':49,'source_allowlist_preserved':True,'underlying34_metadata_leaves_reread':False,'full_failure_validator_rerun':False,'selected_source_executed_by_review':False,'journal_or_input_inventory_read':False,'payload_read':False,'absence_or_physical_identity_scan_performed':False,'root_authority_issued_by_review':False,'limitations':['The actual validator success is a successful metadata check of failed capture85836, not successful preparation.','This independent review authenticates finite receipts, source/config/root clearance and emitted disposition joins. It does not repeat validation of the34 metadata leaves or independently reverify the complete first journal.','No actual process/output absence or current selected-payload identity observation is established.','The recorded root clearance/disposition UTC ordering is checked; no original receipt instants are inferred for envelopes without timestamp fields.'],'execution_authorization':False,'actual_full_preparation_accepted':False,'proof_acceptance':False,'full_port_complete':False}
out=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with (HERE/'review.json').open('xb')as f:f.write(out)
print(json.dumps({'review':{'path':str(HERE/'review.json'),'sha256':sha(out),'bytes':len(out)},'checks':len(checks),'underlying34_metadata_leaves_reread':False,'full_failure_validator_rerun':False,'full_port_complete':False},sort_keys=True))
