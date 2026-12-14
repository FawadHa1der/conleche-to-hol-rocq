"""Root-only failed-capture metadata validation; never opens selected payloads."""
import argparse,ast,datetime,hashlib,json,math,os,shlex,stat,sys
from pathlib import Path
ROOT='/workspace/conleche-to-hol-rocq';C=Path(ROOT)/'verification/cloud'
HERE=C/'evidence/persistent-string-promotion-v13-preparation-failure-verifier-source-v2'
INPUTS=HERE/'INPUTS.draft02.json';INPUTS_SHA='992789f13ac60101ec928a7cfec582ddb2814cf0395a0d978eef65e1aaae9219';INPUTS_BYTES=12768
HELPER_SHA='35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'
FALSE_KEYS=('gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete')
IDENTITY=set('mode uid gid dev ino nlink size mtime_ns ctime_ns'.split())
def need(v,label):
 if not v:raise ValueError(label)
def sha(b):return hashlib.sha256(b).hexdigest()
def canonical(j):return(json.dumps(j,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
def strict(raw):
 def pairs(items):
  result={}
  for k,v in items:
   need(k not in result,'duplicate JSON key');result[k]=v
  return result
 def reject(v):raise ValueError('nonfinite JSON constant')
 def floating(v):
  x=float(v);need(math.isfinite(x),'nonfinite JSON number');return x
 return json.loads(raw.decode(),object_pairs_hook=pairs,parse_constant=reject,parse_float=floating)
def integer(v,minimum=0):need(type(v)is int and v>=minimum,'exact integer');return v
def utc(v):
 need(type(v)is str,'UTC text');t=datetime.datetime.fromisoformat(v);need(t.utcoffset()==datetime.timedelta(0),'UTC offset');return t
def no_authority(j):
 for k in ('proof_acceptance','full_port_complete'):need(j[k]is False,'no acceptance authority')
def descriptor(ref):return {'path':ref['path'],'sha256':ref['sha256']}
def check_identity(j):
 need(type(j)is dict and set(j)==IDENTITY,'closed leaf identity')
 need(all(type(v)is int for v in j.values()),'integer identity fields')
 need(stat.S_ISREG(j['mode'])and j['nlink']==1 and 0<=j['size']<=256*2**20,'single link regular bounded captured leaf')
def check_ancestors(j,path):
 need(type(j)is dict and set(j)=={str(p)for p in Path(path).parents},'complete captured ancestor map')
 for p,v in j.items():
  need(type(v)is dict and set(v)=={'mode','dev','ino','nlink'}and all(type(x)is int for x in v.values())and stat.S_ISDIR(v['mode']),'captured directory identity')
def check_observed(row,path,digest,size):
 need(type(row)is dict and set(row)==set('path expected_sha256 bytes_observed observed_sha256 completed identity ancestors error'.split()),'closed observation')
 need(row['path']==path and row['expected_sha256']==row['observed_sha256']==digest,'exact captured hashes')
 need(row['completed']is True and row['error']is None,'completed first read observation')
 need(integer(row['bytes_observed'])==size,'observed bytes');check_identity(row['identity']);check_ancestors(row['ancestors'],path)
 need(row['identity']['size']==size,'identity size agrees')
def failure_collection_helper(source):
 need(type(source)is bytes and sha(source)==HELPER_SHA,'exact historical collection helper')
 names=set('require canon same strict_json integer utc no_acceptance validate_collection'.split())
 tree=ast.parse(source);nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in names]
 need({n.name for n in nodes}==names and len(nodes)==8,'exact eight pure helper definitions')
 target=next(n for n in nodes if n.name=='validate_collection');text=ast.get_source_segment(source.decode(),target)
 needle="result['exit_code'] == 0";need(text.count(needle)==1,'one terminal predicate adaptation')
 adapted=ast.parse(text.replace(needle,"result['exit_code'] == 1")).body[0]
 nodes=[adapted if n is target else n for n in nodes]
 ns={'ROOT':ROOT,'json':json,'math':math,'datetime':datetime,'shlex':shlex}
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<fixed failure collection helpers>','exec'),ns)
 return ns['validate_collection']
def identity(value):return tuple(getattr(value,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))

def read_fixed(path,digest,expected_bytes=None,limit=16*2**20):
 need(type(path)is str and type(digest)is str and len(digest)==64 and all(x in '0123456789abcdef'for x in digest),'fixed descriptor')
 p=Path(path);need(p.is_relative_to(C)and str(p)==path and '\\'not in path and all(x not in ('.','..','.env')and not x.endswith('.env')for x in p.parts),'canonical metadata path')
 need(type(limit)is int and 0<=limit<=16*2**20,'fixed reader cap')
 if expected_bytes is not None:need(type(expected_bytes)is int and 0<=expected_bytes<=limit,'exact known length')
 parents={}
 for q in reversed(p.parents):
  s=q.lstat();need(stat.S_ISDIR(s.st_mode)and not stat.S_ISLNK(s.st_mode)and q.resolve(strict=True)==q,'real canonical metadata ancestor');parents[str(q)]=(s.st_mode,s.st_dev,s.st_ino,s.st_nlink)
 before=p.lstat();need(stat.S_ISREG(before.st_mode)and before.st_nlink==1 and p.resolve(strict=True)==p and before.st_size<=limit,'bounded regular single-link metadata')
 if expected_bytes is not None:need(before.st_size==expected_bytes,'before exact metadata length')
 with p.open('rb')as stream:
  need(identity(os.fstat(stream.fileno()))==identity(before),'opened metadata identity');raw=stream.read(limit+1);need(identity(os.fstat(stream.fileno()))==identity(before),'metadata stable while open')
 need(identity(p.lstat())==identity(before)and p.resolve(strict=True)==p,'metadata path stable')
 for name,expected in parents.items():
  q=Path(name);s=q.lstat();need((s.st_mode,s.st_dev,s.st_ino,s.st_nlink)==expected and q.resolve(strict=True)==q,'metadata ancestor stable')
 need(len(raw)<=limit and len(raw)==before.st_size and(expected_bytes is None or len(raw)==expected_bytes)and sha(raw)==digest,'exact metadata bytes/hash');return raw

def validate_recollection(config,docs):
 refs=config['refs'];old=docs['original_collection'];new=docs['collection'];original_polls=[docs['original_poll1'],docs['original_poll']];new_polls=[docs['poll1'],docs['poll']];provenance=docs['recollection_provenance']
 need(set(old)==set(new)and len(old)==11 and old['start']==new['start']and old['collections']==original_polls and new['collections']==new_polls,'closed original and fresh full11 joins')
 for oldpoll,newpoll in zip(original_polls,new_polls):
  need(set(oldpoll)==set(newpoll)=={'tool','arguments','tool_result','recorded_utc'},'closed original and fresh polls')
  need({k:v for k,v in oldpoll.items()if k!='recorded_utc'}=={k:v for k,v in newpoll.items()if k!='recorded_utc'},'every original poll argument/result preserved')
 restored=dict(new);restored['recorded_utc']=old['recorded_utc'];restored['collections']=original_polls;need(restored==old,'every original collection value except wrapper timestamps preserved')
 need(provenance['schema']=='promotion_v13_retry_failure_retained_return_recollection_v1'and provenance['event_kind']=='fresh root recording of already retained actual returns','explicit fresh wrapper event kind')
 expected_originals={role:refs[target]for role,target in [('collection','original_collection'),('poll1','original_poll1'),('poll2','original_poll'),('start','start'),('outcome','outcome')]}
 need(provenance['original_inputs']==expected_originals,'exact five pinned original inputs')
 need(provenance['original_recorded_utc']=={'poll1':original_polls[0]['recorded_utc'],'poll2':original_polls[1]['recorded_utc'],'collection':old['recorded_utc']},'original clock-form text preserved')
 need(provenance['new_wrapper_recorded_utc']=={'poll1':new_polls[0]['recorded_utc'],'poll2':new_polls[1]['recorded_utc'],'collection':new['recorded_utc']},'actual new construction times join')
 for key in ['new_timestamps_are_original_call_return_instants','original_clock_precision_recovered_or_inferred','original_bytes_modified','tool_invocation_repeated','execution_authorization','proof_acceptance','full_port_complete','actual_full_preparation_accepted']:need(provenance[key]is False,'recollection no historical-time or authority claim '+key)
 need(provenance['original_actual_arguments_results_session_order_conserved']is True and type(provenance['actual_session'])is int and provenance['actual_session']==85836 and provenance['actual_terminal_chunk']=='f02e9f'and type(provenance['actual_terminal_exit_code'])is int and provenance['actual_terminal_exit_code']==1,'exact actual retained failure identity')
 expected_outputs={refs[role]['path']:{'sha256':refs[role]['sha256'],'bytes':refs[role]['bytes']}for role in ['poll1','poll','collection']}
 need(provenance['new_wrapper_files']==expected_outputs,'exact new wrapper hash/length map')
 need(utc(docs['outcome']['finished_utc'])<=utc(new_polls[0]['recorded_utc'])<=utc(new_polls[1]['recorded_utc'])<=utc(new['recorded_utc']),'fresh construction chronology; no old receipt-time inference')
 preserved=docs['preservation_inventory'];need(preserved['issuer']=='root'and preserved['actual_session']==85836 and type(preserved['actual_session'])is int and preserved['actual_exit_code']==1 and type(preserved['actual_exit_code'])is int,'actual root preservation identity')
 for key in ['execution_authorization','proof_acceptance','full_port_complete','failure_metadata_accepted','actual_full_preparation_accepted','current_process_absence_observed']:need(preserved[key]is False,'preservation does not grant acceptance '+key)
 need(preserved['original_clock_form_collection_wrappers_preserved']is True and preserved['exact_stdout_matches_persisted_failure_outcome']is True,'original preservation scope')
 for role in ['original_collection','original_poll1','original_poll','start','outcome']:
  ref=refs[role];need(preserved['artifacts'][ref['path']]=={'sha256':ref['sha256'],'bytes':ref['bytes']},'original artifact retained in root inventory '+role)
 root=docs['recollection_root'];need(root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[],'root recollection source clearance');no_authority(root)
 for role in ['recollection_source','terminal_contract']:
  ref=refs[role];need(root['checked_files'][ref['path']]==ref['sha256'],'recollection root exact source pin '+role)
 need(root['strict_failure_chronology_and_parser_unchanged']is True and root['timestamps_are_new_construction_events_not_original_call_return_instants']is True and root['actual_failure_metadata_accepted']is False and root['actual_full_preparation_accepted']is False,'recollection root narrow scope')
 need(utc(root['recorded_utc'])<=utc(new_polls[0]['recorded_utc']),'root source review before fresh construction')
 receipt=docs['recollection_receipt'];need(set(receipt)=={'tool','arguments','result'}and receipt['tool']=='exec_command','exact actual recollection receipt envelope')
 args=receipt['arguments'];expected=['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B',refs['recollection_source']['path'],'--source-sha256',refs['recollection_source']['sha256']]
 need(args=={'cmd':shlex.join(expected),'workdir':ROOT,'yield_time_ms':1000,'max_output_tokens':3000},'exact reviewed root recollection invocation')
 result=receipt['result'];need(type(result['exit_code'])is int and result['exit_code']==0 and 'session_id'not in result and result['chunk_id']=='232f6f','actual synchronous recollection terminal')
 emitted=strict(result['output'].encode());expected_emitted={refs[role]['path']:{'sha256':refs[role]['sha256'],'bytes':refs[role]['bytes']}for role in ['poll1','poll','collection','recollection_provenance']}
 need(emitted['fresh_retained_wrappers']==expected_emitted and type(emitted['actual_original_session'])is int and emitted['actual_original_session']==85836 and type(emitted['actual_original_terminal_exit_code'])is int and emitted['actual_original_terminal_exit_code']==1,'actual root stdout joins all four wrappers')
 for key in ['actual_full_preparation_accepted','execution_authorization','proof_acceptance','full_port_complete','tool_invocation_repeated']:need(emitted[key]is False,'recollection actual stdout no authority '+key)

def validate_documents(config,docs,journal_raw,helper_source):
 """Pure semantic checks, for source review/fictional tests; no file reads."""
 refs=config['refs'];outcome=docs['outcome'];collection=docs['collection'];start=docs['start'];poll=docs['poll'];request=docs['request'];binding=docs['binding']
 no_authority(config);need(config['execution_authorization']is False,'fixed source-only inputs')
 need(config['expected_session']==85836 and type(config['expected_exit_code'])is int and config['expected_exit_code']==1,'fixed failed actual run')
 need(config['expected_input_count']==15721 and config['expected_input_bytes']==1879160269,'fixed first-pass census')
 command=docs['command_template'];argv=list(command['argv']);need(len(argv)==9 and argv[-1]is None,'inert exact command template')
 argv[-1]=refs['request']['sha256']
 need(collection['schema']=='persistent_string_promotion_boundary_preparation_actual_tool_terminal_collection_v1','capture collection schema')
 adapted=dict(collection);adapted['schema']='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'
 failure_collection_helper(helper_source)(adapted,argv,outcome)
 need(collection['session_id']==85836 and len(collection['collections'])==2,'exact three actual tool returns')
 need(collection['start']==start and collection['collections']==[docs['poll1'],poll],'complete saved return joins')
 need(start['tool_result']['chunk_id']=='6441dd'and docs['poll1']['tool_result']['chunk_id']=='29201f'and poll['tool_result']['chunk_id']=='f02e9f','actual retained chunk identifiers')
 need(start['tool_result']['output']==''and poll['tool_result']['exit_code']==1,'actual empty start and failed terminal')
 cmd=docs['command_request'];need(cmd['tool']=='exec_command'and cmd['arguments']==start['arguments']and cmd['root_request']==descriptor(refs['request']),'exact command request');no_authority(cmd)
 need(set(outcome)==set(docs['terminal_contract']['successful_outcome_fields']),'closed outcome fields unchanged on failure')
 need(outcome['schema']=='persistent_string_promotion_boundary_preparation_outcome_v1','outcome schema')
 for k in FALSE_KEYS:need(outcome[k]is False,'failed outcome no authority '+k)
 need(integer(outcome['captured_input_count'])==15721 and integer(outcome['captured_input_bytes'])==1879160269,'complete recorded first pass')
 need(integer(outcome['second_full_read_count'])==integer(outcome['final_identity_check_count'])==0,'no second or final identity pass')
 need(outcome['full_production_prepare_returned']is False and outcome['fixed_outputs_complete']is False and outcome['failure_observation']is None,'prepare did not return; failure not a leaf-read observation')
 need(outcome['error']==config['expected_error']and outcome['error']['type']=='KeyError','exact failure type/message')
 need(type(outcome['traceback'])is str and sha(outcome['traceback'].encode())==config['expected_traceback_sha256'],'exact retained traceback')
 need('line 2196, in v13_generation7_template_argv' in outcome['traceback']and 'line 2299, in v13_generation7_collected_pair'in outcome['traceback']and 'line 610, in prepare'in outcome['traceback'],'exact preparation G7 template failure location')
 need(binding['input_refs'].get(config['previous_missing_dependency']['path'])==config['previous_missing_dependency']['sha256'],'prior missing dependency is now retained exactly')
 need(binding['input_refs'].get(refs['error_source']['path'])==refs['error_source']['sha256'],'current failing G7 source selected exactly')
 validate_recollection(config,docs)
 expected_files={'declared_input_refs':'declared','checked_input_refs':'checked','first-pass.jsonl':'first_journal','inventory':'inventory','metadata_capture':'metadata_capture','source_arguments':'source_arguments'}
 need(outcome['files']=={k:descriptor(refs[v])for k,v in expected_files.items()},'exact six persisted failure files; no H/result/second journal')
 need(outcome['declared_input_refs']==descriptor(refs['declared'])and outcome['root_request']==descriptor(refs['request']),'outcome refs')
 need(outcome['source_arguments']==[argv[5],argv[7],argv[8]],'actual runner arguments')
 pins=binding['input_refs'];need(type(pins)is dict and len(pins)==15721 and pins==docs['declared']==docs['checked'],'full declaration/check/binding maps')
 need(all(type(p)is str and p.startswith('/')and type(h)is str and len(h)==64 and all(x in '0123456789abcdef'for x in h)for p,h in pins.items()),'complete canonical hash map')
 inventory=docs['inventory'];need(type(inventory)is dict and set(inventory)==set(pins),'inventory exact domain')
 need(type(journal_raw)is bytes and journal_raw.endswith(b'\n'),'complete newline-terminated journal')
 rows=journal_raw.splitlines(keepends=True);need(len(rows)==15721,'full first journal row count')
 total=0
 for path,line in zip(sorted(pins),rows):
  inv=inventory[path];need(type(inv)is dict and set(inv)=={'path','expected_sha256','identity','ancestors'}and inv['path']==path and inv['expected_sha256']==pins[path],'closed inventory row')
  check_identity(inv['identity']);check_ancestors(inv['ancestors'],path)
  row=strict(line);need(canonical(row)==line,'exact compact first journal row encoding')
  size=inv['identity']['size'];check_observed(row,path,pins[path],size)
  need(row['identity']==inv['identity']and row['ancestors']==inv['ancestors'],'first observation matches inventory');total+=size
 need(total==1879160269,'full first journal byte total')
 need(request['schema']=='persistent_string_promotion_boundary_preparation_root_disposition_v1'and request['issuer']=='root','exact root request role');no_authority(request)
 for key,role in [('source','capture_source'),('binding','binding'),('materializer','materializer'),('runner_root_source_review','capture_root'),('materializer_root_source_review','materializer_root')]:need(request[key]==descriptor(refs[role]),'fixed request descriptor '+key)
 for role in ['capture_root','materializer_root']:
  review=docs[role];need(review['issuer']=='root'and review['source_review_passed']is True and review['blocking_findings']==[],'root source clearance '+role);no_authority(review)
 need(docs['capture_root']['checked_files'][refs['capture_source']['path']]==refs['capture_source']['sha256'],'capture source root pin')
 need(docs['materializer_root']['checked_files'][refs['materializer']['path']]==refs['materializer']['sha256'],'materializer source root pin')
 metadata=docs['metadata_capture'];need(type(metadata)is list and len(metadata)==6,'exact six metadata reads')
 for row,role in zip(metadata,['capture_source','request','capture_root','materializer_root','binding','materializer']):
  ref=refs[role];check_observed(row,ref['path'],ref['sha256'],ref['bytes'])
 source_args=docs['source_arguments'];need(source_args['argv']==outcome['source_arguments']and source_args['source']==descriptor(refs['capture_source']),'bootstrap argument/source joins');no_authority(source_args)
 ref=refs['capture_source'];check_observed(source_args['bootstrap_source_observation'],ref['path'],ref['sha256'],ref['bytes'])
 resource=docs['resource'];no_authority(resource);need(resource['compiler_admission']is False,'resource record no compiler admission')
 need(integer(resource['cgroup_limit_bytes'])-integer(resource['cgroup_current_bytes'])==integer(resource['cgroup_available_bytes']),'resource arithmetic')
 need(min(integer(resource['host_available_bytes']),resource['cgroup_available_bytes'])>=11*2**30 and integer(resource['disk_free_bytes'])>=4*2**30,'unchanged observed issuer resource admission')
 receipt=docs['issue_receipt'];need(receipt['tool']=='exec_command'and type(receipt['result']['exit_code'])is int and receipt['result']['exit_code']==0 and 'session_id'not in receipt['result'],'synchronous actual issuer receipt')
 issuer_args=receipt['arguments'];need(set(issuer_args)=={'cmd','workdir','max_output_tokens'}and issuer_args['workdir']==ROOT,'closed actual issuer dispatch fields')
 expected_issuer_argv=['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B',refs['issuer']['path'],'--root-source-review-sha256',refs['capture_root']['sha256']]
 need(issuer_args['cmd']==shlex.join(expected_issuer_argv),'exact reviewed issuer invocation')
 integer(issuer_args['max_output_tokens'],1)
 issued=strict(receipt['result']['output'].encode());need(issued['resource']==resource and issued['root_request']==descriptor(refs['request'])and issued['command_request_path']==refs['command_request']['path'],'issuer output joins');no_authority(issued)
 quiet=docs['quiescence'];need(set(quiet)==set('schema issuer recorded_utc explicit_quiescent_agent_pairs last_ordinary_job_session_id root_other_proof_or_capture_session_running fresh_physical_process_absence_claim declaration checked_source_admission_pins proof_acceptance full_port_complete'.split()),'closed actual source-writer quiescence schema')
 need(quiet['schema']=='promotion_v13_root_source_writer_quiescence_v1'and quiet['issuer']=='root'and type(quiet['last_ordinary_job_session_id'])is int and quiet['last_ordinary_job_session_id']==87576,'recorded source-writer quiescence role/history');no_authority(quiet)
 need(quiet['fresh_physical_process_absence_claim']is False and quiet['root_other_proof_or_capture_session_running']is False,'recorded declarations; no physical process-absence claim')
 need(quiet['explicit_quiescent_agent_pairs']==config['expected_recorded_quiescent_agent_pairs']and quiet['declaration']==config['expected_recorded_quiescence_declaration'],'exact recorded writer pairs and declaration')
 need(quiet['checked_source_admission_pins']==config['expected_recorded_source_admission_pins'],'exact declared source-admission pin map')
 for role in ['issuer','capture_root']:need(quiet['checked_source_admission_pins'][refs[role]['path']]==refs[role]['sha256'],'recorded quiescence known input pin '+role)
 need(utc(quiet['recorded_utc'])<=utc(resource['recorded_utc'])<=utc(request['issued_utc'])<=utc(outcome['started_utc'])<=utc(outcome['finished_utc'])<=utc(poll['recorded_utc'])<=utc(collection['recorded_utc']),'actual chronology')
 need(max(utc(docs[k]['recorded_utc'])for k in ['binding','capture_root','materializer_root'])<=utc(request['issued_utc']),'request after source and binding records')
 return {'first_pass_metadata_verified':True,'captured_input_count':15721,'captured_input_bytes':1879160269,'second_full_read_count':0,'final_identity_check_count':0,'actual_tool_session':85836,'actual_tool_terminal_exit_code':1,'exact_traceback_verified':True,'failure_kind':'v13_generation7_template_missing_source_root_key','error_source':descriptor(refs['error_source']),'prior_missing_dependency_present_in_binding':True,'fresh_retained_collection_used':True,'original_actual_returns_preserved':True,'output_absence_checked':False,'actual_full_preparation_accepted':False,'current_physical_identity_accepted':False,'physical_payload_reread_performed':False,'current_process_absence_observed':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
def validate_metadata(config,metadata):
 need(type(metadata)is dict and set(metadata)=={r['path']for r in config['refs'].values()},'closed finite metadata map')
 need(sum(len(b)for b in metadata.values())<=128*2**20,'metadata aggregate cap')
 for ref in config['refs'].values():
  b=metadata[ref['path']];need(type(b)is bytes and len(b)==ref['bytes']<=16*2**20 and sha(b)==ref['sha256'],'exact bounded authenticated metadata')
 docs={k:strict(metadata[v['path']])for k,v in config['refs'].items()if v['path'].endswith('.json')}
 return validate_documents(config,docs,metadata[config['refs']['first_journal']['path']],metadata[config['refs']['collection_helper']['path']])
def main():
 parser=argparse.ArgumentParser();parser.add_argument('--source-sha256',required=True);a=parser.parse_args()
 need(sys.flags.isolated and sys.dont_write_bytecode,'isolated bytecode-free root validator')
 need(Path(__file__)==HERE/'validate_failure.draft02.py','fixed reviewed validator path');read_fixed(str(Path(__file__)),a.source_sha256,limit=65536)
 inputs_raw=read_fixed(str(INPUTS),INPUTS_SHA,INPUTS_BYTES,limit=65536);config=strict(inputs_raw)
 metadata={}
 for ref in config['refs'].values():
  metadata[ref['path']]=read_fixed(ref['path'],ref['sha256'],ref['bytes'])
 facts=validate_metadata(config,metadata)
 stamp=datetime.datetime.now(datetime.timezone.utc).isoformat();need(utc(config and strict(metadata[config['refs']['collection']['path']])['recorded_utc'])<=utc(stamp),'review after actual collection')
 record={'schema':'promotion_v13_retry_capture_root_failure_disposition_v2','issuer':'root','recorded_utc':stamp,'checked_files':{p:sha(b)for p,b in sorted(metadata.items())},'validator':{'path':str(Path(__file__)),'sha256':a.source_sha256},'fixed_metadata_inputs':{'path':str(INPUTS),'sha256':INPUTS_SHA},'output_absence_checked':False,'absence_scope':'No output-path, process-absence or selected-payload identity observation is performed.','failure_metadata_review_passed':True,'blocking_findings':[],**facts}
 p=Path(config['future_root_failure_record']);raw=(json.dumps(record,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(raw)
 print(json.dumps({'root_failure_disposition':{'path':str(p),'sha256':sha(raw)},'actual_tool_session':85836,'actual_tool_terminal_exit_code':1,'first_pass_metadata_verified':True,'actual_full_preparation_accepted':False,'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
