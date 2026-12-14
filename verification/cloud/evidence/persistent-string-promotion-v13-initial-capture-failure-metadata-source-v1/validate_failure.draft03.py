"""Root-only failed-capture metadata validation; never opens selected payloads."""
import argparse,ast,datetime,hashlib,json,math,shlex,stat,sys
from pathlib import Path
ROOT='/workspace/conleche-to-hol-rocq';C=Path(ROOT)/'verification/cloud'
HERE=C/'evidence/persistent-string-promotion-v13-initial-capture-failure-metadata-source-v1'
INPUTS=HERE/'INPUTS.json';INPUTS_SHA='1c59012d30c89c4378b044d3b3f4d108e968e5b4eebd631d49e69cfb8be0255e'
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
def validate_documents(config,docs,journal_raw,helper_source):
 """Pure semantic checks, for source review/fictional tests; no file reads."""
 refs=config['refs'];outcome=docs['outcome'];collection=docs['collection'];start=docs['start'];poll=docs['poll'];request=docs['request'];binding=docs['binding']
 no_authority(config);need(config['execution_authorization']is False,'fixed source-only inputs')
 need(config['expected_session']==47763 and type(config['expected_exit_code'])is int and config['expected_exit_code']==1,'fixed failed actual run')
 need(config['expected_input_count']==15714 and config['expected_input_bytes']==1879111469,'fixed first-pass census')
 command=docs['command_template'];argv=list(command['argv']);need(len(argv)==9 and argv[-1]is None,'inert exact command template')
 argv[-1]=refs['request']['sha256']
 need(collection['schema']=='persistent_string_promotion_boundary_preparation_actual_tool_terminal_collection_v1','capture collection schema')
 adapted=dict(collection);adapted['schema']='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'
 failure_collection_helper(helper_source)(adapted,argv,outcome)
 need(collection['session_id']==47763 and len(collection['collections'])==1,'exact two actual tool returns')
 need(collection['start']==start and collection['collections'][0]==poll,'complete saved return joins')
 need(start['tool_result']['chunk_id']=='6ec702'and poll['tool_result']['chunk_id']=='254d17','actual retained chunk identifiers')
 need(start['tool_result']['output']==''and poll['tool_result']['exit_code']==1,'actual empty start and failed terminal')
 cmd=docs['command_request'];need(cmd['tool']=='exec_command'and cmd['arguments']==start['arguments']and cmd['root_request']==descriptor(refs['request']),'exact command request');no_authority(cmd)
 need(set(outcome)==set(docs['terminal_contract']['successful_outcome_fields']),'closed outcome fields unchanged on failure')
 need(outcome['schema']=='persistent_string_promotion_boundary_preparation_outcome_v1','outcome schema')
 for k in FALSE_KEYS:need(outcome[k]is False,'failed outcome no authority '+k)
 need(integer(outcome['captured_input_count'])==15714 and integer(outcome['captured_input_bytes'])==1879111469,'complete recorded first pass')
 need(integer(outcome['second_full_read_count'])==integer(outcome['final_identity_check_count'])==0,'no second or final identity pass')
 need(outcome['full_production_prepare_returned']is False and outcome['fixed_outputs_complete']is False and outcome['failure_observation']is None,'prepare did not return; failure not a leaf-read observation')
 need(outcome['error']==config['expected_error']and outcome['error']['type']=='ValueError','exact failure type/message')
 need(type(outcome['traceback'])is str and sha(outcome['traceback'].encode())==config['expected_traceback_sha256'],'exact retained traceback')
 need('line 2032, in _v13_verify_current_recipe' in outcome['traceback']and 'line 597, in prepare'in outcome['traceback'],'exact preparation migration failure location')
 need(config['missing_input_path']not in binding['input_refs'],'named dependency absent in selected binding')
 expected_files={'declared_input_refs':'declared','checked_input_refs':'checked','first-pass.jsonl':'first_journal','inventory':'inventory','metadata_capture':'metadata_capture','source_arguments':'source_arguments'}
 need(outcome['files']=={k:descriptor(refs[v])for k,v in expected_files.items()},'exact six persisted failure files; no H/result/second journal')
 need(outcome['declared_input_refs']==descriptor(refs['declared'])and outcome['root_request']==descriptor(refs['request']),'outcome refs')
 need(outcome['source_arguments']==[argv[5],argv[7],argv[8]],'actual runner arguments')
 pins=binding['input_refs'];need(type(pins)is dict and len(pins)==15714 and pins==docs['declared']==docs['checked'],'full declaration/check/binding maps')
 need(all(type(p)is str and p.startswith('/')and type(h)is str and len(h)==64 and all(x in '0123456789abcdef'for x in h)for p,h in pins.items()),'complete canonical hash map')
 inventory=docs['inventory'];need(type(inventory)is dict and set(inventory)==set(pins),'inventory exact domain')
 need(type(journal_raw)is bytes and journal_raw.endswith(b'\n'),'complete newline-terminated journal')
 rows=journal_raw.splitlines(keepends=True);need(len(rows)==15714,'full first journal row count')
 total=0
 for path,line in zip(sorted(pins),rows):
  inv=inventory[path];need(type(inv)is dict and set(inv)=={'path','expected_sha256','identity','ancestors'}and inv['path']==path and inv['expected_sha256']==pins[path],'closed inventory row')
  check_identity(inv['identity']);check_ancestors(inv['ancestors'],path)
  row=strict(line);need(canonical(row)==line,'exact compact first journal row encoding')
  size=inv['identity']['size'];check_observed(row,path,pins[path],size)
  need(row['identity']==inv['identity']and row['ancestors']==inv['ancestors'],'first observation matches inventory');total+=size
 need(total==1879111469,'full first journal byte total')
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
 issuer_args=receipt['arguments'];need(set(issuer_args)=={'cmd','workdir','yield_time_ms','max_output_tokens'}and issuer_args['workdir']==ROOT,'closed actual issuer dispatch fields')
 expected_issuer_argv=['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B',refs['issuer']['path'],'--root-source-review-sha256',refs['capture_root']['sha256']]
 need(issuer_args['cmd']==shlex.join(expected_issuer_argv),'exact reviewed issuer invocation')
 integer(issuer_args['yield_time_ms'],1);integer(issuer_args['max_output_tokens'],1)
 issued=strict(receipt['result']['output'].encode());need(issued['resource']==resource and issued['root_request']==descriptor(refs['request'])and issued['command_request_path']==refs['command_request']['path'],'issuer output joins');no_authority(issued)
 quiet=docs['quiescence'];need(quiet['issuer']=='root'and quiet['physical_process_scan_performed']is False and quiet['last_ordinary_proof_audit_or_archive_session']==87576,'recorded quiescence scope');no_authority(quiet)
 need(quiet['root_control_file_writes_only_during_capture']is True,'only root control writes during capture')
 for key in FALSE_KEYS:need(quiet[key]is False,'quiescence record no authority '+key)
 need(utc(quiet['recorded_utc'])<=utc(resource['recorded_utc'])<=utc(request['issued_utc'])<=utc(outcome['started_utc'])<=utc(outcome['finished_utc'])<=utc(poll['recorded_utc'])<=utc(collection['recorded_utc']),'actual chronology')
 need(max(utc(docs[k]['recorded_utc'])for k in ['binding','capture_root','materializer_root'])<=utc(request['issued_utc']),'request after source and binding records')
 return {'first_pass_metadata_verified':True,'captured_input_count':15714,'captured_input_bytes':1879111469,'second_full_read_count':0,'final_identity_check_count':0,'actual_tool_session':47763,'actual_tool_terminal_exit_code':1,'exact_traceback_verified':True,'missing_input_path':config['missing_input_path'],'actual_full_preparation_accepted':False,'current_physical_identity_accepted':False,'physical_payload_reread_performed':False,'current_process_absence_observed':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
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
 need(sha(Path(__file__).read_bytes())==a.source_sha256,'exact reviewed failure validator')
 inputs_raw=INPUTS.read_bytes();need(sha(inputs_raw)==INPUTS_SHA,'exact finite metadata input manifest');config=strict(inputs_raw)
 metadata={}
 for ref in config['refs'].values():
  p=Path(ref['path']);need(p.is_relative_to(C)and p.is_file()and not p.is_symlink(),'finite metadata-only path')
  need(p.stat().st_size==ref['bytes']<=16*2**20,'pre-read exact metadata size');metadata[str(p)]=p.read_bytes()
 facts=validate_metadata(config,metadata)
 absent=[]
 for name in config['absent_output_paths']:
  p=Path(name)
  try:p.lstat()
  except FileNotFoundError:absent.append(name)
  else:raise ValueError('unexpected output path exists: '+name)
 stamp=datetime.datetime.now(datetime.timezone.utc).isoformat();need(utc(config and strict(metadata[config['refs']['collection']['path']])['recorded_utc'])<=utc(stamp),'review after actual collection')
 record={'schema':'promotion_v13_initial_capture_root_failure_disposition_v1','issuer':'root','recorded_utc':stamp,'checked_files':{p:sha(b)for p,b in sorted(metadata.items())},'validator':{'path':str(Path(__file__)),'sha256':a.source_sha256},'fixed_metadata_inputs':{'path':str(INPUTS),'sha256':INPUTS_SHA},'observed_absent_output_paths':absent,'absence_scope':'Four fixed failed-generation output paths only; not process absence or selected payload identity.','failure_metadata_review_passed':True,'blocking_findings':[],**facts}
 p=Path(config['future_root_failure_record']);raw=(json.dumps(record,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(raw)
 print(json.dumps({'root_failure_disposition':{'path':str(p),'sha256':sha(raw)},'actual_tool_session':47763,'actual_tool_terminal_exit_code':1,'first_pass_metadata_verified':True,'actual_full_preparation_accepted':False,'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
