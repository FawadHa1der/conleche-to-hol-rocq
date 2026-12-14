"""Independent source review using wholly fictional capture metadata in memory."""
import ast,copy,hashlib,json,shlex,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';A=C/'evidence/persistent-string-promotion-v13-initial-capture-failure-metadata-source-v1';O=Path(__file__).parent
checked={};checks=[]
def need(v,label):
 assert v,label
 checks.append(label)
def raw(p,h):
 p=Path(p);b=p.read_bytes();need(p.is_relative_to(C)and hashlib.sha256(b).hexdigest()==h,'exact source metadata '+p.name);checked[str(p)]=h;return b
def digest(b):return hashlib.sha256(b).hexdigest()
def compact(d):return(json.dumps(d,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
source_path=A/'validate_failure.draft02.py';source=raw(source_path,'e959ce45733ce892ce81054e9d91f4fcc00c7c0a49930c07a96da4a3efab5832')
old=raw(A/'validate_failure.py','77b9edb187bc8eef652a05317e2e427838ddd6d689288b6bc4c11dc67ea6a240')
inputs=raw(A/'INPUTS.json','1c59012d30c89c4378b044d3b3f4d108e968e5b4eebd631d49e69cfb8be0255e')
helper=raw(C/'evidence/hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
need(bool(sys.flags.isolated and sys.dont_write_bytecode),'isolated bytecode-free review')
expected=old.decode().replace("config['expected_session']==47763 and config['expected_exit_code']==1","config['expected_session']==47763 and type(config['expected_exit_code'])is int and config['expected_exit_code']==1").replace("receipt['tool']=='exec_command'and receipt['result']['exit_code']==0","receipt['tool']=='exec_command'and type(receipt['result']['exit_code'])is int and receipt['result']['exit_code']==0")
need(source.decode()==expected,'exact two type checks are only byte changes')
tree=ast.parse(source)
for n in tree.body:
 if isinstance(n,ast.FunctionDef)and n.name in ['validate_documents','validate_metadata','failure_collection_helper','check_identity','check_ancestors','check_observed','strict']:
  for call in [x for x in ast.walk(n)if isinstance(x,ast.Call)]:
   if isinstance(call.func,ast.Attribute):need(call.func.attr not in ['read_bytes','read_text','open','stat','lstat','write_bytes','mkdir','unlink','prepare','materialize','create_owner','make_provider'],'pure API excludes I/O and runtime consumer '+n.name+'.'+call.func.attr)
main=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='main');main_text=ast.get_source_segment(source.decode(),main)
need("sha(inputs_raw)==INPUTS_SHA"in main_text and "sha(Path(__file__).read_bytes())==a.source_sha256"in main_text,'root main binds source and fixed finite inputs')
need("p.stat().st_size==ref['bytes']<=16*2**20"in main_text and "with p.open('xb')"in main_text,'pre-read per-metadata cap and exclusive failure output')
need("for name in config['absent_output_paths']"in main_text and "p.lstat()"in main_text,'only fixed absent-output paths observed by root main')
ns={'__name__':'_fictional_failure_validator_review','__file__':str(source_path)};exec(compile(source,str(source_path),'exec'),ns)
oldns={'__name__':'_fictional_old_failure_validator','__file__':str(A/'validate_failure.py')};exec(compile(old,str(A/'validate_failure.py'),'exec'),oldns)
T='2000-01-01T00:00:00+00:00';N=15714;P=1879111469
ref_roles=list(json.loads(inputs)['refs'])
refs={role:{'path':str(C/'fictional'/((role+'.py')if role in ['capture_source','materializer','issuer','migration','collection_helper']else role+'.json')),'sha256':hashlib.sha256(role.encode()).hexdigest(),'bytes':100}for role in ref_roles}
def desc(role):return {k:refs[role][k]for k in ['path','sha256']}
def ident(size,ino=7):return dict(mode=stat.S_IFREG|0o644,uid=1000,gid=1000,dev=9,ino=ino,nlink=1,size=size,mtime_ns=10,ctime_ns=10)
def ancestors(path):return{str(p):dict(mode=stat.S_IFDIR|0o755,dev=9,ino=100000+i,nlink=2)for i,p in enumerate(Path(path).parents)}
def observed(role):
 ref=refs[role];return dict(path=ref['path'],expected_sha256=ref['sha256'],observed_sha256=ref['sha256'],bytes_observed=ref['bytes'],completed=True,identity=ident(ref['bytes']),ancestors=ancestors(ref['path']),error=None)
pins={};inventory={};lines=[];q,rem=divmod(P,N)
for i in range(N):
 p=str(R/('x%05d'%i));h='%064x'%i;size=q+(i<rem);identity=ident(size,i+1);parents=ancestors(p);pins[p]=h
 inventory[p]=dict(path=p,expected_sha256=h,identity=identity,ancestors=parents)
 lines.append(compact(dict(path=p,expected_sha256=h,observed_sha256=h,bytes_observed=size,completed=True,identity=identity,ancestors=parents,error=None)))
journal=b''.join(lines)
argv=['/fictional/python','-I','-B','-c','fictional inert loader',refs['capture_source']['path'],refs['capture_source']['sha256'],refs['capture_source']['sha256'],None]
outcome={'schema':'persistent_string_promotion_boundary_preparation_outcome_v1','started_utc':T,'finished_utc':T,'captured_input_count':N,'captured_input_bytes':P,'second_full_read_count':0,'final_identity_check_count':0,'full_production_prepare_returned':False,'fixed_outputs_complete':False,'failure_observation':None,'error':{'type':'ValueError','message':'wholly fictional missing dependency'},'traceback':'fictional traceback: line 2032, in _v13_verify_current_recipe; line 597, in prepare','declared_input_refs':desc('declared'),'root_request':desc('request'),'source_arguments':[argv[5],argv[7],refs['request']['sha256']],**{k:False for k in ns['FALSE_KEYS']}}
outcome['files']={k:desc(v)for k,v in {'declared_input_refs':'declared','checked_input_refs':'checked','first-pass.jsonl':'first_journal','inventory':'inventory','metadata_capture':'metadata_capture','source_arguments':'source_arguments'}.items()}
runargv=list(argv);runargv[-1]=refs['request']['sha256']
start={'tool':'exec_command','arguments':{'cmd':shlex.join(runargv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':12000},'tool_result':{'chunk_id':'6ec702','session_id':47763,'output':'','wall_time_seconds':1.0,'original_token_count':0}}
poll={'tool':'write_stdin','arguments':{'session_id':47763,'chars':'','yield_time_ms':1000,'max_output_tokens':12000},'tool_result':{'chunk_id':'254d17','exit_code':1,'output':compact(outcome).decode(),'wall_time_seconds':0.0,'original_token_count':1},'recorded_utc':T}
collection={'schema':'persistent_string_promotion_boundary_preparation_actual_tool_terminal_collection_v1','recorded_utc':T,'session_id':47763,'start':start,'collections':[poll],'tool':poll['tool'],'arguments':poll['arguments'],'tool_result':poll['tool_result'],'direct_tool_terminal_collected':True,'proof_acceptance':False,'full_port_complete':False}
request={'schema':'persistent_string_promotion_boundary_preparation_root_disposition_v1','issuer':'root','issued_utc':T,'proof_acceptance':False,'full_port_complete':False}
request.update({k:desc(v)for k,v in [('source','capture_source'),('binding','binding'),('materializer','materializer'),('runner_root_source_review','capture_root'),('materializer_root_source_review','materializer_root')]})
reviews={role:{'issuer':'root','recorded_utc':T,'source_review_passed':True,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False,'checked_files':{refs[src]['path']:refs[src]['sha256']}}for role,src in [('capture_root','capture_source'),('materializer_root','materializer')]}
resource={'compiler_admission':False,'proof_acceptance':False,'full_port_complete':False,'recorded_utc':T,'cgroup_limit_bytes':32*2**30,'cgroup_current_bytes':2**30,'cgroup_available_bytes':31*2**30,'host_available_bytes':32*2**30,'disk_free_bytes':8*2**30}
issued={'resource':resource,'root_request':desc('request'),'command_request_path':refs['command_request']['path'],'proof_acceptance':False,'full_port_complete':False}
docs={'outcome':outcome,'collection':collection,'start':start,'poll':poll,'request':request,'binding':{'input_refs':pins,'recorded_utc':T},'command_template':{'argv':argv},'command_request':{'tool':'exec_command','arguments':start['arguments'],'root_request':desc('request'),'proof_acceptance':False,'full_port_complete':False},'terminal_contract':{'successful_outcome_fields':list(outcome)},'declared':pins,'checked':pins,'inventory':inventory,'metadata_capture':[observed(r)for r in ['capture_source','request','capture_root','materializer_root','binding','materializer']],'source_arguments':{'argv':outcome['source_arguments'],'source':desc('capture_source'),'bootstrap_source_observation':observed('capture_source'),'proof_acceptance':False,'full_port_complete':False},'resource':resource,'issue_receipt':{'tool':'exec_command','result':{'exit_code':0,'output':compact(issued).decode()}},'quiescence':{'issuer':'root','recorded_utc':T,'physical_process_scan_performed':False,'last_ordinary_proof_audit_or_archive_session':87576,'proof_acceptance':False,'full_port_complete':False},**reviews}
config={'refs':refs,'proof_acceptance':False,'full_port_complete':False,'execution_authorization':False,'expected_session':47763,'expected_exit_code':1,'expected_input_count':N,'expected_input_bytes':P,'expected_error':outcome['error'],'expected_traceback_sha256':digest(outcome['traceback'].encode()),'missing_input_path':str(R/'fictional-absent')}
def run(cfg=config,ds=docs,j=journal,mod=ns):return mod['validate_documents'](cfg,ds,j,helper)
result=run();need(result['first_pass_metadata_verified']is True and result['actual_full_preparation_accepted']is False,'complete wholly fictional failed-capture fixture passes metadata checks only')
need(result==run(mod=oldns),'valid fixture unchanged by selected two type checks')
def refuse(fn,label):
 try:fn()
 except (ValueError,KeyError,TypeError,AssertionError):need(True,label);return
 raise AssertionError('accepted '+label)
cfg=dict(config);cfg['expected_exit_code']=True
need(run(cfg=cfg,mod=oldns)['first_pass_metadata_verified']is True,'old draft accepted boolean expected exit')
refuse(lambda:run(cfg=cfg),'selected rejects boolean expected exit')
ds=dict(docs);ds['issue_receipt']=copy.deepcopy(docs['issue_receipt']);ds['issue_receipt']['result']['exit_code']=False
need(run(ds=ds,mod=oldns)['first_pass_metadata_verified']is True,'old draft accepted boolean issuer exit')
refuse(lambda:run(ds=ds),'selected rejects boolean issuer exit')
for field,value in [('captured_input_count',True),('captured_input_bytes',False),('second_full_read_count',1),('final_identity_check_count',1),('full_production_prepare_returned',True),('fixed_outputs_complete',True),('proof_acceptance',True),('full_port_complete',True),('traceback','different traceback')]:
 ds=dict(docs);oc=dict(outcome);oc[field]=value;po=copy.deepcopy(poll);po['tool_result']['output']=compact(oc).decode();co=copy.deepcopy(collection);co['collections']=[po];co['tool_result']=po['tool_result'];ds.update(outcome=oc,poll=po,collection=co)
 refuse(lambda ds=ds:run(ds=ds),'reject forged outcome '+field)
refuse(lambda:run(j=journal[:-1]),'reject journal missing trailing newline')
refuse(lambda:run(j=b''.join(lines[:-1])),'reject journal omission')
refuse(lambda:run(j=lines[1]+lines[0]+b''.join(lines[2:])),'reject reordered first-pass rows')
for change,label in [(lambda d:d.update(completed=False),'failed row'),(lambda d:d.update(bytes_observed=True),'boolean observed bytes'),(lambda d:d.update(observed_sha256='f'*64),'wrong observed digest'),(lambda d:d['identity'].update(nlink=2),'hardlinked identity')]:
 row=json.loads(lines[0]);change(row);bad=compact(row)+b''.join(lines[1:]);refuse(lambda bad=bad:run(j=bad),'reject '+label)
ds=dict(docs);ds['checked']={};refuse(lambda:run(ds=ds),'reject incomplete checked map')
ds=dict(docs);ds['resource']={**resource,'cgroup_available_bytes':0};refuse(lambda:run(ds=ds),'reject contradictory resource arithmetic')
for value in [b'{"x":1,"x":2}',b'{"x":NaN}',b'{"x":1e999}']:refuse(lambda value=value:ns['strict'](value),'reject non-strict JSON '+value.decode())
refuse(lambda:ns['validate_metadata'](config,{}),'reject incomplete metadata buffer domain')
raw(Path(__file__),digest(Path(__file__).read_bytes()))
review={'schema':'promotion_v13_initial_capture_failure_validator_independent_source_review_v1','reviewer':'/root/capture_phase_recovery/phase_peer','source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'selected_source':{'path':str(source_path),'sha256':digest(source)},'check_count':len(checks),'checks':checks,'wholly_fictional_first_pass_rows':N,'wholly_fictional_total_bytes_field':P,'actual_output_metadata_opened':False,'actual_validator_invoked':False,'selected_payload_or_provider_or_consumer_called':False,'root_disposition_issued':False,'two_type_gap_counterexamples_old_accept_new_reject':True,'full11_helper_only_terminal_exit_predicate_adapted':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'review.json'
with p.open('x')as f:json.dump(review,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'review':{'path':str(p),'sha256':digest(p.read_bytes())},'check_count':len(checks),'full_port_complete':False},sort_keys=True))
