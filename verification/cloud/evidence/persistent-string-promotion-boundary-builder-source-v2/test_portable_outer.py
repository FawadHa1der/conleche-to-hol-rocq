"""True-buffer portable outer component tests; never an actual boundary run.

Frozen pure predicates and complete tool-collection validation run unchanged.
Only source files and explicitly fictional bytes are read; no validator spies.
"""
import ast,base64,builtins,copy,hashlib,io,json,os,shlex,socket,subprocess
from pathlib import Path

HERE=Path(__file__).resolve().parent
source=(HERE/'materialize_boundary.py').read_bytes()
B={'__name__':'_portable_outer_components'};exec(compile(source,str(HERE/'materialize_boundary.py'),'exec'),B)
buffers={p:Path(p).read_bytes()for p,h in B['SOURCES'].values()}
for p,h in B['SOURCES'].values():assert hashlib.sha256(buffers[p]).hexdigest()==h
pins={p:hashlib.sha256(raw).hexdigest()for p,raw in buffers.items()}
memory=B['Memory'](pins,buffers);checked=B['modules'](memory)
factory,w,fields=B['portable_pure'](memory)
outer,h=B['portable_outer_pure'](memory,w,checked,{})
cases=[]
def check(v):
 if not v:raise AssertionError('fictional component assertion')
def yes(name,f):f();cases.append({'name':name,'expected':'pass','passed':True})
def no(name,f):
 try:f()
 except (ValueError,TypeError,KeyError,RuntimeError):cases.append({'name':name,'expected':'refuse','passed':True});return
 raise AssertionError('unexpected component acceptance: '+name)
def when(n):return '2035-01-01T00:00:%02d+00:00'%n
def put(values,path,value):
 raw=value if type(value)is bytes else B['encode'](value);values[path]=raw
 return {'path':path,'sha256':hashlib.sha256(raw).hexdigest()}
def supplied(values):return B['Memory']({p:hashlib.sha256(raw).hexdigest()for p,raw in values.items()},values)

def collection_fixture(change=None):
 values=dict(buffers);template=json.loads(values[B['ref']('portable_outer_template')['path']])
 argv=list(template['argv']);argv[-1]='a'*64
 outcome={'root_disposition':{'path':str(outer['REVIEW']),'sha256':'a'*64},'fictional_only':True}
 recipe={'runner_command_argv':['fictional-runner']};start={'command_argv':['fictional-runner'],'cwd':B['ROOT']}
 initial={'tool':'exec_command','arguments':{'cmd':shlex.join(argv),'workdir':B['ROOT'],'max_output_tokens':1000,'yield_time_ms':1000},
  'tool_result':{'chunk_id':'fictional-start','wall_time_seconds':0.1,'original_token_count':0,'output':'','session_id':991}}
 terminal={'tool':'write_stdin','arguments':{'session_id':991,'chars':'','max_output_tokens':1000,'yield_time_ms':1000},
  'tool_result':{'chunk_id':'fictional-terminal','wall_time_seconds':0.1,'original_token_count':20,
    'output':checked['post']['canon'](outcome)+'\n','exit_code':0},'recorded_utc':when(20)}
 collection={'schema':'hol_remaining100_success_portable_actual_tool_terminal_collection_v1','recorded_utc':when(21),
  'session_id':991,'start':initial,'collections':[terminal],'direct_tool_terminal_collected':True,
  'proof_acceptance':False,'full_port_complete':False,**{k:copy.deepcopy(terminal[k])for k in ('tool','arguments','tool_result')}}
 job={'collection_schema':collection['schema'],'outcome_schema':'hol_remaining100_success_portable_outer_outcome_v1'}
 if change:change(collection,start,job)
 job['collection']=put(values,B['E']+'/hol-remaining100-success-portable-root-launch-v2/tool-terminal-collection.json',collection)
 B['portable_collection'](supplied(values),job,start,outcome,recipe,checked['post'])

def terminal_fixture(change=None):
 values={};attempt=B['ROOT']+'/verification/cloud/evidence/FICTIONAL-decoder-jobs/20350101T000000-'+'a'*32
 report={'attempt':attempt,'status':'command_passed_not_proof_accepted','failure':None}
 raw=B['encode'](report);path=str(outer['OUT']/'runner-combined-output.bin');ref=put(values,path,raw)
 outcome={'runner_combined_output':{**ref,'exists':True,'byte_count':len(raw),'encoding':'base64','data':base64.b64encode(raw).decode()},
  'direct_tool_terminal_collected':False,'root_terminal_verification':None}
 job={'receipt_refs':[{'path':attempt+'/receipt.json','sha256':'b'*64}]}
 recipe={'job_evidence_root':str(B['Path'](attempt).parent)}
 receipt={'status':'command_passed_not_proof_accepted','failure':None}
 if change:change(outcome,job,receipt)
 B['portable_runner_terminal'](supplied(values),job,outcome,recipe,receipt,outer)

def tests():
 yes('frozen pure outer history admission receipt predicates present',lambda:check(all(k in outer for k in ('validate_history','validate_disposition','validate_receipt'))))
 yes('pure outer excludes main dispatch and filesystem collection',lambda:check(all(k not in outer for k in ('main','helpers','checked','fresh_absence','process_identity','collect_receipt'))))
 yes('history helper excludes live process scanner',lambda:check('scan_groups'not in h and 'parse_fresh_proc_stat'in h))
 yes('full source collection accepts true-hash fictional complete calls',collection_fixture)
 mutations={
  'wrong collection schema':lambda c,s,j:c.update(schema='other'),
  'wrong job schema':lambda c,s,j:j.update(collection_schema='other'),
  'wrong outcome schema':lambda c,s,j:j.update(outcome_schema='other'),
  'extra collection field':lambda c,s,j:c.update(extra=True),
  'missing complete direct terminal':lambda c,s,j:c.update(direct_tool_terminal_collected=False),
  'wrong exact dispatch':lambda c,s,j:c['start']['arguments'].update(cmd='fictional-other'),
  'wrong dispatch cwd':lambda c,s,j:c['start']['arguments'].update(workdir='/tmp'),
  'terminal omitted':lambda c,s,j:c.update(collections=[]),
  'start session altered':lambda c,s,j:c['start']['tool_result'].update(session_id=992),
  'early exit injected':lambda c,s,j:c['start']['tool_result'].update(exit_code=0),
  'top terminal differs':lambda c,s,j:c['tool_result'].update(output='{}\n'),
  'poll stdout differs':lambda c,s,j:c['collections'][0]['tool_result'].update(output='{}\n'),
  'terminal session retained':lambda c,s,j:c['collections'][0]['tool_result'].update(session_id=991),
  'boolean elapsed value':lambda c,s,j:c['collections'][0]['tool_result'].update(wall_time_seconds=True),
  'negative token metadata':lambda c,s,j:c['collections'][0]['tool_result'].update(original_token_count=-1),
  'wrong exact runner':lambda c,s,j:s.update(command_argv=['different']),
  'wrong launch cwd':lambda c,s,j:s.update(cwd='/tmp'),
  'proof authority':lambda c,s,j:c.update(proof_acceptance=True),
 }
 for name,change in mutations.items():no(name,lambda change=change:collection_fixture(change))
 yes('true-hash runner transcript binds exact fictional receipt attempt',terminal_fixture)
 for name,change in {
  'transcript path substitution':lambda o,j,r:o['runner_combined_output'].update(path=B['E']+'/different'),
  'transcript omitted':lambda o,j,r:o['runner_combined_output'].update(exists=False),
  'transcript byte count boolean':lambda o,j,r:o['runner_combined_output'].update(byte_count=True),
  'transcript altered count':lambda o,j,r:o['runner_combined_output'].update(byte_count=1),
  'transcript base64 altered':lambda o,j,r:o['runner_combined_output'].update(data='eA=='),
  'transcript extra field':lambda o,j,r:o['runner_combined_output'].update(extra=True),
  'receipt different attempt':lambda o,j,r:j['receipt_refs'][0].update(path=B['E']+'/another/receipt.json'),
  'receipt status disagrees':lambda o,j,r:r.update(status='command_failed'),
  'receipt failure disagrees':lambda o,j,r:r.update(failure='fictional error'),
  'persisted outer claims tool collection':lambda o,j,r:o.update(direct_tool_terminal_collected=True),
  'persisted outer claims root terminal':lambda o,j,r:o.update(root_terminal_verification={}),
 }.items():no(name,lambda change=change:terminal_fixture(change))
 no('complete decoder source checked map cannot be elided',lambda:B['portable_source_reviews'](memory))
 legacy,guard=B['retained_pure_functions'](memory,checked['post'])
 yes('extracted guard finite float parser has complete globals',lambda:check(guard['strict_json'](b'{"x":1.5}')=={'x':1.5}))

saved=[]
def denied(*a,**k):raise AssertionError('forbidden I/O/process/network in pure source tests')
for obj,names in [(builtins,['open']),(io,['open']),(os,['open','stat','lstat','scandir','listdir','readlink','getenv','system','fork']),
 (Path,['open','read_bytes','read_text','write_bytes','write_text','resolve','stat','lstat','iterdir','mkdir']),
 (subprocess,['Popen','run','call','check_output','check_call']),(socket,['socket','create_connection'])]:
 for name in names:
  if hasattr(obj,name):saved.append((obj,name,getattr(obj,name)));setattr(obj,name,denied)
try:tests()
finally:
 for obj,name,value in reversed(saved):setattr(obj,name,value)
print(json.dumps({'schema':'persistent_string_promotion_boundary_portable_outer_component_checks_v1','source_only':True,
 'source_sha256':hashlib.sha256(source).hexdigest(),'check_count':len(cases),'all_passed':True,'checks':cases,
 'actual_inputs_read':False,'full_predecessor_or_actual_boundary_validated':False,'validator_spies_used':False,
 'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True,indent=2))
