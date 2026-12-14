"""Fictional protocol and leaf cases only; never validate actual capture metadata."""
import ast,copy,hashlib,json,shlex
from pathlib import Path
O=Path(__file__).parent;source=O/'validate_failure.draft01.py';raw=source.read_bytes();need_sha='bcf49db17956143b672eda352d2d815aaaa9349f9c944989bad22ec96b1296ee'
assert hashlib.sha256(raw).hexdigest()==need_sha
ns={'__name__':'_fictional_failure_source_review','__file__':str(source)};exec(compile(raw,str(source),'exec'),ns)
config=json.loads((O/'INPUTS.json').read_text());helper=Path(config['refs']['collection_helper']['path']).read_bytes();validator=ns['failure_collection_helper'](helper)
count=0
def good(f):
 global count
 f();count+=1
def bad(f):
 global count
 try:f()
 except (ValueError,AssertionError,KeyError,TypeError):count+=1;return
 raise AssertionError('invalid fictional case accepted')
argv=['/fictional/interpreter','--fictional-only'];args={'cmd':shlex.join(argv),'workdir':ns['ROOT'],'yield_time_ms':1000,'max_output_tokens':1000}
start={'tool':'exec_command','arguments':args,'tool_result':{'chunk_id':'fictional-start','wall_time_seconds':0.0,'session_id':7,'original_token_count':0,'output':''}}
poll={'tool':'write_stdin','arguments':{'session_id':7,'chars':'','yield_time_ms':1000,'max_output_tokens':1000},'tool_result':{'chunk_id':'fictional-terminal','wall_time_seconds':0.0,'exit_code':1,'original_token_count':1,'output':'{}\n'},'recorded_utc':'2020-01-01T00:00:00+00:00'}
collection={'schema':'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1','recorded_utc':poll['recorded_utc'],'session_id':7,'tool':poll['tool'],'arguments':poll['arguments'],'tool_result':poll['tool_result'],'start':start,'collections':[poll],'direct_tool_terminal_collected':True,'proof_acceptance':False,'full_port_complete':False}
good(lambda:validator(collection,argv,{}))
for mutate in [lambda x:x['collections'][0]['tool_result'].update(exit_code=0),lambda x:x['collections'][0]['tool_result'].update(session_id=7),lambda x:x['start']['tool_result'].update(exit_code=1),lambda x:x.update(session_id=True),lambda x:x['collections'][0]['arguments'].update(session_id=8),lambda x:x['collections'][0]['tool_result'].update(output='{}\nextra'),lambda x:x.update(proof_acceptance=True),lambda x:x['start']['arguments'].update(cmd='/fictional/wrong'),lambda x:x['collections'][0]['arguments'].update(chars='interrupt'),lambda x:x['collections'][0].update(recorded_utc='2020-01-02T00:00:00+00:00'),lambda x:x.update(extra='not-closed')]:
 x=copy.deepcopy(collection);mutate(x);bad(lambda:validator(x,argv,{}))
for value in [True,False,-1,1.0,'1',None]:bad(lambda value=value:ns['integer'](value))
for value in [b'{"a":1,"a":2}',b'{"a":NaN}',b'{"a":Infinity}',b'{"a":1e999}']:bad(lambda value=value:ns['strict'](value))
identity={'mode':33188,'uid':1,'gid':1,'dev':1,'ino':1,'nlink':1,'size':2,'mtime_ns':1,'ctime_ns':1}
good(lambda:ns['check_identity'](identity))
for field,value in [('nlink',2),('size',True),('mode',16877),('size',256*2**20+1)]:
 x=dict(identity);x[field]=value;bad(lambda:ns['check_identity'](x))
two=copy.deepcopy(collection);interim=copy.deepcopy(two['collections'][0]);interim['tool_result']={'chunk_id':'fictional-interim','wall_time_seconds':0.0,'session_id':7,'original_token_count':0,'output':''};two['collections'].insert(0,interim)
good(lambda:validator(two,argv,{}))
for mutate in [lambda x:x['collections'][0]['tool_result'].update(exit_code=1),lambda x:x['collections'][0]['tool_result'].update(session_id=8),lambda x:x['collections'][0]['tool_result'].update(output='unexpected'),lambda x:x['collections'][0].update(recorded_utc='2020-01-02T00:00:00+00:00'),lambda x:x['collections'][-1]['tool_result'].update(exit_code=True)]:
 x=copy.deepcopy(two);mutate(x);bad(lambda:validator(x,argv,{}))
tree=ast.parse(raw)
for name in ['validate_documents','validate_metadata','validate_recollection','check_observed','check_identity','check_ancestors']:
 node=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name==name)
 for n in ast.walk(node):
  if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute):assert n.func.attr not in ['read_bytes','read_text','open','lstat','stat','exists','prepare','materialize','create_owner']
 count+=1
record={'schema':'promotion_v13_capture_failure_source_author_fictional_checks_v1','source':{'path':str(source),'sha256':need_sha},'checks_passed':True,'check_count':count,'fictional_full11_failed_terminal_fixture':True,'actual_capture_validator_invoked':False,'actual_capture_metadata_compared_or_accepted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'test-results.json';p.write_text(json.dumps(record,indent=2,sort_keys=True)+'\n');print(json.dumps(record,sort_keys=True))
