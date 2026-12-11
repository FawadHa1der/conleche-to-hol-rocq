"""Source and fictional generation5 route checks; no runtime input-map reads."""
import ast,copy,datetime,hashlib,json,math,re,shlex
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); E=R/'verification/cloud/evidence'; H=Path(__file__).parent
checked={}; checks=[]
def read(p,h=None):
 p=Path(p);b=p.read_bytes();sha=hashlib.sha256(b).hexdigest();assert h is None or h==sha
 checked[str(p)]=sha;return b
def check(name,value):
 assert value,name;checks.append(name)
helper=read(H.parent/'draft01/recovery_operational_v11.draft.py','c2d018e89fbf7bb29f4e1789ad5ab3cfaf8a2aadf59c1349a6b8c51179721d42')
fragment=read(H/'generation5_route.py');post=read(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
ns={'__name__':'fictional_generation5_route'};exec(compile(helper,'<pure held helper definitions>','exec'),ns);exec(compile(fragment,'<new route definitions>','exec'),ns)
check('route defines no V10 function replacement',not any(isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name.startswith('v10_')for n in ast.parse(fragment).body))
validator=ns['v11_generation5_collection_validator'](post)
argv=[ns['PYTHON'],'-I','-B','-c','fictional loader','/fictional/launcher.py','a'*64,'/fictional/root.json','b'*64]
outcome={'schema':ns['V11_G5_OUTCOME_SCHEMA'],'started_utc':'2026-01-01T00:00:00+00:00','finished_utc':'2026-01-01T00:00:01+00:00','outer_exit_code':0,'status':'command_passed_not_proof_accepted','proof_acceptance':False,'full_port_complete':False}
start={'tool':'exec_command','arguments':{'cmd':shlex.join(argv),'workdir':ns['ROOT'],'max_output_tokens':1000,'yield_time_ms':1000},'tool_result':{'chunk_id':'6f4053','wall_time_seconds':0.1,'session_id':64642,'original_token_count':0,'output':''}}
poll1={'tool':'write_stdin','arguments':{'session_id':64642,'chars':'','yield_time_ms':1000,'max_output_tokens':1000},'tool_result':{'chunk_id':'6456f6','wall_time_seconds':0.1,'session_id':64642,'original_token_count':0,'output':''}}
poll2={'tool':'write_stdin','arguments':dict(poll1['arguments']),'tool_result':{'chunk_id':'4282c6','wall_time_seconds':0.1,'exit_code':0,'original_token_count':100,'output':json.dumps(outcome,sort_keys=True)+'\n'}}
collection={'schema':ns['V11_G5_COLLECTION_SCHEMA'],'recorded_utc':'2026-01-01T00:00:02+00:00','session_id':64642,**copy.deepcopy(poll2),'start':start,'collections':[poll1,poll2],'direct_tool_terminal_collected':True,'proof_acceptance':False,'full_port_complete':False}
check('fictional exact untimed64642 transcript passes',validator(collection,argv,outcome)==poll2['tool_result']['output'])
def reject(name,change):
 c,o,a=copy.deepcopy(collection),copy.deepcopy(outcome),list(argv);change(c,o,a)
 try:validator(c,a,o)
 except (ValueError,KeyError,TypeError,IndexError):checks.append(name)
 else:raise AssertionError(name)
def setat(path,value):
 def f(c,o,a):
  p=c
  for k in path[:-1]:p=p[k]
  p[path[-1]]=value
 return f
for value in (True,None,64643):reject('reject top session '+repr(value),setat(['session_id'],value))
reject('reject changed start chunk',setat(['start','tool_result','chunk_id'],'different'))
reject('reject omitted intermediate return',lambda c,o,a:c['collections'].pop(0))
reject('reject duplicated return',lambda c,o,a:c['collections'].insert(0,copy.deepcopy(c['collections'][0])))
reject('reject added invented poll UTC',lambda c,o,a:c['collections'][0].update(recorded_utc='2026-01-01T00:00:00+00:00'))
reject('reject wrong poll tool',setat(['collections',0,'tool'],'exec_command'))
reject('reject wrong poll session',setat(['collections',0,'arguments','session_id'],64643))
reject('reject poll input characters',setat(['collections',0,'arguments','chars'],'x'))
reject('reject wrong start session',setat(['start','tool_result','session_id'],64643))
reject('reject intermediate terminal',lambda c,o,a:c['collections'][0]['tool_result'].update(exit_code=0))
reject('reject final live session',lambda c,o,a:c['collections'][-1]['tool_result'].update(session_id=64642))
for value in (1,True,-15,None):reject('reject final exit '+repr(value),setat(['collections',1,'tool_result','exit_code'],value))
reject('reject raw null output',setat(['collections',0,'tool_result','output'],None))
reject('reject nonfinite elapsed',setat(['collections',0,'tool_result','wall_time_seconds'],float('nan')))
reject('reject negative elapsed',setat(['collections',0,'tool_result','wall_time_seconds'],-1))
reject('reject negative tokens',setat(['collections',0,'tool_result','original_token_count'],-1))
reject('reject unknown raw result field',lambda c,o,a:c['collections'][0]['tool_result'].update(invented=1))
reject('reject mismatched top-last return',setat(['tool_result','chunk_id'],'other'))
reject('reject changed command',setat(['start','arguments','cmd'],'true'))
reject('reject wrong cwd',setat(['start','arguments','workdir'],'/fictional'))
reject('reject changed expected argv',lambda c,o,a:a.append('extra'))
reject('reject raw stdout addition',setat(['collections',1,'tool_result','output'],poll2['tool_result']['output']+'x'))
reject('reject collection proof authority',setat(['proof_acceptance'],True))
reject('reject collection full authority',setat(['full_port_complete'],True))
reject('reject different collection schema',setat(['schema'],'promotion_generation4_preservation_actual_tool_terminal_collection_v1'))
reject('reject collection before terminal',setat(['recorded_utc'],'2025-12-31T00:00:00+00:00'))
reject('reject reversed outer chronology',lambda c,o,a:o.update(started_utc='2026-01-02T00:00:00+00:00'))
try:ns['v11_generation5_collection_validator'](post+b'\n')
except ValueError:checks.append('reject mutated validator source')
else:raise AssertionError('mutated validator source')
# Exercise source/template/receipt routing only through explicit in-memory
# fictional descriptors. No actual archive, native tree, or executable is read.
class Memory:
 def __init__(self,docs,raws):self.docs=docs;self.raws=raws;self.reads=[];self.pins={}
 def doc(self,value):self.reads.append(('doc',copy.deepcopy(value)));return copy.deepcopy(self.docs[value['path']])
 def raw(self,value):self.reads.append(('raw',copy.deepcopy(value)));return self.raws.get(value['path'],b'fictional bytes')
anchors=ns['V11_G5_ANCHORS'];loader='fictional loader'
pins={anchors[k]['path']:anchors[k]['sha256']for k in ('launcher','template','recipe','worker')}
template={'schema':'promotion_generation5_preservation_root_command_template_v1','actual_dispatch_performed_by_template':False,'actual_tool_collection_schema':ns['V11_G5_COLLECTION_SCHEMA'],'argv':[ns['PYTHON'],'-I','-B','-c',loader,anchors['launcher']['path'],anchors['launcher']['sha256'],anchors['root_source']['path'],None],'cwd':ns['ROOT'],'full_port_complete':False,'outer_outcome_schema':ns['V11_G5_OUTCOME_SCHEMA'],'proof_acceptance':False,'stdout_encoding':"json.dumps(outcome,sort_keys=True)+'\\n' with default separators"}
root={'schema':'persistent_string_promotion_generation5_preservation_root_source_review_v1','issuer':'root','source_review_passed':True,'actual_preservation_authorized_after_fresh_serial_admission':True,'independent_review':anchors['source_peer'],'launcher':anchors['launcher'],'worker':anchors['worker'],'checked_files':pins,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
peer={'schema':'persistent_string_promotion_generation5_preservation_independent_source_review_v1','source_review_passed':True,'blocking_findings':[],'root_launcher':anchors['launcher'],'root_launcher_command_template':anchors['template'],'worker':anchors['worker'],'recipe':anchors['recipe'],'checked_files':pins,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
docs={anchors['template']['path']:template,anchors['root_source']['path']:root,anchors['source_peer']['path']:peer}
maps=[];original_map=ns['v10_historical_checked_map'];ns['v10_historical_checked_map']=lambda inputs,pins,legacy,history:maps.append(copy.deepcopy(pins))
mem=Memory(docs,{anchors['loader']['path']:loader.encode()});actual_argv=ns['v11_generation5_template_argv'](mem,{},{});check('fictional template selects sole frozen root digest',actual_argv[-1]==anchors['root_source']['sha256'] and len(maps)==2)
def template_reject(name,change):
 d=copy.deepcopy(docs);change(d)
 try:ns['v11_generation5_template_argv'](Memory(d,{anchors['loader']['path']:loader.encode()}),{},{})
 except (ValueError,KeyError,TypeError):checks.append(name)
 else:raise AssertionError(name)
template_reject('reject generation4 template cross-wire',lambda d:d[anchors['template']['path']].update(schema='promotion_generation4_preservation_root_command_template_v1'))
template_reject('reject filled template root hash',lambda d:d[anchors['template']['path']]['argv'].__setitem__(-1,anchors['root_source']['sha256']))
template_reject('reject wrong template launcher',lambda d:d[anchors['template']['path']]['argv'].__setitem__(5,'/fictional/wrong.py'))
template_reject('reject root clearance false',lambda d:d[anchors['root_source']['path']].update(source_review_passed=False))
template_reject('reject peer blockers',lambda d:d[anchors['source_peer']['path']].update(blocking_findings=['x']))
template_reject('reject incomplete root checked-map',lambda d:d[anchors['root_source']['path']]['checked_files'].pop(anchors['worker']['path']))
ns['v10_historical_checked_map']=original_map
# Closed route rejects wrong sessions/identities before opening any metadata.
job={'collection_schema':ns['V11_G5_COLLECTION_SCHEMA'],'outcome_schema':ns['V11_G5_OUTCOME_SCHEMA'],'role':'whole_failed_generation_preservation','session_id':64642,'exit_code':0,'preservation':None,'collection':anchors['collection'],'outcome':anchors['outcome'],'launch_start':anchors['launch_start']}
class NoRead:
 def doc(self,value):raise AssertionError('unexpected backend read')
 def raw(self,value):raise AssertionError('unexpected backend read')
ns['v11_history_require_activation']=lambda:None
for key,value in [('session_id',64643),('session_id',None),('session_id',True),('exit_code',1),('exit_code',True),('role','ordinary_proof_or_audit'),('outcome_schema','promotion_generation4_preservation_outer_outcome_v1'),('preservation',{})]:
 j=copy.deepcopy(job);j[key]=value
 try:ns['v11_generation5_collected_pair'](NoRead(),j,{},{})
 except ValueError:checks.append('reject gen5 route '+key+'='+repr(value)+' before backend read')
 else:raise AssertionError(key)
for key in ('collection','outcome','launch_start'):
 j=copy.deepcopy(job);j[key]['sha256']='0'*64
 try:ns['v11_generation5_collected_pair'](NoRead(),j,{},{})
 except ValueError:checks.append('reject cross-wired '+key+' descriptor before backend read')
 else:raise AssertionError(key)
read(Path(__file__))
result={'schema':'v11_generation5_route_fictional_source_checks_v1','check_count':len(checks),'checks':checks,'checked_source_files':checked,'scope':'Source-only pinned-function and in-memory transcript/template tests. Descriptor models are fictional and do not authenticate actual archive/native payloads. No route ran against real runtime input maps.','actual_archive_or_process_or_proof_operation':False,'actual_generation5_route_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'gen5-route-test-results-v2.json'
with p.open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'check_count':len(checks),'result':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'proof_acceptance':False,'full_port_complete':False}))
