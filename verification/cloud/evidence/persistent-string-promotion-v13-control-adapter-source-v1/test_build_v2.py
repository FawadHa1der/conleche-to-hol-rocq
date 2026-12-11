"""Source-only tests; fictional future controls remain bytes in memory."""
import ast,copy,hashlib,json,math,sys
from pathlib import Path
HERE=Path(__file__).parent;checked={};checks=[]
def read(path,sha=None):
 p=Path(path);b=p.read_bytes();h=hashlib.sha256(b).hexdigest()
 assert len(b)<=16*2**20 and (sha is None or h==sha);checked[str(p)]=h;return b
source=read(HERE/'build.draft02.py');ns={'__name__':'held_control_builder'}
exec(compile(source,str(HERE/'build.draft02.py'),'exec',dont_inherit=True,optimize=0),ns)
def check(label,value):
 assert value,label;checks.append(label)
def refused(label,fn):
 try:fn()
 except (ValueError,KeyError,TypeError,AssertionError):checks.append(label);return
 raise AssertionError('unexpected acceptance '+label)
def encoded(value):return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
C=ns['C'];E=ns['E'];FALSE=ns['FALSE']
proposal_raw=read(ns['PROPOSAL']['path'],ns['PROPOSAL']['sha256']);roles=json.loads(proposal_raw)['paths']
baseline_commands={k:read(v['path'],v['sha256'])for k,v in ns['COMMAND_BASELINES'].items()}
writer_request=read(ns['WRITER_REQUEST_BASELINE']['path'],ns['WRITER_REQUEST_BASELINE']['sha256'])
baseline_sources={k:read(v[0],v[1])for k,v in ns['BASELINES'].items()}
def fixture(role):
 metadata={ns['PROPOSAL']['path']:proposal_raw}
 for r,b in zip(ns['COMMAND_BASELINES'].values(),baseline_commands.values()):metadata[r['path']]=b
 metadata[ns['WRITER_REQUEST_BASELINE']['path']]=writer_request
 paths={'root_launch':E+'/FICTIONAL_SOURCE_DESTINATIONS_NOT_CREATED/'+role}
 if role=='post_request':paths['root_post_review']=C+'/FICTIONAL_SOURCE_REVIEW_NOT_CREATED.json'
 p=roles['capture'if role=='capture_issue'else'writer']
 source_path=p['SELF']if role!='post_request'else paths['root_launch']+'/review-writer.py'
 refs={}
 def add(name,path,raw):
  refs[name]={'path':path,'sha256':hashlib.sha256(raw).hexdigest()};metadata[path]=raw;return refs[name]
 add('source',source_path,b'# Explicitly fictional future source: not executed or written.\n')
 command=json.loads(baseline_commands[role]);command['argv'][5:8]=[source_path,refs['source']['sha256'],refs['source']['sha256']]
 if role!='post_request':command['root_request_path']=p['REQUEST']
 add('command_template',str(Path(source_path).parent)+('/post-command-template.json'if role=='post_request'else'/command-template.json'),encoded(command))
 review_path=p['RUNNER_REVIEW']if role=='capture_issue'else p['ROOT_REVIEW']if role=='writer_issue'else paths['root_post_review']
 if role=='capture_issue':
  request={'schema':'persistent_string_promotion_boundary_preparation_root_disposition_v1','issuer':'root','issued_utc':None,'source':refs['source'],'runner_root_source_review':{'path':review_path,'sha256':None},'binding':{'path':p['BINDING'],'sha256':'a'*64},'materializer':ns['MATERIALIZER'],'materializer_root_source_review':ns['MATERIALIZER_ROOT'],'proof_acceptance':False,'full_port_complete':False}
  add('root_request_template',str(Path(source_path).parent)+'/root-request-template.json',encoded(request))
 elif role=='writer_issue':
  request=json.loads(writer_request);request['source']=refs['source']
  add('root_request_template',str(Path(source_path).parent)+'/root-request-template.json',encoded(request))
  add('preparation_acceptance',p['PREPARATION_ACCEPTANCE'],encoded({'schema':'persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2','issuer':'root','actual_full_preparation_accepted':True,'proof_acceptance':False,'full_port_complete':False,'fixture':'explicit fictional in-memory metadata; no actual acceptance'}))
 review={'issuer':'root','source_review_passed':True,'blocking_findings':[],'checked_files':{r['path']:r['sha256']for n,r in refs.items()if n!='preparation_acceptance'},'command_template':refs['command_template'],'fixture':'explicit fictional in-memory metadata; no actual source clearance',**FALSE}
 add('root_source_review',review_path,encoded(review))
 return {'schema':'promotion_v13_held_control_parameters_v1','role':role,'paths':paths,'descriptors':refs,**FALSE},metadata
reports={}
for role in ns['BASELINES']:
 params,meta=fixture(role);candidate,report=ns['build_control'](role,baseline_sources[role],params,meta)
 reports[role]=report
 check(role+' candidate only bytes in memory',type(candidate)is bytes and report['operational_source_placement_performed']is False)
 check(role+' full AST conserved except explicit literals',report['all_other_module_AST_unchanged']is True)
 olddefs={n.name:ast.get_source_segment(baseline_sources[role].decode(),n)for n in ast.parse(baseline_sources[role]).body if isinstance(n,ast.FunctionDef)}
 newdefs={n.name:ast.get_source_segment(candidate.decode(),n)for n in ast.parse(candidate).body if isinstance(n,ast.FunctionDef)}
 check(role+' independently compare unchanged helper bytes',olddefs==newdefs)
 check(role+' no proof/runtime authority',all(report[k]is False for k in FALSE)and report['actual_control_invoked']is False)
 refused(role+' baseline corruption',lambda:ns['build_control'](role,baseline_sources[role]+b' ',params,meta))
 bad=copy.deepcopy(params);bad['execution_authorization']=True
 refused(role+' execution authorization refused',lambda:ns['build_control'](role,baseline_sources[role],bad,meta))
 bad=copy.deepcopy(params);bad['extra']=None
 refused(role+' extra parameter refused',lambda:ns['build_control'](role,baseline_sources[role],bad,meta))
 bad=copy.deepcopy(params);bad['descriptors']['source']=None
 refused(role+' pending descriptor refused',lambda:ns['build_control'](role,baseline_sources[role],bad,meta))
 badmeta=dict(meta);badmeta[params['descriptors']['source']['path']]+=b'x'
 refused(role+' source metadata tamper refused',lambda:ns['build_control'](role,baseline_sources[role],params,badmeta))
 bad=copy.deepcopy(params);bad['paths']['root_launch']=E+'/../escape'
 refused(role+' noncanonical root path refused',lambda:ns['build_control'](role,baseline_sources[role],bad,meta))
 # Rehash a malicious command and update its clearance so semantic, not hash,
 # checking must reject the altered interpreter/bootstrap or late-argument slot.
 for index,value,label in [(0,'/bin/false','interpreter'),(4,'raise RuntimeError()','bootstrap'),(-1,'issued','late argument')]:
  bad=copy.deepcopy(params);badmeta=dict(meta);cref=bad['descriptors']['command_template'];command=json.loads(badmeta[cref['path']]);command['argv'][index]=value
  raw=encoded(command);badmeta[cref['path']]=raw;cref['sha256']=hashlib.sha256(raw).hexdigest()
  rref=bad['descriptors']['root_source_review'];review=json.loads(badmeta[rref['path']]);review['checked_files'][cref['path']]=cref['sha256'];review['command_template']=cref
  raw=encoded(review);badmeta[rref['path']]=raw;rref['sha256']=hashlib.sha256(raw).hexdigest()
  refused(role+' rehashed '+label+' mutation refused',lambda:ns['build_control'](role,baseline_sources[role],bad,badmeta))
 bad=copy.deepcopy(params);badmeta=dict(meta);ref=bad['descriptors']['root_source_review'];value=json.loads(badmeta[ref['path']]);del value['issuer'];raw=encoded(value);ref['sha256']=hashlib.sha256(raw).hexdigest();badmeta[ref['path']]=raw
 refused(role+' rehashed omitted root issuer refused',lambda:ns['build_control'](role,baseline_sources[role],bad,badmeta))
 if role=='writer_issue':
  bad=copy.deepcopy(params);badmeta=dict(meta);ref=bad['descriptors']['preparation_acceptance'];value=json.loads(badmeta[ref['path']]);value['actual_full_preparation_accepted']=False;raw=encoded(value);ref['sha256']=hashlib.sha256(raw).hexdigest();badmeta[ref['path']]=raw
  refused('writer unaccepted preparation refused',lambda:ns['build_control'](role,baseline_sources[role],bad,badmeta))
for raw in [b'{"a":1,"a":2}',b'{"a":NaN}',b'{"a":1e999}',b'{"a":-1e999}']:
 refused('strict JSON refuses '+raw.decode(),lambda:ns['strict'](raw))
check('type-aware equality rejects bool/int',not ns['same']({'a':True},{'a':1}))
for node in ast.walk(ast.parse(source)):
 if isinstance(node,ast.Call):
  if isinstance(node.func,ast.Attribute):check('pure builder call '+node.func.attr,node.func.attr not in ('read_bytes','read_text','open','stat','lstat','create_owner','make_provider','summary','accounting'))
  if isinstance(node.func,ast.Name):check('pure builder direct call '+node.func.id,node.func.id not in ('open','eval','exec','compile'))
read(Path(__file__))
result={'schema':'promotion_v13_held_control_author_source_checks_v1','check_count':len(checks),'checks':checks,'source_metadata':checked,'roles':reports,'all_candidate_controls_fictional_in_memory_only':True,'all_final_parameters_resolved':False,'actual_control_invoked':False,**FALSE}
with(HERE/'source-checks-v2.json').open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'checks':len(checks),'roles':list(reports),'source_sha256':hashlib.sha256(source).hexdigest(),'actual_control_invoked':False,'full_port_complete':False},sort_keys=True))
