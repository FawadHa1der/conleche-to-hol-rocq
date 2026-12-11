import ast,copy,datetime,hashlib,json,re,types
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';checked={};checks=[]
def read(p,h):
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h,str(p);checked[str(p)]=h;return b
def check(n,v):assert v,n;checks.append(n)
def need(v,m):
 if not v:raise ValueError(m)
def refuses(n,f):
 try:f()
 except (ValueError,AssertionError,KeyError,TypeError):checks.append(n);return
 raise AssertionError(n)
specs=[('collector',E/'persistent-string-promotion-final-absence-source-v3/collector.py','79a99e9ce7cc32608148042bb069d8728119a59d1dae9741115fdbab8b954f8a',E/'persistent-string-promotion-final-absence-source-v4/collector.py','cecf77a5c19514a657fbd269d818f19d56fd7393510bebd78595c3dc68541b20',{'ACTIVATION','HISTORY','OUT','PREPARED','RECOVERY','RECOVERY_SHA','ROOT_REVIEW','SELF'},'735fec1aaa29ec4b9671650577a9151a67652931c3706b7f127239c1966fd8bb'),('writer',E/'persistent-string-promotion-gate-materialization-source-v1/materialize.py','8bc23aad9e98ace228a766693bf2c76033358b9d951a83db7becfc019e02ceb4',E/'persistent-string-promotion-gate-materialization-source-v2/materialize.py','952e2ccb6da2e62ec218c7ede3e1a439d05260996c68d94828cc438c1e05639e',{'ATTEMPT','BOUNDARY_ACCEPTANCE','BOUNDARY_COLLECTION','CAPSULE','DEST','MATERIALIZER','MATERIALIZER_REVIEW','MATERIALIZER_REVIEW_SHA','MATERIALIZER_SHA','PREPARATION_ACCEPTANCE','REPORT','REQUEST','ROOT_REVIEW','SELF'},'684118edf1a7255c7690985705607b7fedd99fa1b4924597bca9bdf467c24d82')]
data={}
for label,op,oh,np,nh,allowed,ch in specs:
 old,new=read(op,oh),read(np,nh);ot,nt=ast.parse(old),ast.parse(new);data[label]=(new,nt,np)
 def defs(t):return {n.name:n for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 od,nd=defs(ot),defs(nt);check(label+' definition set unchanged',od.keys()==nd.keys())
 for name in od:
  if label=='collector'and name=='validate_prepared':continue
  check(label+' unchanged '+name,ast.dump(od[name],include_attributes=False)==ast.dump(nd[name],include_attributes=False))
 def assigns(t):return {n.targets[0].id:n for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
 oa,na=assigns(ot),assigns(nt);check(label+' assignment names conserved',oa.keys()==na.keys())
 changes={k for k in oa if ast.dump(oa[k],include_attributes=False)!=ast.dump(na[k],include_attributes=False)};check(label+' exact permitted constant changes',changes==allowed)
 def rem(t):return [ast.dump(n,include_attributes=False)for n in t.body if not(isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in allowed)and not(label=='collector'and isinstance(n,ast.FunctionDef)and n.name=='validate_prepared')]
 check(label+' other module AST conserved',rem(ot)==rem(nt))
 if label=='collector':
  f=ast.get_source_segment(old.decode(),od['validate_prepared']).replace("value['post_disposition_sessions'],[72360,87689]","value['post_disposition_sessions'],[35992,46479,72360,87689]").replace('len(leaders)==236','len(leaders)==351').replace('len(pids)==20','len(pids)==33')
  check('collector exact three predicate literal changes',ast.dump(ast.parse(f).body[0],include_attributes=False)==ast.dump(nd['validate_prepared'],include_attributes=False))
 cmd=json.loads(read(np.parent/'command-template.json',ch));argv=cmd['argv'];check(label+' correct9 argv duplicate source hash',len(argv)==9 and argv[5]==str(np)and argv[6]==argv[7]==nh and argv[8]is None)
 loader=ast.parse(argv[4]);pair=[n for n in loader.body if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Tuple)and [x.id for x in n.targets[0].elts]==['p','h']];handoff=[n for n in loader.body if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Attribute)and isinstance(n.targets[0].value,ast.Name)and n.targets[0].value.id=='sys'and n.targets[0].attr=='argv'];check(label+' exact loader routing nodes',len(pair)==len(handoff)==1)
 first=next(n for n in nd['main'].body if isinstance(n,ast.Try)).body[:2]
 def route(arguments):
  real=list(arguments);real[-1]='f'*64;ns={'sys':types.SimpleNamespace(argv=['-c',*real[5:]]),'need':need};exec(compile(ast.Module(body=pair,type_ignores=[]),'<pure loader source args>','exec'),ns);assert ns['p']==str(np)and ns['h']==nh;exec(compile(ast.Module(body=handoff,type_ignores=[]),'<pure loader handoff>','exec'),ns);exec(compile(ast.Module(body=first,type_ignores=[]),'<exact main count and unpack>','exec'),ns);assert ns['source_sha']==nh;assert ns['activation_sha'if label=='collector'else'request_sha']=='f'*64
 route(argv);check(label+' actual loader to main arguments correct',True)
 bad=list(argv);bad[7]=str(C/'fictional-request.json');refuses(label+' request path in source slot refused',lambda:route(bad))
 bad=list(argv);bad[6]='e'*64;refuses(label+' loader source digest mismatch refused',lambda:route(bad))

recovery_raw=read(E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py','424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685');rec={'__name__':'_source_only_fixture'};exec(compile(recovery_raw,'<pure recovery definitions>','exec'),rec)
legacy_raw=read(E/'launch-persistent-string-promotion-actual-v6.py','15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42');names={'require','integer','timestamp','validate_leader','leader_union','exact_leaders'};nodes=[n for n in ast.parse(legacy_raw).body if isinstance(n,ast.FunctionDef)and n.name in names];legacy={'datetime':datetime,'re':re,'same_json':rec['same']};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure legacy leader predicates>','exec'),legacy)
source,tree,path=data['collector'];fn=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='validate_prepared');fields=next(ast.literal_eval(n.value)for n in tree.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='PREPARATION_FIELDS'for t in n.targets));history_path=E/'persistent-string-promotion-boundary-bindings-v5/post-disposition-history.json';ns={'need':need,'json':json,'hashlib':hashlib,'HISTORY':history_path,'PREPARATION_FIELDS':fields,'reference':lambda p,d:{'path':str(p),'sha256':d}};exec(compile(ast.Module(body=[fn],type_ignores=[]),'<pure collector prepared predicate>','exec'),ns)
history={'fictional':True,'jobs':[{'session_id':None}]};hr=(json.dumps(history,indent=2,sort_keys=True)+'\n').encode();hh=hashlib.sha256(hr).hexdigest();leaders=[{'pid':10000+i,'pgrp':10000+i,'ppid':999,'start_ticks':123+i,'rss_bytes':0,'state':'S'}for i in range(351)];pids=list(range(20000,20033));value={k:False for k in fields.split()};value.update(schema='persistent_string_promotion_v8_boundary_preparation_v1',history=history,history_ref={'path':str(history_path),'sha256':hh},complete_input_refs={str(history_path):hh},leaders=leaders,required_absent_pids=pids,latest_history_utc='2026-01-01T00:00:00+00:00',post_disposition_sessions=[35992,46479,72360,87689],archive_representation={})
def validate(v):return ns['validate_prepared'](v,{},rec,legacy)
l,p=validate(value);check('collector preserves exact supplied vector objects',l is leaders and p is pids)
reverse=copy.deepcopy(value);reverse['leaders'].reverse();returned=validate(reverse);check('collector does not sort or reconstruct leader vector',returned[0]is reverse['leaders'])
for name,mut in [('missing leader',lambda v:v['leaders'].pop()),('duplicate leader',lambda v:v['leaders'].__setitem__(1,v['leaders'][0])),('missing control',lambda v:v['required_absent_pids'].pop()),('boolean control',lambda v:v['required_absent_pids'].__setitem__(0,True)),('null inserted into positive sessions',lambda v:v['post_disposition_sessions'].append(None)),('positive sessions reordered',lambda v:v['post_disposition_sessions'].reverse()),('authority flag true',lambda v:v.update(gate_issued=True)),('wrong history digest',lambda v:v['history_ref'].update(sha256='a'*64)),('wrong history path',lambda v:v['history_ref'].update(path='/fictional/history.json'))]:
 v=copy.deepcopy(value);mut(v);refuses('collector '+name,lambda v=v:validate(v))
print(json.dumps({'schema':'v5_downstream_read_only_independent_source_checks_v1','checked_files':checked,'passed':len(checks),'checks':checks,'fictional_prepared_history_is_not_full_prepare_acceptance':True,'filesystem_writes_performed':False,'actual_runtime_or_payload_read':False,'actual_main_scan_writer_prepare_or_gate_called':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
