"""Source conservation and pure mocked argument checks; no helper/main execution."""
from pathlib import Path
import ast,hashlib,json,copy,re,shlex,types
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-gate-materialization-root-launch-v5';OLD=E/'persistent-string-promotion-gate-materialization-root-launch-v1'
pins={};cases=[]
def raw(p,h):
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h,(str(p),h);pins[str(p)]=h;return b
def check(n,v):assert v,n;cases.append({'name':n,'expected':'pass'})
def refuse(n,f):
 try:f()
 except (AssertionError,ValueError,TypeError):cases.append({'name':n,'expected':'refusal'});return
 raise AssertionError('unexpected acceptance '+n)
oldissue=raw(OLD/'issue-request.py','efba6d503d0500c0d88152835f5d395e4b3275dee437c51456e2d0f5d3f1d050');issue=raw(H/'issue-request.py','c2384ce7f9d089351aa90503365e0379d8b6215d34fcbf40ce1f97ec8918daba')
oldpost=raw(E/'persistent-string-promotion-gate-materialization-root-post-source-v1/review.py','5d4d7081247cea6ed75beeaad399f9d49b0847baf71569e8f491c6f12ae786c1');post=raw(H/'review-writer.py','401742d78cbdd037756d4cc14067377bd4619de675365d0caf5b844f000f99e4')
oldbuild=raw(OLD/'build-post-request.py','7deb8f93032a452ce2ccaf470689db328fd809e2e71a085c592f550ccf21c3c4');build=raw(H/'build-post-request.py','2a1852654432dd0b68f57e8183f6b325e0d0564faf03a6ee42596144ba57d38f')
def defs(data):return {n.name:n for n in ast.parse(data).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
for name,before,after in [('issue',oldissue,issue),('build-post',oldbuild,build)]:
 b=defs(before);a=defs(after);check(name+' definition names conserved',set(b)==set(a))
 for n in b:check(name+' unchanged '+n,ast.dump(b[n])==ast.dump(a[n]))
b=defs(oldpost);a=defs(post);check('post25 old definitions and one addition',len(b)==25 and set(a)==set(b)|{'current_base'})
for n in b:
 if n!='verify':check('post unchanged '+n,ast.dump(b[n])==ast.dump(a[n]))
oldline="plan=read.doc(mat['ref']('plan'));base=read.doc(plan['base_plan'])\n    for value in (mat['ref']('plan'),plan['base_plan']):need(pins.get(value['path'])==value['sha256'],'gate plan in closed map')"
newline="plan=read.doc(mat['ref']('plan'));historical=read.doc(plan['base_plan']);base=current_base(read,mat,plan,historical)\n    for value in (mat['ref']('plan'),plan['base_plan'],plan['current_recipe'],mat['ref']('source_migration')):need(pins.get(value['path'])==value['sha256'],'gate plan in closed map')"
oldverify=ast.get_source_segment(oldpost.decode(),b['verify']);newverify=ast.get_source_segment(post.decode(),a['verify'])
check('verify differs only exact projection and four-pin closure',oldverify.count(oldline)==1 and oldverify.replace(oldline,newline)==newverify)
def assignments(data):
 ns=[n for n in ast.parse(data).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)]
 assert len(ns)==len({n.targets[0].id for n in ns});return {n.targets[0].id:n for n in ns}
ba=assignments(oldpost);aa=assignments(post);changed={k for k in ba if ast.dump(ba[k])!=ast.dump(aa[k])}
check('exact10 post fixed assignments changed',set(ba)==set(aa)and changed=={'H','SELF','OUT','ACCEPTANCE','COLLECTION','WRITER','WRITER_REVIEW','COMMAND','GUARD_COMMAND','TERMINAL'})
env={'Path':Path};exec(compile(ast.Module(body=list(aa.values()),type_ignores=[]),'<post fixed constants only>','exec'),env)
check('metadata caps unchanged',env['MAX_META']==64*2**20 and env['MAX_META_TOTAL']==256*2**20)
check('post exact fresh paths',env['SELF']==H/'review-writer.py'and env['COLLECTION']==H/'tool-terminal-collection.json'and env['OUT']==E/'persistent-string-promotion-gate-materialization-root-post-v5'and env['ACCEPTANCE']==C/'persistent-string-promotion-gate-materialization-root-actual-acceptance-v5.json')
for key in ('WRITER','COMMAND','GUARD_COMMAND','TERMINAL','POST'):
 p,d=env[key];raw(p,d)
check('exact writer root clearance label/hash retained without runtime read',env['WRITER_REVIEW']==(C/'persistent-string-promotion-gate-materialization-root-source-review-v2.json','cc105cb21b3ac1ab9aede6864c14bc55d49b52e44f229b99ed7681cfb3a7142d'))
oldtemplate=json.loads(raw(E/'persistent-string-promotion-gate-materialization-root-post-source-v1/command-template.json','b1d27c89067f0dd853aaf51015e02adb3490e9a1172445b585f3f75b162c5259'))
template=json.loads(raw(H/'post-command-template.json','c5ff6aac2d83d8a6c188295058f4d9282b83646b59df219561df943836066dba'))
expected=copy.deepcopy(oldtemplate);expected['argv'][5:8]=[str(env['SELF']),'401742d78cbdd037756d4cc14067377bd4619de675365d0caf5b844f000f99e4','401742d78cbdd037756d4cc14067377bd4619de675365d0caf5b844f000f99e4']
check('post template only source path and duplicated SHA change',template==expected)
check('exact10 post arguments and two late digests',len(template['argv'])==10 and [i for i,v in enumerate(template['argv'])if v is None]==[8,9])
loader=ast.parse(template['argv'][4]);assigns=[n for n in loader.body if isinstance(n,ast.Assign)]
pair=[n for n in assigns if isinstance(n.targets[0],ast.Tuple)and [x.id for x in n.targets[0].elts]==['p','h']]
handoff=[n for n in assigns if isinstance(n.targets[0],ast.Attribute)and isinstance(n.targets[0].value,ast.Name)and n.targets[0].value.id=='sys'and n.targets[0].attr=='argv']
check('exact unique loader source pair and handoff',len(pair)==len(handoff)==1)
pure=[a[n]for n in ('need','sha')];base={'re':re};exec(compile(ast.Module(body=pure,type_ignores=[]),'<post pure digest guards>','exec'),base)
first=a['main'].body[:4]
check('first main statements authenticate source before loading modules',isinstance(first[3],ast.Expr)and isinstance(first[3].value,ast.Call)and isinstance(first[3].value.func,ast.Attribute)and first[3].value.func.attr=='raw')
def route(args):
 assert len(args)==10;args=list(args);assert args[-2:]==[None,None];args[-2:]=['c'*64,'d'*64];seen=[]
 class FictionalMetadata:
  def raw(self,value):assert value=={'path':str(env['SELF']),'sha256':template['argv'][6]};seen.append(value);return b'fictional'
 ns={**base,'sys':types.SimpleNamespace(argv=['-c',*args[5:]]),'Metadata':FictionalMetadata,'SELF':env['SELF'],'ref':lambda p,d:{'path':str(p),'sha256':d}}
 exec(compile(ast.Module(body=pair,type_ignores=[]),'<loader pair only>','exec'),ns);assert ns['p']==str(env['SELF'])and ns['h']==template['argv'][6]
 exec(compile(ast.Module(body=handoff,type_ignores=[]),'<loader handoff only>','exec'),ns)
 exec(compile(ast.Module(body=first,type_ignores=[]),'<main initial arguments with fictional Metadata>','exec'),ns)
 assert ns['collection_sha']=='c'*64 and ns['request_sha']=='d'*64 and len(seen)==1
 return ns['sys'].argv
check('post loader-to-main exact source collection request flow',route(template['argv'])==[str(env['SELF']),template['argv'][6],'c'*64,'d'*64])
for label,i,val in [('wrong loader SHA',6,'e'*64),('wrong main SHA',7,'e'*64),('path in source digest slot',7,str(H/'future-request.json')),('wrong source label',5,'/fictional/other.py')]:
 args=list(template['argv']);args[i]=val;refuse(label,lambda args=args:route(args))
refuse('post argument omitted',lambda:route(template['argv'][:-1]))
bt=ast.parse(build);start=next(i for i,n in enumerate(bt.body)if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='argv');end=next(i for i,n in enumerate(bt.body)if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='args')
ns={'template':copy.deepcopy(template),'cs':'c'*64,'rs':'d'*64,'R':R,'shlex':shlex};exec(compile(ast.Module(body=bt.body[start:end+1],type_ignores=[]),'<post request pure argv construction>','exec'),ns)
check('built post request exact order command and bounds',shlex.split(ns['args']['cmd'])==[*template['argv'][:-2],'c'*64,'d'*64]and {k:v for k,v in ns['args'].items()if k!='cmd'}=={'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':5000})
it=ast.parse(issue);start=next(i for i,n in enumerate(it.body)if isinstance(n,ast.Assert)and 'len(sys.argv)'in ast.get_source_segment(issue.decode(),n));end=next(i for i,n in enumerate(it.body)if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='request')
def params(values):
 ns={'sys':types.SimpleNamespace(argv=['fictional-issue',*values]),'re':re};exec(compile(ast.Module(body=it.body[start:end],type_ignores=[]),'<issue pure parameter validation>','exec'),ns);return ns
values=['a'*64,'b'*64,'c'*64,'100','1024'];pv=params(values);check('issue five explicit parameters parsed',pv['expected_count']==100 and pv['expected_bytes']==1024)
for label,i,v in [('malformed capsule SHA',0,'A'*64),('missing hash digits',1,'f'*63),('zero count',3,'0'),('too many leaves with reserved2 slots',3,'8191'),('boolean text count',3,'True'),('zero bytes',4,'0'),('too many bytes',4,str(2*2**30+1))]:
 vs=list(values);vs[i]=v;refuse(label,lambda vs=vs:params(vs))
refuse('issue parameter omitted',lambda:params(values[:-1]))
check('issue old resource admission exact',"assert min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30"in issue.decode()and "assert min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30"in oldissue.decode())
check('issue metadata stat scope explicitly false hashclaim',"'payload_hashes_rechecked_by_this_helper':False"in issue.decode())
result={'schema':'root_writer_helpers_v5_independent_source_checks_v1','checked_files':pins,'checks':cases,'passed':len(cases),'actual_helper_main_issue_metadata_or_guard_executed':False,'actual_runtime_records_or_payload_read':False,'proof_acceptance':False,'full_port_complete':False}
print(json.dumps(result,sort_keys=True))
