"""Source/fictional argument checks only. Never imports or runs capture main."""
from pathlib import Path
import ast,copy,hashlib,json,types
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-preparation-source-v5';OLD=E/'persistent-string-promotion-boundary-preparation-source-v4'
checked={};cases=[]
def raw(p,h):
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h,(str(p),h);checked[str(p)]=h;return b
def check(n,v):
 assert v,n;cases.append({'name':n,'expected':'pass'})
def refuse(n,f):
 try:f()
 except (AssertionError,ValueError,TypeError):cases.append({'name':n,'expected':'refusal'});return
 raise AssertionError('unexpected acceptance '+n)
sh='17f8d48185a01286518361aea1582f75400b313fea87ccf208e636fa0143806e'
before=raw(OLD/'prepare.py','9e3ba4dff3d903031a6b8a2bf262b5bea227fd302ec9391ee6d0aad7bbeb0ef0')
after=raw(H/'prepare.py',sh);b=ast.parse(before);a=ast.parse(after)
names={'SELF','ATTEMPT','REQUEST','RUNNER_REVIEW','BINDING','BINDING_SHA','EXPECTED_FILES','EXPECTED_BYTES'}
def definitions(t):return {n.name:ast.dump(n,include_attributes=False)for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
bd=definitions(b);ad=definitions(a);check('same25 definition names',set(bd)==set(ad) and len(ad)==25)
for n in bd:check('unchanged definition '+n,bd[n]==ad[n])
def assignments(t):
 ns=[n for n in t.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)]
 assert len(ns)==len({n.targets[0].id for n in ns})
 return {n.targets[0].id:n for n in ns}
ba=assignments(b);aa=assignments(a)
check('only eight selected assignments differ',set(ba)==set(aa) and {n for n in ba if ast.dump(ba[n])!=ast.dump(aa[n])}==names)
expected={'SELF':H/'prepare.py','ATTEMPT':E/'persistent-string-promotion-boundary-preparation-v6','REQUEST':C/'persistent-string-promotion-boundary-preparation-root-disposition-v6.json','RUNNER_REVIEW':C/'persistent-string-promotion-boundary-preparation-root-source-review-v5.json','BINDING':E/'persistent-string-promotion-boundary-selection-v6/boundary-bindings.draft.json','BINDING_SHA':'6dda92aceb32de000ba451828f85c5744c78afa5d6139f29a8d7d01ac59617ad','EXPECTED_FILES':4406,'EXPECTED_BYTES':1447178310}
ns={'Path':Path}
exec(compile(ast.Module(body=list(aa.values()),type_ignores=[]),'<source constant assignments only>','exec'),ns)
for n,v in expected.items():check('exact declared '+n,type(ns[n])is type(v) and ns[n]==v)
def rest(t):return [ast.dump(n)for n in t.body if not(isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in names)]
check('all other module AST conserved',rest(b)==rest(a))
def outside(data,t):
 lines=data.splitlines(keepends=True);starts=[0]
 for line in lines:starts.append(starts[-1]+len(line))
 spans=[]
 for n in t.body:
  if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in names:spans.append((starts[n.lineno-1]+n.col_offset,starts[n.end_lineno-1]+n.end_col_offset,n.targets[0].id))
 for lo,hi,n in sorted(spans,reverse=True):data=data[:lo]+('<'+n+'>').encode()+data[hi:]
 return data
check('all bytes outside eight assignments conserved',outside(before,b)==outside(after,a))
check('unchanged caps and unused output generation',ns['MAX_FILES']==8192 and ns['MAX_LEAF']==256*2**20 and ns['MAX_TOTAL']==2*2**30 and ns['DEST']==E/'persistent-string-promotion-boundary-bindings-v5')
check('unchanged exact final materializer and root review',ns['MATERIALIZER']==E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.py' and ns['MATERIALIZER_SHA']=='43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037' and ns['MATERIALIZER_REVIEW']==C/'persistent-string-promotion-boundary-builder-root-source-review-v5.json' and ns['MATERIALIZER_REVIEW_SHA']=='da66045b9ed8f9f6bfdba74a6b1875a5cac07ae8e55d6a8ac99caf88105aed72')
check('unchanged17 binding14 result10 request fields',len(ns['BINDING_FIELDS'].split())==17 and len(ns['PREPARATION_FIELDS'].split())==14 and len(ns['REQUEST_FIELDS'].split())==10)
old=json.loads(raw(E/'persistent-string-promotion-boundary-preparation-template-correction-v4/command-template.json','0702dfb50ce9f1c8e29007f3a154d016de68f63b2efd65055926e9bded1c31f3'))
new=json.loads(raw(H/'command-template.json','99354105f8c5216422f5dbc8c95a55bbf45d1979d5723307ee91babf3dd239a8'))
exp=copy.deepcopy(old);exp['argv'][5:8]=[str(H/'prepare.py'),sh,sh];exp['root_request_path']=str(expected['REQUEST'])
check('only command source and request metadata updated from corrected0702',new==exp)
check('exact nineargv duplicated SHA and single inert slot',len(new['argv'])==9 and new['argv'][6:8]==[sh,sh] and [i for i,v in enumerate(new['argv'])if v is None]==[8])
tree=ast.parse(new['argv'][4]);assigns=[n for n in tree.body if isinstance(n,ast.Assign)]
pair=[n for n in assigns if isinstance(n.targets[0],ast.Tuple)and [t.id for t in n.targets[0].elts]==['p','h']]
handoff=[n for n in assigns if isinstance(n.targets[0],ast.Attribute)and isinstance(n.targets[0].value,ast.Name)and n.targets[0].value.id=='sys'and n.targets[0].attr=='argv']
check('exact unique loader source pair and handoff',len(pair)==len(handoff)==1)
main=next(n for n in a.body if isinstance(n,ast.FunctionDef)and n.name=='main');first=next(n for n in main.body if isinstance(n,ast.Try)).body[:3]
check('actual first main read selected',isinstance(first[2],ast.Assign)and isinstance(first[2].value,ast.Call)and first[2].value.func.id=='read_leaf')
def need(v,m):
 if not v:raise ValueError(m)
def route(argv):
 actual=list(argv);assert len(actual)==9 and actual[-1]is None;actual[-1]='f'*64;reads=[]
 def fictional_read(path,digest,retain):
  assert path==H/'prepare.py'and digest==sh and retain is False
  reads.append((str(path),digest,retain));return None,{'fictional':True},None
 env={'sys':types.SimpleNamespace(argv=['-c',*actual[5:]]),'SELF':H/'prepare.py','read_leaf':fictional_read,'need':need}
 exec(compile(ast.Module(body=pair,type_ignores=[]),'<exact loader p,h assignment>','exec'),env)
 assert env['p']==str(H/'prepare.py')and env['h']==sh
 exec(compile(ast.Module(body=handoff,type_ignores=[]),'<exact loader argv assignment>','exec'),env)
 exec(compile(ast.Module(body=first,type_ignores=[]),'<actual main first3 with fictional reader>','exec'),env)
 assert env['source_sha']==sh and env['request_sha']=='f'*64 and len(reads)==1
 return env['sys'].argv
check('exact loader-to-main source and request digest flow',route(new['argv'])==[str(H/'prepare.py'),sh,'f'*64])
for label,i,value in [('wrong loader digest',6,'e'*64),('wrong main digest',7,'e'*64),('request path in main digest slot',7,str(expected['REQUEST'])),('wrong source path',5,'/fictional/other.py')]:
 args=list(new['argv']);args[i]=value;refuse(label,lambda args=args:route(args))
refuse('missing argument',lambda:route(new['argv'][:-1]));refuse('old corrected generation not fresh source',lambda:route(old['argv']))
oc=json.loads(raw(OLD/'terminal-collection-contract.json','b7dd5f9d73f3877d5432995b8cba9e0648c1eeabea8c46300a832b8685c29696'))
nc=json.loads(raw(H/'terminal-collection-contract.json','437f21504fd25679bbfaa22cd379483783585f8ca8ee218d14e290b46fd55ae3'))
expect=copy.deepcopy(oc);expect['collection_path']=str(E/'persistent-string-promotion-boundary-preparation-root-launch-v6/tool-terminal-collection.json');expect['outcome_path']=str(expected['ATTEMPT']/'outcome.json')
check('terminal contract only two paths change',nc==expect)
check('full11 collection20 outcome fields remain',len(nc['collection_fields'])==11 and len(nc['successful_outcome_fields'])==20 and nc['all_start_poll_terminal_returns_required']is True)
oreq=json.loads(raw(OLD/'root-request-template.json','5d0f792e37ba0d6a56fb1b001bac29e656398911efa2b6b7f302ff16dad24ac0'))
nreq=json.loads(raw(H/'root-request-template.json','c87cf7df0542399d51f02259cb80920dee9dd95839043c1a5b5c52a3303cc2c3'))
expect=copy.deepcopy(oreq);expect['source']={'path':str(H/'prepare.py'),'sha256':sh};expect['binding']={'path':str(expected['BINDING']),'sha256':expected['BINDING_SHA']};expect['runner_root_source_review']={'path':str(expected['RUNNER_REVIEW']),'sha256':None}
check('root request only fixed source binding runner descriptors change',nreq==expect)
check('request inert without issued UTC and root review hash',nreq['issued_utc']is None and nreq['runner_root_source_review']['sha256']is None and len(nreq)==10)
preflight=next(n for n in a.body if isinstance(n,ast.FunctionDef)and n.name=='preflight')
predicates={ast.dump(n)for n in ast.walk(preflight)if isinstance(n,ast.Compare)}
check('preflight uses exact declared count and byte census',preflight.args.args[0].arg=='pins' and all(ast.dump(ast.parse(p,mode='eval').body)in predicates for p in ('len(pins)==EXPECTED_FILES','len(pins)<=MAX_FILES','total==EXPECTED_BYTES','total<=MAX_TOTAL')))
result={'schema':'capture_v5_independent_source_checks_v1','checked_files':checked,'checks':cases,'passed':len(cases),'executed_only_source_assignments_and_selected_pure_argument_statements':True,'actual_loader_or_capture_main_executed':False,'actual_binding_or_payload_read':False,'proof_acceptance':False,'full_port_complete':False}
print(json.dumps(result,sort_keys=True))
