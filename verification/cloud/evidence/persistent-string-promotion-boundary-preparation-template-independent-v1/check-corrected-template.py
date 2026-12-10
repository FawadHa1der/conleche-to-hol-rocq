"""Exact source-selected argv dataflow with a fictional read_leaf recorder only."""
import ast,copy,hashlib,json,types
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';H=E/'persistent-string-promotion-boundary-preparation-source-v4'
Q=E/'persistent-string-promotion-boundary-preparation-template-correction-v4';P=E/'persistent-string-promotion-boundary-preparation-template-independent-v1'
checked={};cases=[]
def raw(p,h):
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h;checked[str(p)]=h;return b
old=json.loads(raw(H/'command-template.json','8ebf3dfc64921cb67df9cb2e498166d3cf009303cbaa0df01421a50ab630a9e6'))
new=json.loads(raw(Q/'command-template.json','0702dfb50ce9f1c8e29007f3a154d016de68f63b2efd65055926e9bded1c31f3'))
sha='9e3ba4dff3d903031a6b8a2bf262b5bea227fd302ec9391ee6d0aad7bbeb0ef0';source=raw(H/'prepare.py',sha)
def check(n,v):assert v,n;cases.append({'name':n,'expected':'pass'})
def refuse(n,f):
 try:f()
 except (AssertionError,ValueError,TypeError):cases.append({'name':n,'expected':'refusal'});return
 raise AssertionError('unexpected acceptance '+n)
expect=copy.deepcopy(old);expect['argv'][7]=sha
check('only argv7 differs',new==expect)
check('source duplicated and one inert request digest slot',len(new['argv'])==9 and new['argv'][6]==new['argv'][7]==sha and [i for i,v in enumerate(new['argv'])if v is None]==[8])
check('request path remains unchanged metadata',new['root_request_path']==old['root_request_path'])
tree=ast.parse(new['argv'][4]);assigns=[n for n in tree.body if isinstance(n,ast.Assign)]
pair=[n for n in assigns if isinstance(n.targets[0],ast.Tuple)and [t.id for t in n.targets[0].elts]==['p','h']]
handoff=[n for n in assigns if isinstance(n.targets[0],ast.Attribute)and isinstance(n.targets[0].value,ast.Name)and n.targets[0].value.id=='sys'and n.targets[0].attr=='argv']
check('exact unique loader source-pair and argv handoff selected',len(pair)==len(handoff)==1)
main=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)and n.name=='main');first=next(n for n in main.body if isinstance(n,ast.Try)).body[:3]
check('actual first source read selected',isinstance(first[2],ast.Assign)and isinstance(first[2].value,ast.Call)and first[2].value.func.id=='read_leaf')
def need(v,m):
 if not v:raise ValueError(m)
def route(argv):
 actual=list(argv);assert len(actual)==9 and actual[-1]is None;actual[-1]='f'*64;reads=[]
 def fictional_read(path,digest,retain):
  assert path==H/'prepare.py'and digest==sha and retain is False
  reads.append((str(path),digest,retain));return None,{'fictional':True},None
 ns={'sys':types.SimpleNamespace(argv=['-c',*actual[5:]]),'SELF':H/'prepare.py','read_leaf':fictional_read,'need':need}
 exec(compile(ast.Module(body=pair,type_ignores=[]),'<exact loader p,h assignment>','exec'),ns)
 assert ns['p']==str(H/'prepare.py')and ns['h']==sha
 exec(compile(ast.Module(body=handoff,type_ignores=[]),'<exact loader argv handoff>','exec'),ns)
 exec(compile(ast.Module(body=first,type_ignores=[]),'<actual main first3 statements, fictional read_leaf>','exec'),ns)
 assert ns['source_sha']==sha and ns['request_sha']=='f'*64 and len(reads)==1
 return {'main_argv':ns['sys'].argv,'read_leaf_arguments':reads[0]}
observed=route(new['argv']);check('corrected argv reaches actual source-read argument',observed['read_leaf_arguments']==(str(H/'prepare.py'),sha,False))
refuse('old frozen template fails actual main source read',lambda:route(old['argv']))
for name,index,value in [('wrong loader source digest',6,'e'*64),('wrong main source digest',7,'e'*64),('request path in main source slot',7,new['root_request_path']),('wrong source file label',5,'/fictional/other.py')]:
 argv=list(new['argv']);argv[index]=value;refuse(name,lambda argv=argv:route(argv))
refuse('missing main argument',lambda:route(new['argv'][:-1]))
result={'schema':'capture_v4_corrected_template_independent_dataflow_v1','checked_files':checked,'checks':cases,'passed':len(cases),'corrected_observation':observed,
 'executed_only_source_selected_pure_assignments_and_main_first3_with_fictional_reader':True,'real_loader_or_reader_or_capture_main_executed':False,
 'actual_binding_or_payload_read':False,'actual_capture_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(P/'corrected-results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'passed':len(cases),'actual_capture_executed':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
