"""Correct only the inert capture command's duplicated source argument."""
import ast,hashlib,json,types
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-preparation-source-v4';P=E/'persistent-string-promotion-boundary-preparation-template-correction-v4'
def digest(b):return hashlib.sha256(b).hexdigest()
def save(name,v):
 b=(json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();p=P/name
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':digest(b)}
oldraw=(H/'command-template.json').read_bytes();assert digest(oldraw)=='8ebf3dfc64921cb67df9cb2e498166d3cf009303cbaa0df01421a50ab630a9e6'
source=(H/'prepare.py').read_bytes();source_sha=digest(source);assert source_sha=='9e3ba4dff3d903031a6b8a2bf262b5bea227fd302ec9391ee6d0aad7bbeb0ef0'
old=json.loads(oldraw);new=json.loads(oldraw);assert new['argv'][7]==new['root_request_path']
new['argv'][7]=source_sha
checks=[]
def ok(label,condition):assert condition,label;checks.append(label)
ok('exact nine arguments and sole null issuance slot',len(new['argv'])==9 and [i for i,v in enumerate(new['argv'])if v is None]==[8])
ok('source hash duplicated at loader and main positions',new['argv'][6]==new['argv'][7]==source_sha)
ok('root request path remains metadata',new['root_request_path']==old['root_request_path'])
rest=json.loads(json.dumps(new));rest['argv'][7]=old['argv'][7]
ok('one JSON value changed',rest==old)
loader=ast.parse(new['argv'][4]);assign=[n for n in loader.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Attribute)and isinstance(t.value,ast.Name)and t.value.id=='sys'and t.attr=='argv'for t in n.targets)]
ok('exact existing loader argv rewrite selected',len(assign)==1 and ast.unparse(assign[0])=='sys.argv = [p, *sys.argv[3:]]')
def routed(t):
 mock=types.SimpleNamespace(argv=['-c',*t['argv'][5:8],'f'*64]);scope={'sys':mock,'p':t['argv'][5]}
 exec(compile(ast.Module(body=assign,type_ignores=[]),'fictional-source-argv','exec'),scope)
 return mock.argv
before=routed(old);after=routed(new)
ok('old template rejected by exact source argument',len(before)==3 and before[1]!=source_sha and before[1]==old['root_request_path'])
ok('corrected template routes source and fictional request digests',after==[str(H/'prepare.py'),source_sha,'f'*64])
ok('unchanged loader and interpreter prefix',new['argv'][:7]==old['argv'][:7])
main=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)and n.name=='main')
first=next(n for n in main.body if isinstance(n,ast.Try)).body[:3]
ok('main retains three-argument contract',ast.unparse(first[0])=="need(len(sys.argv) == 3, 'source SHA and root request SHA required')")
ok('main unpacks source then request SHA',ast.unparse(first[1])=='source_sha, request_sha = sys.argv[1:]')
corrected=save('command-template.json',new)
result=save('source-tests.json',{'schema':'persistent_string_promotion_capture_template_correction_source_tests_v1','checks':checks,'total':len(checks),'old_routed_fictional_argv':before,'corrected_routed_fictional_argv':after,'actual_loader_or_main_executed':False,'actual_command_issued':False,'proof_acceptance':False,'full_port_complete':False})
disposition=save('correction.json',{'schema':'persistent_string_promotion_capture_template_correction_v1','reason':'argv[7] was the root request path but main requires the source SHA; correct only this inert template value','rejected_template':{'path':str(H/'command-template.json'),'sha256':digest(oldraw)},'corrected_template':corrected,'unchanged_source':{'path':str(H/'prepare.py'),'sha256':source_sha},'source_tests':result,'old_packet_usable_for_dispatch':False,'old_packet_and_source_preserved':True,'root_review_path_unchanged':str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v4.json'),'actual_capture_run':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'corrected_template':corrected,'correction':disposition,'checks':len(checks),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
