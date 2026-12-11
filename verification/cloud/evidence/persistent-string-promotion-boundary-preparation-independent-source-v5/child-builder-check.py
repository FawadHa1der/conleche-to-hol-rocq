from pathlib import Path,PurePosixPath
from types import SimpleNamespace
import ast,hashlib,json
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
pins={E/'persistent-string-promotion-boundary-preparation-source-v5/build-v5.py':'83f54397310676e29295d705ee49b96ed8a4e38922d502a8b3280dbdb7697aca',E/'persistent-string-promotion-boundary-preparation-source-v4/prepare.py':'9e3ba4dff3d903031a6b8a2bf262b5bea227fd302ec9391ee6d0aad7bbeb0ef0',E/'persistent-string-promotion-boundary-preparation-template-correction-v4/command-template.json':'0702dfb50ce9f1c8e29007f3a154d016de68f63b2efd65055926e9bded1c31f3'}
data={}
for p,h in pins.items():
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h;data[p.name]=b
builder=ast.parse(data['build-v5.py']);source=data['prepare.py'].decode();template=json.loads(data['command-template.json']);cases=[]
ns={'ast':ast,'E':PurePosixPath(str(E)),'C':PurePosixPath(str(E.parent)),'a':SimpleNamespace(binding_sha256='a'*64,input_count=4321,input_bytes=1456789012)}
func=next(n for n in builder.body if isinstance(n,ast.FunctionDef)and n.name=='set_constants')
valuesnode=next(n for n in builder.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='values')
exec(compile(ast.Module(body=[func,valuesnode],type_ignores=[]),'<selected pure source rewrite only>','exec'),ns)
expected={'SELF','ATTEMPT','REQUEST','RUNNER_REVIEW','BINDING','BINDING_SHA','EXPECTED_FILES','EXPECTED_BYTES'}
assert set(ns['values'])==expected;cases.append('exact eight intended assignments')
new=ns['set_constants'](source,ns['values']);a,b=ast.parse(source),ast.parse(new)
def defs(t):return {n.name:ast.dump(n,include_attributes=False)for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert defs(a)==defs(b)and len(defs(a))==25;cases.append('all25 function/class ASTs conserved')
def remain(t):return [ast.dump(n,include_attributes=False)for n in t.body if not(isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in expected)]
assert remain(a)==remain(b);cases.append('all nonselected module AST conserved')
assert 'EXPECTED_FILES = 4321;EXPECTED_BYTES = 1456789012' in new;cases.append('adjacent semicolon assignments both replaced')
ns['set_constants']("PREFIX='é';A = 1; B = 2\nTAIL='字'\n",{'A':'300','B':'400'})
assert ns['set_constants']("PREFIX='é';A = 1; B = 2\nTAIL='字'\n",{'A':'300','B':'400'})=="PREFIX='é';A = 300; B = 400\nTAIL='字'\n";cases.append('UTF8 byte columns retain nonselected bytes')
assert ns['set_constants']('A = (\n 1\n)\nB = 2\n',{'A':'9'})=='A = 9\nB = 2\n';cases.append('multiline span exact')
assert ns['set_constants']('A = 1\r\nB = 2\r\n',{'A':'9'})=='A = 9\r\nB = 2\r\n';cases.append('CRLF preserved')
for label,s,v in [('duplicate selected','A=1\nA=2\n',{'A':'9'}),('missing selected','B=1\n',{'A':'9'}),('chained target','A=B=1\n',{'A':'9'})]:
 try:ns['set_constants'](s,v)
 except AssertionError:cases.append(label+' refused')
 else:raise AssertionError(label)
assert len(template['argv'])==9 and template['argv'][-1]is None
srcpath=str(E/'persistent-string-promotion-boundary-preparation-source-v5/prepare.py');sha=hashlib.sha256(new.encode()).hexdigest();t=json.loads(json.dumps(template));t['argv'][5:8]=[srcpath,sha,sha]
assert t['argv'][:5]==template['argv'][:5]and t['argv'][-1]is None;cases.append('exact predecessor loader and inert request preserved')
loader=ast.parse(t['argv'][4]);rewrite=next(n for n in loader.body if isinstance(n,ast.Assign)and any(isinstance(x,ast.Attribute)and isinstance(x.value,ast.Name)and x.value.id=='sys'and x.attr=='argv'for x in n.targets))
fake=SimpleNamespace(argv=['-c',srcpath,sha,sha,'b'*64]);scope={'sys':fake,'p':srcpath};exec(compile(ast.Module(body=[rewrite],type_ignores=[]),'<argv assignment only>','exec'),scope)
assert fake.argv==[srcpath,sha,'b'*64]and len(fake.argv)==3;cases.append('duplicated SHA reaches capture main as source hash')
fake=SimpleNamespace(argv=['-c',srcpath,sha,'b'*64]);scope={'sys':fake,'p':srcpath};exec(compile(ast.Module(body=[rewrite],type_ignores=[]),'<argv assignment only>','exec'),scope)
assert len(fake.argv)==2;cases.append('omitted duplicate would fail unchanged main arity')
assert "need(len(sys.argv)==3,'source SHA and root request SHA required')"in source;cases.append('unchanged main requires exact source and request hash')
print(json.dumps({'source_only_checks':len(cases),'checks':cases,'source_paths_and_pins':{str(p):h for p,h in pins.items()},'builder_main_executed':False,'actual_binding_payload_or_runtime_read':False,'report_files_written':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
