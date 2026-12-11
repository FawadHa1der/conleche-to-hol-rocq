"""Adapt inherited fictional fixtures only after exact source generation."""
import ast,hashlib,json,types
from pathlib import Path
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence');H=E/'persistent-string-promotion-boundary-preparation-source-v5';OLD=E/'persistent-string-promotion-boundary-preparation-source-v4'
generation=json.loads((H/'source-generation.json').read_bytes());p=H/'prepare.py';raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==generation['source']['sha256']
s=(OLD/'test-fictional.py').read_text();changes={'persistent-string-promotion-boundary-preparation-source-v4':'persistent-string-promotion-boundary-preparation-source-v5','4282,1432216344':str(generation['expected_input_count'])+','+str(generation['expected_input_bytes']),'fictional_checks_v4':'fictional_checks_v5'}
for a,b in changes.items():assert s.count(a)==1;s=s.replace(a,b)
with(H/'test-fictional.py').open('x')as f:f.write(s)
with(H/'fixture-adaptation.json').open('x')as f:json.dump({'literal_changes':changes,'all_other_fixture_bytes_unchanged':True,'proof_acceptance':False,'full_port_complete':False},f,indent=2,sort_keys=True);f.write('\n')
cases=[]
def check(name,value):assert value,name;cases.append(name)
t=json.loads((H/'command-template.json').read_bytes());argv=t['argv'];d=generation['source']['sha256']
check('exact nine arguments and one null at8',len(argv)==9 and [i for i,v in enumerate(argv)if v is None]==[8])
check('source path and duplicated hash',argv[5:8]==[str(p),d,d])
nodes=[n for n in ast.parse(argv[4]).body if isinstance(n,ast.Assign)and any(isinstance(x,ast.Attribute)and isinstance(x.value,ast.Name)and x.value.id=='sys'and x.attr=='argv'for x in n.targets)]
check('exact loader routing assignment',len(nodes)==1 and ast.unparse(nodes[0])=='sys.argv = [p, *sys.argv[3:]]')
mock=types.SimpleNamespace(argv=['-c',*argv[5:8],'b'*64]);exec(compile(ast.Module(body=nodes,type_ignores=[]),'fictional-loader-routing','exec'),{'p':str(p),'sys':mock})
check('exact main source/request arguments',mock.argv==[str(p),d,'b'*64])
check('request path stays metadata',t['root_request_path'].endswith('root-disposition-v6.json')and t['root_request_path']not in argv)
main=next(n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)and n.name=='main');body=next(n for n in main.body if isinstance(n,ast.Try)).body
check('unchanged main argument predicate',ast.unparse(body[0])=="need(len(sys.argv) == 3, 'source SHA and root request SHA required')")
check('unchanged main source/request unpack',ast.unparse(body[1])=='source_sha, request_sha = sys.argv[1:]')
check('inert authority flags',all(t[k]is False for k in ['execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete']))
with(H/'routing-results.json').open('x')as f:json.dump({'checks':cases,'total':len(cases),'actual_loader_or_main_executed':False,'proof_acceptance':False,'full_port_complete':False},f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'source_routing_checks':len(cases),'inherited_fixture_adaptation_only':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
