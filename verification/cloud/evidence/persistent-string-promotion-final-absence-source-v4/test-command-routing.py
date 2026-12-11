"""Pure AST routing tests; no loader, main, scan, capture or gate operation."""
import ast,hashlib,json,types
from pathlib import Path
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence');H=E/'persistent-string-promotion-final-absence-source-v4'
cases=[]
def check(name,value):assert value,name;cases.append(name)
for stem,filename in [('persistent-string-promotion-final-absence-source-v4','collector.py'),('persistent-string-promotion-gate-materialization-source-v2','materialize.py')]:
 p=E/stem;source=p/filename;raw=source.read_bytes();d=hashlib.sha256(raw).hexdigest();t=json.loads((p/'command-template.json').read_bytes());argv=t['argv']
 check(stem+' exact nine inert arguments',len(argv)==9 and [i for i,x in enumerate(argv)if x is None]==[8])
 check(stem+' duplicated source SHA',argv[5:8]==[str(source),d,d])
 nodes=[n for n in ast.parse(argv[4]).body if isinstance(n,ast.Assign)and any(isinstance(x,ast.Attribute)and isinstance(x.value,ast.Name)and x.value.id=='sys'and x.attr=='argv'for x in n.targets)]
 check(stem+' exact loader rewrite',len(nodes)==1 and ast.unparse(nodes[0])=='sys.argv = [p, *sys.argv[3:]]')
 mock=types.SimpleNamespace(argv=['-c',*argv[5:8],'a'*64])
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'fictional-routing','exec'),{'sys':mock,'p':str(source)})
 check(stem+' exact main source and request digests',mock.argv==[str(source),d,'a'*64])
 main=next(n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)and n.name=='main')
 check(stem+' unchanged main argument count predicate',any(isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='need'and n.args and isinstance(n.args[0],ast.Compare)and ast.unparse(n.args[0])=='len(sys.argv) == 3'for n in ast.walk(main)))
 check(stem+' no actual authority',t['execution_authorization']is False and t['proof_acceptance']is False and t['full_port_complete']is False)
result={'schema':'persistent_string_promotion_downstream_source_command_routing_v1','checks':cases,'total':len(cases),'actual_loader_or_main_executed':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'command-routing-results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'checks':len(cases),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
