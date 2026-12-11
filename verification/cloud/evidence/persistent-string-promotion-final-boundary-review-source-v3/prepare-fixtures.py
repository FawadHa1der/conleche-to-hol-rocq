"""Adapt inherited source-only fixtures; never exercise actual review inputs."""
import ast,hashlib,json,types
from pathlib import Path
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence');H=E/'persistent-string-promotion-final-boundary-review-source-v3';OLD=E/'persistent-string-promotion-final-boundary-review-source-v2'
generation=json.loads((H/'source-generation.json').read_bytes());p=H/'review.py';raw=p.read_bytes();source_sha=hashlib.sha256(raw).hexdigest();assert source_sha==generation['source']['sha256']
oldsha='af9593df5b1547000274bf5c8b481048f6bb320c33153d78691761b616ee3f1b';records={}
for name in ('test-fictional.py','test-lifecycle.py'):
 old=(OLD/name).read_text();s=old
 changes={'persistent-string-promotion-final-boundary-review-source-v2':'persistent-string-promotion-final-boundary-review-source-v3',oldsha:source_sha}
 if name=='test-fictional.py':changes.update({'236/20':'351/33','i%20':'i%33','range(234)':'range(349)','range(20000,20020)':'range(20000,20033)','[72360,87689]':'[35992,46479,72360,87689]','append-order236 vector and full20':'append-order351 vector and full33','source_fixtures_v2':'source_fixtures_v3'})
 for a,b in changes.items():assert a in s,a;s=s.replace(a,b)
 with(H/name).open('x')as f:f.write(s)
 records[name]={'predecessor':{'path':str(OLD/name),'sha256':hashlib.sha256(old.encode()).hexdigest()},'literal_changes':changes,'all_other_bytes_unchanged':True}
with(H/'fixture-adaptation.json').open('x')as f:json.dump(records,f,indent=2,sort_keys=True);f.write('\n')
cases=[]
def check(label,value):assert value,label;cases.append(label)
template=json.loads((H/'command-template.json').read_bytes());argv=template['argv']
check('exact nine inert args',len(argv)==9 and [i for i,v in enumerate(argv)if v is None]==[8])
check('exact duplicated source digest',argv[5:8]==[str(p),source_sha,source_sha])
nodes=[n for n in ast.parse(argv[4]).body if isinstance(n,ast.Assign)and any(isinstance(x,ast.Attribute)and isinstance(x.value,ast.Name)and x.value.id=='sys'and x.attr=='argv'for x in n.targets)]
check('exact loader rewrite',len(nodes)==1 and ast.unparse(nodes[0])=='sys.argv = [p, *sys.argv[3:]]')
mock=types.SimpleNamespace(argv=['-c',*argv[5:8],'c'*64]);exec(compile(ast.Module(body=nodes,type_ignores=[]),'fictional-loader-routing','exec'),{'p':str(p),'sys':mock})
check('exact main source/capsule arguments',mock.argv==[str(p),source_sha,'c'*64])
main=next(n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)and n.name=='main')
check('main exact argc remains',any(isinstance(n,ast.Compare)and ast.unparse(n)=='len(sys.argv) == 3'for n in ast.walk(main)))
check('no execution authority',all(template[k]is False for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete')))
with(H/'routing-results.json').open('x')as f:json.dump({'checks':cases,'total':len(cases),'actual_loader_or_main_executed':False,'proof_acceptance':False,'full_port_complete':False},f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'routing_checks':len(cases),'inherited_fictional_suites_adapted':2,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
