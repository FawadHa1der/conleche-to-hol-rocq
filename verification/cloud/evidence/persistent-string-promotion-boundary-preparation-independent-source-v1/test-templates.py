"""Independent frozen source/template contracts; no dispatch or operational reads."""
import ast,hashlib,json
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');A=C/'evidence/persistent-string-promotion-boundary-preparation-source-v1';I=A.parent/'persistent-string-promotion-boundary-preparation-independent-source-v1'
expected={'prepare.py':'6812dc9e246a508b648ba0c420ac0aabf7a02f81a72e64cb21863808712d54ac','command-template.json':'6248cb6d7a326463bb101463aeaf20c0b9ea9cf46d0287739919bda05f381795','root-request-template.json':'d473c1ad8ec596734e9fe0c293e7dadea14f66bd460027eb0899a48c28ae620c','terminal-collection-contract.json':'a3d0f4cf629687d1ca5f82a9861a8500d6a289417b796180ec11f952921a6b8f','exact-source-dispatch-guard.py.txt':'3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'}
data={}
for name,d in expected.items():
 b=(A/name).read_bytes();assert hashlib.sha256(b).hexdigest()==d;data[name]=b
source=data['prepare.py'];n={'__name__':'_template_contract_test'};exec(compile(source,str(A/'prepare.py'),'exec'),n)
cmd=json.loads(data['command-template.json']);req=json.loads(data['root-request-template.json']);terminal=json.loads(data['terminal-collection-contract.json']);cases=[]
def check(name,v):assert v,name;cases.append(name)
argv=cmd['argv']
check('command exactly9 args and only final argv null',len(argv)==9 and [i for i,v in enumerate(argv)if v is None]==[8])
check('selected isolated unoptimized Python descriptor',argv[:4]==[n['PYTHON'],'-I','-B','-c'])
check('dispatch guard exactly unchanged source buffer',argv[4].encode()==data['exact-source-dispatch-guard.py.txt'])
check('loader path and duplicate source SHA yield exact main argv',argv[5:8]==[str(n['SELF']),expected['prepare.py'],expected['prepare.py']])
check('command fixed root request path and working directory',cmd['root_request_path']==str(n['REQUEST'])and cmd['cwd']==str(n['ROOT']))
check('command flags and late-bound actual controls inert',all(cmd[k]is False for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))and all(cmd[k]is None for k in ('actual_command_request','actual_root_request','actual_tool_terminal_collection')))
check('root request exact10 fields',set(req)==set(n['REQUEST_FIELDS'].split())and len(req)==10)
check('root request remains inert until root issuance and clearance',req['issued_utc']is None and req['runner_root_source_review']['sha256']is None and req['proof_acceptance']is False and req['full_port_complete']is False)
check('root request fixed binding source materializer and root review',req['binding']==n['ref'](n['BINDING'],n['BINDING_SHA'])and req['source']==n['ref'](n['SELF'],expected['prepare.py'])and req['materializer']==n['ref'](n['MATERIALIZER'],n['MATERIALIZER_SHA'])and req['materializer_root_source_review']==n['ref'](n['MATERIALIZER_REVIEW'],n['MATERIALIZER_REVIEW_SHA']))
tree=ast.parse(source);main=next(x for x in tree.body if isinstance(x,ast.FunctionDef)and x.name=='main')
out=next(x.value for x in ast.walk(main)if isinstance(x,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='outcome'for t in x.targets))
fields=[x.value for x in out.keys]
check('successful outcome exact20 declared fields match source',len(fields)==20 and set(fields)==set(terminal['successful_outcome_fields']))
check('complete collection exact11 required fields',len(terminal['collection_fields'])==len(set(terminal['collection_fields']))==11 and terminal['all_start_poll_terminal_returns_required']is True)
check('collection expected command originates reviewed template not collected command','never inferred from collected command'in terminal['expected_argv_origin'])
check('collection closed path schema and exit0 contract',terminal['collection_path']==str(A.parent/'persistent-string-promotion-boundary-preparation-root-launch-v1/tool-terminal-collection.json')and terminal['terminal_exit_code_required']==0)
check('collection and outcome give no proof/compiler/execution authority',all(terminal[k]is False for k in ('actual_full_preparation_accepted','compiler_launch_authorized','execution_authorization','proof_acceptance','full_port_complete')))
check('fixed history and preparation exact14 source fields',len(n['PREPARATION_FIELDS'].split())==14 and n['DEST']==A.parent/'persistent-string-promotion-boundary-bindings-v8')
guard=ast.parse(data['exact-source-dispatch-guard.py.txt']);bound=next(x for x in guard.body if isinstance(x,ast.FunctionDef)and x.name=='bound')
check('bootstrap helper streams 1MiB and selected Python uses retain false','stream.read(1048576)'in ast.unparse(bound)and any(isinstance(x,ast.Expr)and isinstance(x.value,ast.Call)and isinstance(x.value.func,ast.Name)and x.value.func.id=='bound'and len(x.value.args)==3 and isinstance(x.value.args[-1],ast.Constant)and x.value.args[-1].value is False for x in guard.body))
r={'schema':'persistent_string_promotion_boundary_preparation_independent_template_checks_v1','count':len(cases),'cases':cases,'all_passed':True,'bootstrap_scope_note':'Existing exact-source guard verifies fixed selected interpreter/source before main inventory; main preflight applies before its finite selected-input passes. Guard itself has no leaf-size cap. Root disposition of this scope note is recorded separately.','actual_dispatch_executed':False,'actual_binding_read':False,'proof_acceptance':False,'full_port_complete':False}
p=I/'template-results.json';p.open('x').write(json.dumps(r,sort_keys=True,indent=2)+'\n');print(len(cases),hashlib.sha256(p.read_bytes()).hexdigest())
