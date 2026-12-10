"""Pure exact loader/main argument handoff; no loader I/O or capture main call."""
import ast,copy,hashlib,json,types
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence'
H=E/'persistent-string-promotion-boundary-preparation-source-v4';P=E/'persistent-string-promotion-boundary-preparation-template-independent-v1'
checked={}
def read(path,sha):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==sha;checked[str(path)]=sha;return raw
source=read(H/'prepare.py','9e3ba4dff3d903031a6b8a2bf262b5bea227fd302ec9391ee6d0aad7bbeb0ef0')
template=json.loads(read(H/'command-template.json','8ebf3dfc64921cb67df9cb2e498166d3cf009303cbaa0df01421a50ab630a9e6'))
legacy=json.loads(read(E/'persistent-string-promotion-boundary-preparation-source-v3/command-template.json','800e4bd4fd323bfe2be03d92981bac261e23dc9c08bb39066bd6790cdea0573e'))
loader=ast.parse(template['argv'][4])
handoff=[n for n in loader.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Attribute)and isinstance(t.value,ast.Name)and t.value.id=='sys'and t.attr=='argv'for t in n.targets)]
assert len(handoff)==1
main=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)and n.name=='main')
trybody=next(n for n in main.body if isinstance(n,ast.Try)).body
consumer=trybody[:2]
assert isinstance(consumer[0],ast.Expr)and isinstance(consumer[0].value,ast.Call)and consumer[0].value.func.id=='need'
assert isinstance(consumer[1],ast.Assign)and ast.dump(consumer[1].targets[0],include_attributes=False)==ast.dump(ast.parse('source_sha,request_sha=x').body[0].targets[0],include_attributes=False)
request_sha='f'*64
def need(v,m):
 if not v:raise ValueError(m)
def simulate(argv):
 assert len(argv)==9 and argv[8]is None
 actual=list(argv);actual[8]=request_sha
 ns={'sys':types.SimpleNamespace(argv=['-c',*actual[5:]]),'p':actual[5],'need':need}
 exec(compile(ast.Module(body=handoff,type_ignores=[]),'<exact loader sys.argv assignment only>','exec'),ns)
 exec(compile(ast.Module(body=consumer,type_ignores=[]),'<exact main argument count/unpack only>','exec'),ns)
 return {'main_argv':ns['sys'].argv,'source_sha_received':ns['source_sha'],'request_sha_received':ns['request_sha']}
bad=simulate(template['argv']);assert bad['source_sha_received']==str(R/'verification/cloud/persistent-string-promotion-boundary-preparation-root-disposition-v5.json')
assert bad['source_sha_received']!=template['argv'][6]and bad['request_sha_received']==request_sha
corrected=copy.deepcopy(template['argv']);corrected[7]=corrected[6];good=simulate(corrected)
assert good['source_sha_received']==template['argv'][6]and good['request_sha_received']==request_sha
assert legacy['argv'][6]==legacy['argv'][7]and template['argv'][:5]==legacy['argv'][:5]
result={'schema':'capture_v4_exact_loader_main_argument_counterexample_v1','checked_files':checked,
 'rejected_frozen_template':bad,'fictional_corrected_argument_only':good,'fictional_request_digest':request_sha,
 'argument7_must_duplicate_checked_source_hash':True,'prior54_checks_wrongly_assumed_request_path_slot':True,
 'executed_only_exact_argv_assignment_and_count_unpack':True,'loader_filesystem_or_runtime_checks_executed':False,'capture_main_called':False,
 'actual_request_or_binding_opened':False,'actual_capture_executed':False,'proof_acceptance':False,'full_port_complete':False}
with(P/'handoff-counterexample.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'counterexample_preserved':True,'source_hash_received_from_bad_template':bad['source_sha_received'],'corrected_fictional_argument_handoff_passed':True,'actual_capture_executed':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
