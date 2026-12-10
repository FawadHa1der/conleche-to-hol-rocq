"""Source-only capture V3 templates and constants; never invoke operational functions."""
import ast,copy,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-preparation-source-v3';OLD=E/'persistent-string-promotion-boundary-preparation-source-v2'
sha=lambda b:hashlib.sha256(b).hexdigest()
read=lambda p:json.loads(p.read_bytes())
conservation=read(H/'conservation.json');base=(OLD/'prepare.py').read_bytes();source=(H/'prepare.py').read_bytes()
assert sha(base)=='abe2a23f09e92eaec8ee745ecf2c07c2040fde81b517ea5c5b389df86595149e' and sha(source)==conservation['successor']['sha256']
before=ast.parse(base);after=ast.parse(source);dump=lambda x:ast.dump(x,include_attributes=False);cases=[]
def check(name,value):assert value,name;cases.append(name)
defs=lambda tree:{n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
bd,ad=defs(before),defs(after)
check('exact25 definitions unchanged',set(bd)==set(ad) and len(ad)==25)
for name in bd:check('definition unchanged '+name,dump(bd[name])==dump(ad[name]))
changed={'SELF','ATTEMPT','DEST','REQUEST','RUNNER_REVIEW','BINDING','BINDING_SHA','MATERIALIZER','MATERIALIZER_SHA','MATERIALIZER_REVIEW','MATERIALIZER_REVIEW_SHA','EXPECTED_FILES','EXPECTED_BYTES'}
def stable(tree):return [dump(n) for n in tree.body if not(isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id in changed for t in n.targets))]
check('all other module AST unchanged',stable(before)==stable(after))
check('exact13 declared constant changes',set(conservation['changed_assignments'])==changed)
scope={'Path':Path};exec(compile(ast.Module(body=[n for n in after.body if isinstance(n,ast.Assign)],type_ignores=[]),'<source constants only>','exec'),scope)
for name,path in {'SELF':H/'prepare.py','ATTEMPT':E/'persistent-string-promotion-boundary-preparation-v3',
 'DEST':E/'persistent-string-promotion-boundary-bindings-v9','REQUEST':C/'persistent-string-promotion-boundary-preparation-root-disposition-v3.json',
 'RUNNER_REVIEW':C/'persistent-string-promotion-boundary-preparation-root-source-review-v3.json',
 'BINDING':E/'persistent-string-promotion-boundary-selection-v4/boundary-bindings.draft.json',
 'MATERIALIZER':E/'persistent-string-promotion-boundary-builder-source-v4/materialize_boundary.py',
 'MATERIALIZER_REVIEW':C/'persistent-string-promotion-boundary-builder-root-source-review-v4.json'}.items():check('fixed source label '+name,scope[name]==path)
check('fixedV4 source hash',scope['MATERIALIZER_SHA']=='b8613cf43381e69ba0f5823055a0fdcdca0e9d2831ac9e7a1fd205c6c032bcd5')
check('census metadata copied exactly',(scope['EXPECTED_FILES'],scope['EXPECTED_BYTES'])==(conservation['expected_input_count'],conservation['expected_input_bytes']))
check('binding digest copied exactly',scope['BINDING_SHA']==conservation['binding']['sha256'])
check('V4 root review digest copied exactly',scope['MATERIALIZER_REVIEW_SHA']==conservation['materializer_root_source_review']['sha256'])
check('caps unchanged',(scope['MAX_FILES'],scope['MAX_LEAF'],scope['MAX_TOTAL'])==(8192,256*2**20,2*2**30))
check('binding17 preparation14 request10 fields',(len(scope['BINDING_FIELDS'].split()),len(scope['PREPARATION_FIELDS'].split()),len(scope['REQUEST_FIELDS'].split()))==(17,14,10))
command=read(H/'command-template.json');oldcommand=read(OLD/'command-template.json');expected=copy.deepcopy(oldcommand)
expected['argv'][5]=str(H/'prepare.py');expected['argv'][6]=expected['argv'][7]=sha(source);expected['root_request_path']=str(scope['REQUEST'])
check('exact template changes only source and request metadata',command==expected)
check('nine argv with inert last slot',len(command['argv'])==9 and command['argv'][8] is None)
check('exact loader bytes unchanged',(H/'exact-source-dispatch-guard.py.txt').read_bytes()==(OLD/'exact-source-dispatch-guard.py.txt').read_bytes())
request=read(H/'root-request-template.json');oldrequest=read(OLD/'root-request-template.json');expected=copy.deepcopy(oldrequest)
expected.update(source={'path':str(scope['SELF']),'sha256':sha(source)},binding=conservation['binding'],materializer=conservation['materializer'],materializer_root_source_review=conservation['materializer_root_source_review'])
expected['runner_root_source_review']['path']=str(scope['RUNNER_REVIEW'])
check('tenfield request changes only fixed descriptors',request==expected and len(request)==10)
check('request remains inert',request['issued_utc'] is None and request['runner_root_source_review']['sha256'] is None and request['proof_acceptance'] is request['full_port_complete'] is False)
terminal=read(H/'terminal-collection-contract.json');expected=read(OLD/'terminal-collection-contract.json')
expected['collection_path']=str(E/'persistent-string-promotion-boundary-preparation-root-launch-v3/tool-terminal-collection.json')
expected['outcome_path']=str(E/'persistent-string-promotion-boundary-preparation-v3/outcome.json')
check('terminal contract only changes generation labels',terminal==expected)
check('full11 collection and20 outcome fields',len(terminal['collection_fields'])==11 and len(terminal['successful_outcome_fields'])==20)
check('complete start poll terminal collection required',terminal['all_start_poll_terminal_returns_required'] is True and terminal['terminal_exit_code_required']==0)
check('expected argv derives from reviewed template','never inferred from collected command' in terminal['expected_argv_origin'])
full=ast.unparse(ad['full_prepare']);main=ast.unparse(ad['main'])
check('full original binding and buffers passed exactly once',full.count("module['prepare'](binding, buffers)")==1)
check('no materialize or vector sorting','materialize(' not in full and 'sorted(' not in full)
check('complete pass and output ordering',main.index('result, history_raw, result_raw = full_prepare(')<main.index("ATTEMPT / 'second-pass.jsonl'")<main.index('for p, snapshot in inventory.items():')<main.index('DEST.mkdir(exist_ok=False)'))
check('selected census actual predicates use constants','len(pins) == EXPECTED_FILES' in ast.unparse(ad['preflight']) and 'total == EXPECTED_BYTES' in ast.unparse(ad['preflight']))
result={'schema':'persistent_string_promotion_boundary_preparation_source_conservation_tests_v3','source':conservation['successor'],'total':len(cases),'passed':cases,
 'operational_functions_invoked':False,'actual_binding_or_input_bytes_read':False,'actual_preparation_or_gate_issued':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'conservation-test-results.json').open('x') as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({k:result[k] for k in ('total','operational_functions_invoked','actual_binding_or_input_bytes_read','proof_acceptance','full_port_complete')},sort_keys=True))
