"""Validate generated writer source and templates without running its physical operations."""
import ast,hashlib,json
from pathlib import Path
H=Path(__file__).parent;R=H.parents[3];checks=[];checked={}
def read(p,h=None):
 p=Path(p);p=p if p.is_absolute()else R/p;b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d,(str(p),d,h);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def check(n,v):
 if not v:raise AssertionError(n)
 checks.append(n)
record=doc(H/'source-generation.json');baseline=read(record['baseline']['path'],record['baseline']['sha256']).decode();source=read(record['source']['path'],record['source']['sha256']).decode()
for p,h in record['checked_source_files'].items():read(p,h)
params=doc(H/'source-parameters.resolved.json','4eff353df89b40200b1dec0b4c0ae32db796063147ba3f0a5da0b2ae344901c7')
builder={'__name__':'_pure_generator_candidate_check','__file__':str(H/'build-source.py')};exec(compile(read(H/'build-source.py'),str(H/'build-source.py'),'exec'),builder)
check('candidate exact pure fourteen-assignment transformation',builder['render_source'](baseline,params['writer_parameters'])==source)
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
before,after=defs(baseline),defs(source);check('all32 function/class definitions preserved',len(before)==32 and before==after)
for n in sorted(before):check('byte-identical '+n,before[n]==after[n])
check('record names exact14 changed assignments',set(record['changed_assignments'])==builder['PARAMETER_NAMES']and len(record['changed_assignments'])==14)
check('no semantic function changes declared',record['changed_functions']==[]and record['all32_definitions_byte_identical']is True and record['other_module_AST_identical']is True)
root=doc(params['writer_parameters']['MATERIALIZER_REVIEW'],'e36f17b3559704658800fb9a07eaa101414d656acbb7d10899180b2639f0f280')
peer=doc(root['independent_source_review']['path'],'dfe21ca85cce9d57921eaa8466003616e75506857fa97621a960812df3fcbe07')
check('final MAT source equals root descriptor',root['source']=={'path':params['writer_parameters']['MATERIALIZER'],'sha256':'ad1f2a7f47a02e1a6823122e16c463c037ca4bc730fd9c91b0ef1138e47f25cd'})
check('both MAT source reviews passed',root['source_review_passed']is peer['source_review_passed']is True and root['blocking_findings']==peer['blocking_findings']==[])
command=doc(H/'command-template.json');request=doc(H/'root-request-template.json');contract=doc(H/'terminal-collection-contract.json');guard_raw=read(H/'guard-command-template.json','9ba19598bf58b01a1821e2e7848db6d96f6cdd03a782589e48074c811920ed1b');guard=json.loads(guard_raw)
original_command=doc(builder['BASE']/'command-template.json');original_request=doc(builder['BASE']/'root-request-template.json');original_contract=doc(builder['BASE']/'terminal-collection-contract.json')
templates,source_ref=builder['render_templates'](source,original_command,original_request,original_contract,guard_raw)
check('all generated JSON templates exactly derived',templates=={'command-template.json':command,'root-request-template.json':request,'terminal-collection-contract.json':contract})
check('source descriptor matches generated candidate',source_ref==record['source'])
check('writer nine argv handoff unchanged',len(command['argv'])==9 and command['argv'][6]==command['argv'][7]==source_ref['sha256'] and command['argv'][8]is None)
check('guard exact V11 frame and new gate path',guard['argv'][5].endswith('/run-persistent-string-promotion-guard-v11.py')and guard['argv'][7].endswith('/persistent-string-promotion-boundary-bindings-v6/root-one-shot-gate.json')and guard['argv'][8]is None)
check('root request future descriptors remain null',all(request[k]is None for k in ('issued_utc','root_source_review','capsule','independent_boundary_review','preparation_root_acceptance','boundary_root_acceptance')))
check('per-poll timestamps mandatory for future actual writer',contract['poll_fields']==['tool','arguments','tool_result','recorded_utc'])
check('new actual terminal collection path',contract['collection_path'].endswith('/persistent-string-promotion-gate-materialization-root-launch-v6/tool-terminal-collection.json'))
check('new writer attempt outcome path',contract['outcome_path'].endswith('/persistent-string-promotion-gate-materialization-v6/outcome.json'))
check('all ten future actual source-interface hashes remain unresolved',len(params['future_actual_anchors'])==10 and all(v['sha256']is None for v in params['future_actual_anchors'].values()))
for value in (record,params,command,request,contract,guard):check('no acceptance/authority in '+value['schema'],value['proof_acceptance']is value['full_port_complete']is False)
read(Path(__file__))
result={'schema':'promotion_gate_writer_v3_candidate_source_checks_v1','check_count':len(checks),'checks':checks,'checked_source_files':checked,'actual_writer_main_executed':False,'actual_prepare_materialize_capture_scan_gate_job_performed':False,'scope':'Finite source and source-review metadata authentication, pure exact source transformation and template/argv/terminal-contract checks. No writer physical reader, main, materializer prepare/materialize, archive or proof execution.','execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'candidate-test-results.json'
with p.open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'checks':len(checks),'result_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'writer_source_sha256':source_ref['sha256'],'full_port_complete':False}))
