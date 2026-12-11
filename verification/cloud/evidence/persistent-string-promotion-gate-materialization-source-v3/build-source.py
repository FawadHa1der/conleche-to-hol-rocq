"""Parameterized source-only writer generation; never invokes writer or materializer."""
import ast,copy,hashlib,json,re,sys
from pathlib import Path
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence';H=Path(__file__).parent
BASE=E/'persistent-string-promotion-gate-materialization-source-v2'
BASE_SHA='952e2ccb6da2e62ec218c7ede3e1a439d05260996c68d94828cc438c1e05639e'
MAT_SHA='ad1f2a7f47a02e1a6823122e16c463c037ca4bc730fd9c91b0ef1138e47f25cd'
GUARD_TEMPLATE=E/'persistent-string-promotion-recovery-gate-source-v11/guard-command-template.json'
GUARD_TEMPLATE_SHA='9ba19598bf58b01a1821e2e7848db6d96f6cdd03a782589e48074c811920ed1b'
PATH_PARAMETERS={
 'SELF':str(H/'materialize.py'),
 'ATTEMPT':str(E/'persistent-string-promotion-gate-materialization-v6'),
 'REQUEST':str(C/'persistent-string-promotion-gate-materialization-root-request-v6.json'),
 'ROOT_REVIEW':str(C/'persistent-string-promotion-gate-materialization-root-source-review-v3.json'),
 'CAPSULE':str(C/'persistent-string-promotion-final-boundary-review-root-capsule-v6.json'),
 'REPORT':str(E/'persistent-string-promotion-final-boundary-review-v6/independent-final-boundary-review.json'),
 'PREPARATION_ACCEPTANCE':str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json'),
 'BOUNDARY_ACCEPTANCE':str(C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v6.json'),
 'BOUNDARY_COLLECTION':str(E/'persistent-string-promotion-final-boundary-review-root-launch-v6/tool-terminal-collection.json'),
 'DEST':str(E/'persistent-string-promotion-boundary-bindings-v6'),
 'MATERIALIZER':str(E/'persistent-string-promotion-boundary-builder-source-v6/materialize_boundary.py'),
 'MATERIALIZER_REVIEW':str(C/'persistent-string-promotion-boundary-builder-root-source-review-v6.json'),
}
PARAMETER_NAMES=set(PATH_PARAMETERS)|{'MATERIALIZER_SHA','MATERIALIZER_REVIEW_SHA'}
def need(v,m):
 if not v:raise ValueError(m)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def validate_parameters(parameters):
 need(type(parameters)is dict and set(parameters)==PARAMETER_NAMES,'exact14 writer source parameters')
 for k,v in PATH_PARAMETERS.items():need(type(parameters[k])is str and parameters[k]==v,'fixed new writer path '+k)
 need(parameters['MATERIALIZER_SHA']==MAT_SHA,'exact finalized MAT6 source')
 h=parameters['MATERIALIZER_REVIEW_SHA'];need(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,'MAT6 root source review must be resolved before generation')
 return parameters
def render_source(baseline,parameters):
 """Pure transformation of fourteen assignments; no source execution or filesystem reads."""
 validate_parameters(parameters);need(type(baseline)is str and sha(baseline.encode())==BASE_SHA,'fixed writerV2 baseline')
 source=baseline;tree=ast.parse(baseline);nodes={n.targets[0].id:n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
 need(PARAMETER_NAMES<=set(nodes),'complete writer parameter assignments')
 for key in sorted(PARAMETER_NAMES):
  segment=ast.get_source_segment(baseline,nodes[key]);need(source.count(segment)==1,'unique assignment '+key)
  value=repr(parameters[key]) if key.endswith('_SHA')else 'Path('+repr(parameters[key])+')'
  source=source.replace(segment,key+'='+value,1)
 old,new=ast.parse(baseline),ast.parse(source)
 def stripped(t):
  return ast.Module(body=[n for n in t.body if not(isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in PARAMETER_NAMES)],type_ignores=[])
 need(ast.dump(stripped(old))==ast.dump(stripped(new)),'all other module AST must be unchanged')
 def definitions(raw,t):return {n.name:ast.get_source_segment(raw,n)for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 od,nd=definitions(baseline,old),definitions(source,new);need(od==nd and len(od)==32,'all32 functions/classes must remain byte identical')
 return source
def render_templates(source,command,request,terminal,guard_raw):
 """Pure derived inert templates; future actual descriptors and authority stay unresolved."""
 source_ref={'path':PATH_PARAMETERS['SELF'],'sha256':sha(source.encode())}
 command=copy.deepcopy(command);argv=command['argv']
 need(len(argv)==9 and argv[-1]is None and argv[6]==argv[7]==BASE_SHA,'baseline writer argv contract')
 argv[5]=source_ref['path'];argv[6]=argv[7]=source_ref['sha256'];command['root_request_path']=PATH_PARAMETERS['REQUEST']
 need([i for i,v in enumerate(argv)if v is None]==[8],'only requestSHA unresolved')
 request=copy.deepcopy(request);request['source']=source_ref
 terminal=copy.deepcopy(terminal);terminal['collection_path']=str(E/'persistent-string-promotion-gate-materialization-root-launch-v6/tool-terminal-collection.json');terminal['outcome_path']=str(E/'persistent-string-promotion-gate-materialization-v6/outcome.json')
 need(terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc'],'per-poll timestamps remain required')
 need(type(guard_raw)is bytes and sha(guard_raw)==GUARD_TEMPLATE_SHA,'exact V11 guard dispatch template')
 guard=json.loads(guard_raw);need(guard['argv'][7]==str(E/'persistent-string-promotion-boundary-bindings-v6/root-one-shot-gate.json')and guard['argv'][-1]is None,'only new unused gate output')
 return {'command-template.json':command,'root-request-template.json':request,'terminal-collection-contract.json':terminal},source_ref
def build(config_path):
 """Only called after root supplies the frozen MAT6 source-review descriptor."""
 checked={}
 def read(p,h=None):
  p=Path(p);b=p.read_bytes();d=sha(b);need(h is None or h==d,'source changed '+str(p));checked[str(p)]=d;return b
 def doc(p,h=None):return json.loads(read(p,h))
 config=doc(config_path);need(config['schema']=='promotion_gate_writer_v3_source_parameters_v1','source parameter schema')
 need(config['execution_authorization']is False and config['proof_acceptance']is False and config['full_port_complete']is False,'inert generator config')
 parameters=validate_parameters(config['writer_parameters']);baseline=read(BASE/'materialize.py',BASE_SHA).decode()
 read(parameters['MATERIALIZER'],parameters['MATERIALIZER_SHA'])
 review=doc(parameters['MATERIALIZER_REVIEW'],parameters['MATERIALIZER_REVIEW_SHA'])
 need(review['schema']=='persistent_string_promotion_boundary_builder_root_source_review_v6'and review['issuer']=='root'and review['source_review_passed']is True and review['blocking_findings']==[],'exact reviewed MAT6 source')
 need(review['source']=={'path':parameters['MATERIALIZER'],'sha256':MAT_SHA}and review['checked_files'].get(parameters['MATERIALIZER'])==MAT_SHA,'review binds exact finalized materializer')
 for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):need(review[k]is False,'MAT source review scope '+k)
 peer_ref=review['independent_source_review'];need(peer_ref['path']==str(C/'persistent-string-promotion-boundary-builder-independent-source-review-v6.json'),'fixed MAT6 peer review')
 peer=doc(peer_ref['path'],peer_ref['sha256']);need(peer['source_review_passed']is True and peer['blocking_findings']==[]and peer['checked_files'].get(parameters['MATERIALIZER'])==MAT_SHA,'independent MAT6 source clearance')
 source=render_source(baseline,parameters)
 command=doc(BASE/'command-template.json','684118edf1a7255c7690985705607b7fedd99fa1b4924597bca9bdf467c24d82')
 request=doc(BASE/'root-request-template.json','911b0469c703a38c0083bbbb8232dda0b8d8c4bd510cb305b033d412efd536c4')
 terminal=doc(BASE/'terminal-collection-contract.json','269f1a12a7417cf1e9d7a0fa0d07308797e671f016900fad15d9a2c3538d38ab')
 guard_raw=read(GUARD_TEMPLATE,GUARD_TEMPLATE_SHA);templates,source_ref=render_templates(source,command,request,terminal,guard_raw)
 with(H/'materialize.py').open('x')as f:f.write(source)
 for name,value in templates.items():
  with(H/name).open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
 (H/'guard-command-template.json').open('xb').write(guard_raw)
 record={'schema':'promotion_gate_writer_v3_generated_source_v1','baseline':{'path':str(BASE/'materialize.py'),'sha256':BASE_SHA},'source':source_ref,'source_parameters':parameters,'checked_source_files':checked,'changed_assignments':sorted(PARAMETER_NAMES),'changed_functions':[],'all32_definitions_byte_identical':True,'other_module_AST_identical':True,'guard_command_template':{'path':str(H/'guard-command-template.json'),'sha256':GUARD_TEMPLATE_SHA},'future_runtime_anchor_hashes_embedded':False,'actual_prepare_materialize_capture_scan_gate_job_performed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
 with(H/'source-generation.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
 return source_ref
if __name__=='__main__':
 need(len(sys.argv)==2,'resolved source parameter JSON required')
 print(json.dumps({'source':build(sys.argv[1]),'actual_gate_issued':False,'full_port_complete':False}))
