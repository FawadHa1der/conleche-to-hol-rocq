"""Fictional source generation and pure new-path interfaces. No writer or physical reader runs."""
import ast,copy,hashlib,json
from pathlib import Path
H=Path(__file__).parent;checks=[];checked={}
def read(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,str(p);checked[str(p)]=d;return b
def check(n,v):
 if not v:raise AssertionError(n)
 checks.append(n)
def reject(n,fn):
 try:fn()
 except ValueError:checks.append(n)
 else:raise AssertionError(n+' unexpectedly accepted')
builder=H/'build-source.py';ns={'__name__':'_source_generator_fixture','__file__':str(builder)};exec(compile(read(builder),str(builder),'exec'),ns)
config=json.loads(read(H/'source-parameters.template.json'));p=copy.deepcopy(config['writer_parameters'])
check('one pending static review hash',p['MATERIALIZER_REVIEW_SHA']is None)
check('all ten future actual hashes unresolved',len(config['future_actual_anchors'])==10 and all(x['sha256']is None for x in config['future_actual_anchors'].values()))
reject('null MAT review blocks source generation',lambda:ns['validate_parameters'](p))
baseline=read(ns['BASE']/'materialize.py',ns['BASE_SHA']).decode()
fictional=copy.deepcopy(p);fictional['MATERIALIZER_REVIEW_SHA']='f'*64
source=ns['render_source'](baseline,fictional)
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
before,after=defs(baseline),defs(source)
check('all32 source definitions byte-identical',len(before)==32 and before==after)
for n in ('read_leaf','inspect_leaf','ancestors','check_identity','derive_final_map','validate_request','validate_attestations','request_chronology','load_materializer','compare_prepared','main'):check('unchanged critical '+n,before[n]==after[n])
for key in ns['PATH_PARAMETERS']:
 bad=copy.deepcopy(fictional);bad[key]='/workspace/incorrect'
 reject('reject wrong generation path '+key,lambda bad=bad:ns['validate_parameters'](bad))
for h in ('0'*63,'g'*64,True,None):
 bad=copy.deepcopy(fictional);bad['MATERIALIZER_REVIEW_SHA']=h;reject('reject malformed static hash '+str(h),lambda bad=bad:ns['validate_parameters'](bad))
bad=copy.deepcopy(fictional);bad['MATERIALIZER_SHA']='0'*64;reject('reject wrong MAT source digest',lambda:ns['validate_parameters'](bad))
bad=copy.deepcopy(fictional);bad['unexpected']=None;reject('reject additional source parameter',lambda:ns['validate_parameters'](bad))
reject('reject changed writer baseline',lambda:ns['render_source'](baseline+'\n',fictional))
base=ns['BASE'];command=json.loads(read(base/'command-template.json','684118edf1a7255c7690985705607b7fedd99fa1b4924597bca9bdf467c24d82'));request=json.loads(read(base/'root-request-template.json','911b0469c703a38c0083bbbb8232dda0b8d8c4bd510cb305b033d412efd536c4'));terminal=json.loads(read(base/'terminal-collection-contract.json','269f1a12a7417cf1e9d7a0fa0d07308797e671f016900fad15d9a2c3538d38ab'))
guard=read(ns['GUARD_TEMPLATE'],ns['GUARD_TEMPLATE_SHA']);templates,source_ref=ns['render_templates'](source,command,request,terminal,guard)
cmd=templates['command-template.json'];req=templates['root-request-template.json'];tc=templates['terminal-collection-contract.json']
check('loader argv first five entries unchanged',cmd['argv'][:5]==command['argv'][:5])
check('both writer SHA handoff positions same',cmd['argv'][5]==source_ref['path'] and cmd['argv'][6]==cmd['argv'][7]==source_ref['sha256'])
check('only root request SHA remains argv null',[i for i,v in enumerate(cmd['argv'])if v is None]==[8])
check('fresh root request v6',cmd['root_request_path']==fictional['REQUEST'])
check('root request source only delta',{k:v for k,v in req.items()if k!='source'}=={k:v for k,v in request.items()if k!='source'})
check('all runtime request authority stays false',all(req[k]is False for k in ('one_shot','serial_slot_assigned','no_intervening_command_jobs','late_gate_utc_after_capture_authorized','proof_acceptance','full_port_complete')))
check('terminal all fields except output paths unchanged',{k:v for k,v in tc.items()if k not in ('collection_path','outcome_path')}=={k:v for k,v in terminal.items()if k not in ('collection_path','outcome_path')})
check('terminal retains per-poll clock metadata',tc['poll_fields']==['tool','arguments','tool_result','recorded_utc'])
check('terminal requires complete actual returns',tc['all_start_poll_terminal_returns_required']is True and tc['terminal_exit_code_required']==0)
check('new V11 guard gate fixed to V6',json.loads(guard)['argv'][7].endswith('/persistent-string-promotion-boundary-bindings-v6/root-one-shot-gate.json'))
reject('reject alternate guard template',lambda:ns['render_templates'](source,command,request,terminal,guard+b'\n'))
# Execute definitions only; do not call main, reader functions, materializer or file output functions.
w={'__name__':'_fictional_writer_pure_interface','__file__':fictional['SELF']};exec(compile(source,'<fictional resolved writer source>','exec'),w)
valid=copy.deepcopy(req);valid['issued_utc']='2026-12-11T00:00:00+00:00'
for key in ('one_shot','serial_slot_assigned','no_intervening_command_jobs','late_gate_utc_after_capture_authorized'):valid[key]=True
for key,glob in [('root_source_review','ROOT_REVIEW'),('capsule','CAPSULE'),('independent_boundary_review','REPORT'),('preparation_root_acceptance','PREPARATION_ACCEPTANCE'),('boundary_root_acceptance','BOUNDARY_ACCEPTANCE')]:valid[key]={'path':str(w[glob]),'sha256':'a'*64}
w['validate_request'](valid,source_ref['sha256']);checks.append('pure request accepts only new fixed anchors')
for key in ('root_source_review','capsule','independent_boundary_review','preparation_root_acceptance','boundary_root_acceptance'):
 bad=copy.deepcopy(valid);bad[key]['path']=bad[key]['path'].replace('-v6','-v5').replace('-v3','-v2');reject('pure request rejects old anchor '+key,lambda bad=bad:w['validate_request'](bad,source_ref['sha256']))
for key in ('one_shot','serial_slot_assigned','no_intervening_command_jobs','late_gate_utc_after_capture_authorized'):
 bad=copy.deepcopy(valid);bad[key]=False;reject('pure request requires root assertion '+key,lambda bad=bad:w['validate_request'](bad,source_ref['sha256']))
bad=copy.deepcopy(valid);bad['source']['sha256']='0'*64;reject('pure request rejects changed writer SHA',lambda:w['validate_request'](bad,source_ref['sha256']))
check('finite file caps unchanged',(w['MAX_FILES'],w['MAX_LEAF'],w['MAX_TOTAL'])==(8192,256*2**20,2*2**30))
check('identity retains ancestor-sensitive fields',w['IDENTITY_KEYS']==('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
check('no actual writer candidate emitted',not(H/'materialize.py').exists())
read(Path(__file__))
result={'schema':'promotion_gate_writer_v3_generator_source_tests_v1','check_count':len(checks),'checks':checks,'checked_source_files':checked,'fictional_materializer_review_sha_used_only_in_memory':'f'*64,'actual_writer_source_generated':False,'actual_prepare_materialize_capture_scan_gate_job_performed':False,'scope':'Finite source/metadata reads, in-memory fourteen-assignment transformation, exact definition conservation, inert command/request/terminal templates, and pure request path checks. No physical reader, writer main or materializer execution. No accepted static review digest is invented.','execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'generator-test-results.json'
with p.open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'check_count':len(checks),'result_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'actual_writer_source_generated':False,'full_port_complete':False}))
