"""Finite source conservation and fictional routing/count fixtures. No target execution."""
import ast,copy,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-gate-materialization-source-v5';OLD=E/'persistent-string-promotion-gate-materialization-source-v4'
checks=[]
def ck(v,label):
 assert v,label
 checks.append(label)
def refuse(f,label):
 try:f()
 except (ValueError,RuntimeError,AssertionError,TypeError,KeyError):checks.append(label)
 else:raise AssertionError(label)
def load(p):return p.read_bytes()
def defs(raw):return {n.name:ast.get_source_segment(raw.decode(),n)for n in ast.parse(raw).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
old=load(OLD/'materialize.py');new=load(H/'materialize.py')
ck(hashlib.sha256(old).hexdigest()=='0084dae03b1b637a6c36526914ae8d05772c0ea76acb207ff4ff1e21e517e546','pinned predecessor')
ck(hashlib.sha256(new).hexdigest()=='de5a060168f8a68851948289f20daa191035bfb0f0da35daae5a2301f67eae77','pinned successor')
a=defs(old);b=defs(new);ck(set(a)==set(b)and len(a)==32,'same32 definition names')
for name in a:ck(a[name]==b[name],'byte-identical definition '+name)
ot=ast.parse(old);nt=ast.parse(new);ck(len(ot.body)==len(nt.body),'same top-level node count')
changed=[]
for x,y in zip(ot.body,nt.body):
 if ast.dump(x,include_attributes=False)!=ast.dump(y,include_attributes=False):
  ck(isinstance(x,ast.Assign)and isinstance(y,ast.Assign)and len(x.targets)==1 and isinstance(x.targets[0],ast.Name),'changed node is module assignment')
  ck(ast.dump(x.targets[0])==ast.dump(y.targets[0]),'same assignment target')
  changed.append(x.targets[0].id)
ck(changed==['SELF','ATTEMPT','REQUEST','ROOT_REVIEW','CAPSULE','REPORT','BOUNDARY_ACCEPTANCE','BOUNDARY_COLLECTION'],'only exact8 authorized module bindings')
selected={'need','exact','ref','descriptor','no_proof','canonical_input','map_ref','derive_final_map','validate_request','validate_attestations','preflight'}
def ns_for(raw):
 tree=ast.parse(raw);nodes=[n for n in tree.body if isinstance(n,ast.Assign)or isinstance(n,ast.FunctionDef)and n.name in selected]
 ns={'Path':Path,'re':re};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<fictional selected pure writer>','exec'),ns)
 return ns
oldns=ns_for(old);ns=ns_for(new)
for name in ['MATERIALIZER','MATERIALIZER_SHA','MATERIALIZER_REVIEW','MATERIALIZER_REVIEW_SHA','PREPARATION_ACCEPTANCE','DEST','HISTORY','GATE','PYTHON','PYTHON_SHA','MAX_FILES','MAX_LEAF','MAX_TOTAL','IDENTITY_KEYS']:
 ck(ns[name]==oldns[name],'unchanged dependency/cap '+name)
ck(ns['MAX_FILES']==16384 and ns['MAX_LEAF']==256*2**20 and ns['MAX_TOTAL']==2*2**30,'exact unchanged finite caps')
sha='1'*64
def ref(p):return {'path':str(p),'sha256':sha}
def request(n):
 d={k:None for k in n['REQUEST_FIELDS'].split()}
 d.update(schema='persistent_string_promotion_gate_materialization_root_request_v1',issuer='root',proof_acceptance=False,full_port_complete=False,source=ref(n['SELF']))
 for k in ['one_shot','serial_slot_assigned','no_intervening_command_jobs','late_gate_utc_after_capture_authorized']:d[k]=True
 for k,p in [('root_source_review','ROOT_REVIEW'),('capsule','CAPSULE'),('independent_boundary_review','REPORT'),('preparation_root_acceptance','PREPARATION_ACCEPTANCE'),('boundary_root_acceptance','BOUNDARY_ACCEPTANCE')]:d[k]=ref(n[p])
 return d
req=request(ns);ns['validate_request'](req,sha);checks.append('fictional V8 request accepted by unchanged predicates')
oldreq=request(oldns);oldns['validate_request'](oldreq,sha);checks.append('fictional V7 request still accepted by frozen baseline')
bad=copy.deepcopy(req);bad['boundary_root_acceptance']=ref(oldns['BOUNDARY_ACCEPTANCE'])
refuse(lambda:ns['validate_request'](bad,sha),'oldV7 boundary acceptance path rejected by successor')
other=copy.deepcopy(oldreq);other['boundary_root_acceptance']=ref(ns['BOUNDARY_ACCEPTANCE'])
refuse(lambda:oldns['validate_request'](other,sha),'newV8 boundary acceptance path rejected by predecessor')
fixture=R/'verification/cloud/evidence/fictional-only-never-written'
prep={k:False for k in ns['PREPARATION_ACCEPTANCE_FIELDS'].split()}
prep.update(schema='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2',issuer='root',actual_tool_session=None,actual_tool_terminal_exit_code=0,preparation_result=ref(fixture/'prepared.json'),history=ref(fixture/'history.json'),tool_terminal_collection=ref(fixture/'capture.json'))
for k in ['actual_tool_terminal_collected','actual_full_preparation_accepted','exact_reviewed_dispatch_and_full_collection_verified','both_complete_input_pass_journals_verified']:prep[k]=True
prep['checked_files']={prep[k]['path']:sha for k in ['preparation_result','history','tool_terminal_collection']}
caps={'original_preparation':prep['preparation_result'],'preparation_collection':prep['tool_terminal_collection']}
prepared={'history_ref':prep['history']}
ba={k:False for k in ns['BOUNDARY_ACCEPTANCE_FIELDS'].split()}
ba.update(schema='persistent_string_promotion_final_boundary_root_terminal_acceptance_v1',issuer='root',capsule=req['capsule'],independent_boundary_review=req['independent_boundary_review'],tool_terminal_collection=ref(ns['BOUNDARY_COLLECTION']),actual_tool_terminal_reviewed=True,actual_boundary_terminal_accepted=True)
ns['validate_attestations'](req,caps,prepared,prep,ba);checks.append('fictional V8 full acceptance links accepted under unchanged predicates')
badba=copy.deepcopy(ba);badba['tool_terminal_collection']=ref(oldns['BOUNDARY_COLLECTION'])
refuse(lambda:ns['validate_attestations'](req,caps,prepared,prep,badba),'oldV7 boundary collection rejected')
badba=copy.deepcopy(ba);badba['actual_boundary_terminal_accepted']=False
refuse(lambda:ns['validate_attestations'](req,caps,prepared,prep,badba),'unaccepted boundary remains rejected')
pins={str(fixture/str(i)):sha for i in range(16382)};first=ref(fixture/'0')
caps={k:None for k in ns['CAPSULE_FIELDS'].split()};caps.update(schema='persistent_string_promotion_final_boundary_review_capsule_v1',issuer='root',input_refs=pins,proof_acceptance=False,full_port_complete=False)
for k in ['all_relevant_controls_listed','no_intervening_command_jobs','actual_review_authorized']:caps[k]=True
for k in ['source','root_source_review','original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence']:caps[k]=first
report={k:None for k in ns['BOUNDARY_FIELDS'].split()};report.update(proof_acceptance=False,full_port_complete=False,compiler_launch_authorized=False,actual_boundary_review_passed=True,blocking_findings=[],checked_files={**pins,str(ns['CAPSULE']):sha},final_root_absence=first)
final=ns['derive_final_map'](caps,ref(ns['CAPSULE']),report,ref(ns['REPORT']),[])
ck(len(final)==16384 and final[str(ns['CAPSULE'])]==final[str(ns['REPORT'])]==sha,'16382 original entries plus unchanged2 reserved slots')
over=copy.deepcopy(caps);over['input_refs'][str(fixture/'extra')]=sha
refuse(lambda:ns['derive_final_map'](over,ref(ns['CAPSULE']),report,ref(ns['REPORT']),[]),'16383 capsule leaves rejected before reserved additions')
calls=[]
def fake_inspector(p,d):calls.append(str(p));return {'identity':{'size':0}}
ns['inspect_leaf']=fake_inspector
inventory,total=ns['preflight'](final)
ck(len(inventory)==len(calls)==16384 and total==0,'16384 final metadata entries accepted with explicitly fake inspector only')
calls.clear();excess={**final,str(fixture/'excess'):sha}
refuse(lambda:ns['preflight'](excess),'16385 final entries rejected')
ck(calls==[],'overflow rejected before any inspector invocation')
for name in ['command-template.json','root-request-template.json','terminal-collection-contract.json']:
 before=json.loads(load(OLD/name));after=json.loads(load(H/name));expected=copy.deepcopy(before)
 if name=='command-template.json':
  expected['argv'][5:8]=[str(H/'materialize.py'),hashlib.sha256(new).hexdigest(),hashlib.sha256(new).hexdigest()];expected['root_request_path']=str(ns['REQUEST'])
 elif name=='root-request-template.json':expected['source']={'path':str(H/'materialize.py'),'sha256':hashlib.sha256(new).hexdigest()}
 else:
  expected['collection_path']=str(E/'persistent-string-promotion-gate-materialization-root-launch-v8/tool-terminal-collection.json');expected['outcome_path']=str(ns['ATTEMPT']/'outcome.json')
 ck(after==expected,'only minimal template path/hash substitutions '+name)
ck(load(H/'guard-command-template.json')==load(OLD/'guard-command-template.json'),'guard template byte unchanged')
ctx=json.loads(load(H/'source-context.json'));ck(len(ctx['all24_refusal_checked_files_authenticated'])==24,'all24 refusal controls bound')
ck(ctx['driver_root_dependency_added']is False and ctx['future_boundary_and_writer_reviews_pending']is True,'acyclic pending review semantics')
record={'schema':'persistent_string_promotion_gate_materialization_source_checks_v5','checks':checks,'check_count':len(checks),'source_sha256':hashlib.sha256(new).hexdigest(),'all32_definitions_byte_identical':True,'only8_module_bindings_changed':True,'fixture_scope':'All requests, acceptance descriptors and count maps in this test are fictional in-memory objects. Operational source top-level and main never execute. Preflight uses only an explicit fake inspector; no fixture paths are read or written. Real source/refusal metadata is authenticated by the builder.','operational_entrypoints_executed':False,'payload_or_process_reads':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
raw=(json.dumps(record,sort_keys=True,indent=2)+'\n').encode()
with (H/'source-checks.json').open('xb')as f:f.write(raw)
print(json.dumps({'source_checks':{'path':str(H/'source-checks.json'),'sha256':hashlib.sha256(raw).hexdigest()},'checks':len(checks),'full_port_complete':False},sort_keys=True))

