"""Independent finite source/metadata review. Production entrypoints never execute."""
import ast,copy,hashlib,json,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-gate-materialization-source-v5'
B=E/'persistent-string-promotion-gate-materialization-source-v4'
O=E/'persistent-string-promotion-gate-materialization-independent-source-v5'
checks=[];checked={}
def ck(v,label):
 assert v,label
 checks.append(label)
def read(p,sha=None):
 p=Path(p);ck(p.is_relative_to(C),'metadata/source under C '+str(p));st=p.lstat();ck(stat.S_ISREG(st.st_mode)and st.st_size<=16*2**20,'bounded regular source/metadata '+str(p));b=p.read_bytes();d=hashlib.sha256(b).hexdigest()
 ck(len(b)==st.st_size,'stable byte count '+str(p))
 if sha is not None:ck(d==sha,'exact digest '+str(p))
 if str(p)in checked:ck(checked[str(p)]==d,'stable repeated metadata '+str(p))
 checked[str(p)]=d;return b
def doc(p,sha=None):return json.loads(read(p,sha))
def desc(p):return {'path':str(p),'sha256':checked[str(p)]}
def refuse(f,label):
 try:f()
 except (ValueError,TypeError,KeyError,AssertionError):checks.append(label)
 else:raise AssertionError(label)
manifest=doc(H/'manifest.json','2da33b8c329a8c999f323865bfc5c89aeabe9db9a1a07a21f2f0fe5286dd328f')
freeze=doc(H/'freeze.json','cef68d8b3fa5ebaae37516168e00aea938d06dd0387f898a547639905dea295f')
ck(manifest['file_count']==len(manifest['files'])==50,'closed 50-file author manifest')
for p,row in manifest['files'].items():
 ck(row['path']==p,'manifest path equality');b=read(p,row['sha256']);ck(len(b)==row['bytes'],'manifest bytes equality')
ck(freeze['manifest']==desc(H/'manifest.json'),'freeze binds exact manifest')
for n in ['generation-tool-return.json','checks-tool-return.json','freeze-tool-return.json']:
 w=doc(H/n);ck(set(w)=={'tool','arguments','tool_result'}and w['tool']=='exec_command','exact retained dispatch '+n);r=w['tool_result'];ck(type(r['exit_code'])is int and r['exit_code']==0,'source-only actual exit zero '+n)
context=doc(H/'source-context.json');failure=doc(C/'persistent-string-promotion-final-boundary-v7-root-refusal-disposition-v1.json','f7d1b81f79f473fa73b14262b873c6b5c0a1954af84c570ef2889681c1ca06b0')
ck(context['all24_refusal_checked_files_authenticated']==failure['checked_files']and len(failure['checked_files'])==24,'all 24 historical refusal metadata pins retained')
for p,d in failure['checked_files'].items():ck(checked[p]==d,'refusal pin physically hashed '+p)
ck(failure['prior_root_review_not_authority_for_retry']is True and context['driver_root_dependency_added']is False,'historical failure is no retry authority or cycle')
for p,d in context['checked_files'].items():ck(checked.get(p)==d,'all author context metadata physically hashed '+p)
old=read(B/'materialize.py','0084dae03b1b637a6c36526914ae8d05772c0ea76acb207ff4ff1e21e517e546').decode();new=read(H/'materialize.py','de5a060168f8a68851948289f20daa191035bfb0f0da35daae5a2301f67eae77').decode()
ot=ast.parse(old);nt=ast.parse(new)
def definitions(t,s):return {n.name:ast.get_source_segment(s,n)for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
before=definitions(ot,old);after=definitions(nt,new);ck(set(before)==set(after)and len(before)==32,'same 32 definition names')
for k in before:ck(before[k]==after[k],'byte-identical definition '+k)
expected={'SELF':H/'materialize.py','ATTEMPT':E/'persistent-string-promotion-gate-materialization-v8','REQUEST':C/'persistent-string-promotion-gate-materialization-root-request-v8.json','ROOT_REVIEW':C/'persistent-string-promotion-gate-materialization-root-source-review-v5.json','CAPSULE':C/'persistent-string-promotion-final-boundary-review-root-capsule-v8.json','REPORT':E/'persistent-string-promotion-final-boundary-review-v8/independent-final-boundary-review.json','BOUNDARY_ACCEPTANCE':C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v8.json','BOUNDARY_COLLECTION':E/'persistent-string-promotion-final-boundary-review-root-launch-v8/tool-terminal-collection.json'}
ck(len(ot.body)==len(nt.body),'same module node count');changed=[];reconstructed=old
for a,b in zip(ot.body,nt.body):
 if ast.dump(a)!=ast.dump(b):
  ck(isinstance(a,ast.Assign)and isinstance(b,ast.Assign)and len(a.targets)==len(b.targets)==1 and isinstance(a.targets[0],ast.Name)and a.targets[0].id==b.targets[0].id,'changed node is same assignment target');k=a.targets[0].id;changed.append(k)
  ck(k in expected and isinstance(b.value,ast.Call)and isinstance(b.value.func,ast.Name)and b.value.func.id=='Path'and len(b.value.args)==1 and not b.value.keywords and ast.literal_eval(b.value.args[0])==str(expected[k]),'exact approved path '+k)
  segment=ast.get_source_segment(old,a);ck(old.count(segment)==1,'unique replaced source segment '+k);reconstructed=reconstructed.replace(segment,ast.get_source_segment(new,b))
ck(set(changed)==set(expected)and len(changed)==8,'exact eight changed assignments')
ck(reconstructed==new,'whole source reconstructed by only eight approved bindings')
selected={'need','exact','ref','descriptor','no_proof','canonical_input','map_ref','source_review','validate_request','validate_attestations','derive_final_map','preflight'}
def namespace(t):
 ns={'Path':Path,'re':re};nodes=[n for n in t.body if isinstance(n,ast.Assign)or isinstance(n,ast.FunctionDef)and n.name in selected]
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<selected pure writer predicates>','exec'),ns);return ns
ns=namespace(nt);oldns=namespace(ot)
for k in [n.targets[0].id for n in nt.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)]:
 if k not in expected:ck(ns[k]==oldns[k],'unchanged binding '+k)
ck((ns['MAX_FILES'],ns['MAX_LEAF'],ns['MAX_TOTAL'])==(16384,256*2**20,2*2**30),'unchanged exact finite count/byte caps')
runtime_required={str(ns['SELF']):checked[str(H/'materialize.py')],str(ns['MATERIALIZER']):ns['MATERIALIZER_SHA'],str(ns['MATERIALIZER_REVIEW']):ns['MATERIALIZER_REVIEW_SHA']}
for p,d in runtime_required.items():ck(checked.get(p)==d,'peer physically hashes each actual writer source-review requirement '+p)
matroot=doc(ns['MATERIALIZER_REVIEW'],ns['MATERIALIZER_REVIEW_SHA']);ns['source_review'](matroot,{str(ns['MATERIALIZER']):ns['MATERIALIZER_SHA']},'actual MAT7');checks.append('actual issued MAT7 root map passes unchanged source_review without augmentation')
sha=checked[str(H/'materialize.py')];fake='2'*64
def ref(p,d=fake):return {'path':str(p),'sha256':d}
request={k:None for k in ns['REQUEST_FIELDS'].split()};request.update(schema='persistent_string_promotion_gate_materialization_root_request_v1',issuer='root',source=ref(ns['SELF'],sha),proof_acceptance=False,full_port_complete=False)
for k in ['one_shot','serial_slot_assigned','no_intervening_command_jobs','late_gate_utc_after_capture_authorized']:request[k]=True
anchors={'root_source_review':'ROOT_REVIEW','capsule':'CAPSULE','independent_boundary_review':'REPORT','preparation_root_acceptance':'PREPARATION_ACCEPTANCE','boundary_root_acceptance':'BOUNDARY_ACCEPTANCE'}
for k,p in anchors.items():request[k]=ref(ns[p])
ns['validate_request'](request,sha);checks.append('fictional new request paths accepted by unchanged real predicate')
for k,p in anchors.items():
 if ns[p]!=oldns[p]:
  bad=copy.deepcopy(request);bad[k]=ref(oldns[p]);refuse(lambda:ns['validate_request'](bad,sha),'old request route rejected '+k)
bad=copy.deepcopy(request);bad['source']=ref(oldns['SELF'],sha);refuse(lambda:ns['validate_request'](bad,sha),'old source path rejected')
bad=copy.deepcopy(request);bad['source']['sha256']=fake;refuse(lambda:ns['validate_request'](bad,sha),'wrong source digest rejected')
prep=doc(ns['PREPARATION_ACCEPTANCE'],'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1')
caps={'original_preparation':prep['preparation_result'],'preparation_collection':prep['tool_terminal_collection']};prepared={'history_ref':prep['history']}
ba={k:False for k in ns['BOUNDARY_ACCEPTANCE_FIELDS'].split()};ba.update(schema='persistent_string_promotion_final_boundary_root_terminal_acceptance_v1',issuer='root',recorded_utc=None,capsule=request['capsule'],independent_boundary_review=request['independent_boundary_review'],tool_terminal_collection=ref(ns['BOUNDARY_COLLECTION']),actual_tool_terminal_reviewed=True,actual_boundary_terminal_accepted=True)
ns['validate_attestations'](request,caps,prepared,prep,ba);checks.append('actual retained preparation metadata joins with fictional successor boundary acceptance')
for field,value in [('tool_terminal_collection',ref(oldns['BOUNDARY_COLLECTION'])),('actual_boundary_terminal_accepted',False),('capsule',ref(oldns['CAPSULE'])),('independent_boundary_review',ref(oldns['REPORT']))]:
 bad=copy.deepcopy(ba);bad[field]=value;refuse(lambda:ns['validate_attestations'](request,caps,prepared,prep,bad),'mismatched successor boundary attestation rejected '+field)
for value in [True,-1,None]:
 bad=copy.deepcopy(prep);bad['actual_tool_terminal_exit_code']=value;refuse(lambda:ns['validate_attestations'](request,caps,prepared,bad,ba),'nonzero or nonprimitive preparation exit rejected '+repr(value))
ck('0<len(pins)<=MAX_FILES-2' in after['derive_final_map']and "return {**pins,str(cp):cd,str(rp):rd}"in after['derive_final_map'],'two reserved slots and exact additions conserved')
ck("for p in (REQUEST,GATE,BOUNDARY_ACCEPTANCE,ATTEMPT/'issuance.json'):need(str(p)not in pins"in after['main'],'future request/gate/acceptance/issuance cycle exclusions conserved')
ck("source_review(root_review,{str(SELF):source_sha,str(MATERIALIZER):MATERIALIZER_SHA,str(MATERIALIZER_REVIEW):MATERIALIZER_REVIEW_SHA}"in after['main'],'actual writer root runtime requirement is exact three pinned sources')
for p in [C/'persistent-string-promotion-boundary-v7-refusal-independent-review-v1.json',C/'persistent-string-promotion-boundary-builder-independent-source-review-v7.json']:
 doc(p)
generation=doc(H/'source-generation.json')
for name,d in generation['sources'].items():ck(d==desc(H/name),'generation source descriptor '+name)
ck(generation['operational_entrypoints_executed']is False and freeze['execution_authorization']is False,'author source-only scope unchanged')
result={'schema':'persistent_string_promotion_gate_materialization_independent_source_checks_v5','source_review_passed':True,'blocking_findings':[],'source':desc(H/'materialize.py'),'check_count':len(checks),'checks':checks,'checked_files':dict(sorted(checked.items())),'runtime_writer_source_requirements':runtime_required,'changed_assignments':changed,'unchanged_definitions':sorted(before),'exact_whole_source_reconstruction':True,'author_manifest_files_rehashed':50,'author_checks_bound_not_rerun':86,'future_root_writer_map_tested':False,'actual_materializer_root_map_tested_without_augmentation':True,'scope':'Only bounded source and retained metadata. Selected unchanged pure predicates use explicit fictional future request/boundary records; actual preparation and MAT root metadata remain unmodified. No top-level production imports or operational entrypoints. Future WriterV5 root map/capsule must independently carry the exact runtime requirements and complete finite writer review closure.','execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
raw=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
with(O/'results.json').open('xb')as f:f.write(raw)
print(json.dumps({'checks':len(checks),'checked_files':len(checked),'results':{'path':str(O/'results.json'),'sha256':hashlib.sha256(raw).hexdigest()},'source_review_passed':True,'full_port_complete':False},sort_keys=True))
