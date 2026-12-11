"""Independent concrete capture/acceptance source review; never execute runtime entrypoints."""
import ast,copy,datetime,hashlib,json,math,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-preparation-source-v8';B=H.with_name('persistent-string-promotion-boundary-preparation-source-v7');O=Path(__file__).parent
checks=[];checked={}
def check(n,v):
 if not v:raise AssertionError(n)
 checks.append(n)
def read(p,h=None):
 p=Path(p);s=p.lstat();check('bounded metadata '+str(p),p.is_relative_to(C) and p.suffix in('.py','.json','.md') and stat.S_ISREG(s.st_mode) and s.st_nlink==1 and s.st_size<=16*2**20)
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();check('digest '+str(p),h is None or d==h);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def byref(d):return doc(d['path'],d['sha256'])
def reject(n,f):
 try:f()
 except (AssertionError,ValueError,KeyError,TypeError):checks.append(n)
 else:raise AssertionError('accepted '+n)
def defs(s):return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assigns(s):return {n.targets[0].id:n for n in ast.parse(s).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
def selected(s,names):
 body=[n for n in ast.parse(s).body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign)) or isinstance(n,ast.FunctionDef) and n.name in names]
 ns={};exec(compile(ast.Module(body=body,type_ignores=[]),'<AST selected source-only functions>','exec'),ns);return ns
source=read(H/'prepare.py','ffc406b39946977a52a1b3e370bee871b35c5074d588979a54d1e683b3a73f15').decode();old=read(B/'prepare.py','61d251bc8c7685ecfab5a0efe8c26fa43b6d9a83673106f14e798f3121b71ee0').decode()
acceptance=read(H/'acceptance/confirm-preparation.candidate.py','893755baaf13201d03f4cf7f902e4bb3447304683a4ebe7625507cd2ba08a494').decode();oldaccept=read(B/'acceptance/confirm-preparation.candidate.py','fcc76bb7065e2d6f5b2b5d9628e493dfe0d6fb07449d91262ec40ccedebd6627').decode()
capture_generator=read(H/'build-v8.py','e74633aedcfff0b30c92a37dd958c2cede1b3e01992327ab7e8156456b862318').decode();accept_generator=read(H/'acceptance/build-acceptance.py','8ed381df590bb48a89bb15c78cd444356d0f573c29a7f9e7a4016c85f510288a').decode()
component=doc(E/'persistent-string-promotion-capture-v8-component-root-review-v1/review.json','6b73b3fc9d64015bfd32b7aba4f11f4b3a04077a882e012e52c28d6e005e5306');check('prior root component clearance source-only',component['component_source_review_passed']is True and component['final_runtime_embedding_reviewed']is False and component['blocking_findings']==[])
for p,h in component['checked_files'].items():read(p,h)
prior=doc(C/'persistent-string-promotion-boundary-preparation-independent-source-review-v7.json','e72ef1f3a0d1a8e709d8ae594d6bd8fc56b6dbbf5e2435baf835df4bad256387');check('prior concrete source clearance',prior['source_review_passed']is True and prior['source']['sha256']==checked[str(B/'prepare.py')])
p=doc(H/'PARAMETERS.resolved.json','e5dfb2b265c851a4f83979979ea8bf5b55ea15516ce950c52de79c3cbcf591a3');q=doc(H/'acceptance/PARAMETERS.resolved.json','636bced95d9d4d421a274a9031c57ca1458aed6793d2dc0aa1479e4b4a220e7e')
binding=byref(p['binding']);history=byref(p['selected_history']);root=byref(p['selection_root_review']);peer=byref(p['selection_peer_review']);matroot=byref(p['materializer_root_review']);mat=read(p['materializer']['path'],p['materializer']['sha256']).decode()
check('exact selected13200 and stat-only bytes',len(binding['input_refs'])==p['expected_input_count']==root['input_count']==peer['input_count']==13200 and p['expected_input_bytes']==root['total_input_bytes_stat_only']==peer['total_stat_bytes']==1930776005)
check('exact root/peer selection binding',root['binding']==peer['binding']==p['binding'] and root['independent_review']==p['selection_peer_review'] and peer['metadata_review_passed']is True and peer['blocking_findings']==[])
check('eleven jobs585leaders59controls',len(binding['post_disposition_jobs'])==len(history['jobs'])==11 and len(history['leaders'])==585 and len(history['control_pids'])==len(binding['all_known_control_pids'])==59 and history['jobs']==binding['post_disposition_jobs'])
sessions=sorted({j['session_id'] for j in history['jobs'] if j['session_id'] is not None});check('actual session vector and null retained',sessions==p['post_disposition_sessions']==q['post_disposition_sessions']==history['post_disposition_sessions']==[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689] and sum(j['session_id']is None for j in history['jobs'])==1)
for k in ['actual_complete_closure_verified','all_original_payloads_reread','actual_full_preparation_accepted','current_process_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete']:check('root declaration remains nonphysical '+k,root[k]is False)
check('quiescence required',root['all_writers_must_be_quiescent_during_physical_capture']is True)
check('MAT7 exact root source and destination',matroot['source']==p['materializer'] and matroot['checked_files'][p['materializer']['path']]==p['materializer']['sha256'] and matroot['output_generation']=='persistent-string-promotion-boundary-bindings-v7' and matroot['source_review_passed']is True and matroot['blocking_findings']==[])
matpeer=byref(matroot['independent_source_review']);check('MAT7 independent same source',matpeer['source_review_passed']is True and matpeer['blocking_findings']==[] and matpeer['checked_files'][p['materializer']['path']]==p['materializer']['sha256'])
f0,f1=defs(old),defs(source);check('capture same25 names',set(f0)==set(f1) and len(f1)==25)
for k in f0:check('capture function bytes '+k,f0[k]==f1[k])
a0,a1=assigns(old),assigns(source);changed={k for k in a0 if ast.dump(a0[k])!=ast.dump(a1[k])};expected=set('SELF ATTEMPT DEST REQUEST RUNNER_REVIEW BINDING BINDING_SHA MATERIALIZER MATERIALIZER_SHA MATERIALIZER_REVIEW MATERIALIZER_REVIEW_SHA MAX_FILES EXPECTED_FILES EXPECTED_BYTES'.split());check('exact14 assignment changes',set(a0)==set(a1) and changed==expected)
def stripped(s):return ast.dump(ast.Module(body=[n for n in ast.parse(s).body if not(isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in expected)],type_ignores=[]))
check('remaining capture module AST unchanged',stripped(old)==stripped(source))
capture_pure=set('need exact ref digest encode envelope utc_time strict_json descriptor source_review request_chronology preflight'.split());w=selected(source,capture_pure)
check('no runtime capture callable selected',all(k not in w for k in ['main','full_prepare','inspect_leaf','read_leaf','save','write_bytes','absent']))
check('concrete counts and unchanged byte caps',(w['MAX_FILES'],w['EXPECTED_FILES'],w['EXPECTED_BYTES'],w['MAX_LEAF'],w['MAX_TOTAL'])==(16384,13200,1930776005,268435456,2147483648))
check('concrete selection and MAT values',str(w['BINDING'])==p['binding']['path'] and w['BINDING_SHA']==p['binding']['sha256'] and str(w['MATERIALIZER'])==p['materializer']['path'] and w['MATERIALIZER_SHA']==p['materializer']['sha256'] and w['MATERIALIZER_REVIEW_SHA']==p['materializer_root_review']['sha256'])
g=selected(capture_generator,{n.name for n in ast.parse(capture_generator).body if isinstance(n,ast.FunctionDef)}-{'main','bounded_read'});ag=selected(accept_generator,{n.name for n in ast.parse(accept_generator).body if isinstance(n,ast.FunctionDef)}-{'main','bounded_read'})
check('generator physical entrypoints excluded',all(k not in g and k not in ag for k in ['main','bounded_read']))
g['validate_metadata'](p,binding,root,matroot,history);checks.append('concrete bounded capture metadata joins')
made,cons=g['generate_source'](old,p);check('exact concrete capture regeneration',made==source and cons==doc(H/'conservation.json'))
cmd=doc(H/'command-template.json','4281a7c422848549fade921553e5e5a7cf2e90aea0766701f4ea73c1703d9ff2');rt=doc(H/'root-request-template.json','22582f8a5761517bae31e62081c6a31361ad881e68f15530b372d066ef3a608c');tc=doc(H/'terminal-collection-contract.json','bdf3b0b4c31528b81caee24ddb940a3018f6fdd4f0779351bd82571122a45bf0');contract=byref(q['acceptance_contract'])
base_templates=[doc(B/n)for n in ['command-template.json','root-request-template.json','terminal-collection-contract.json']]
check('exact pure template regeneration',g['derive_templates']({'path':str(H/'prepare.py'),'sha256':checked[str(H/'prepare.py')]},p,*base_templates)==(cmd,rt,tc))
expectedcmd=copy.deepcopy(base_templates[0]);expectedcmd['argv'][5:8]=[str(H/'prepare.py'),checked[str(H/'prepare.py')],checked[str(H/'prepare.py')]];expectedcmd['root_request_path']=str(w['REQUEST']);check('independent command exact delta',expectedcmd==cmd)
expectedrt=copy.deepcopy(base_templates[1]);expectedrt.update(source={'path':str(H/'prepare.py'),'sha256':checked[str(H/'prepare.py')]},binding=p['binding'],materializer=p['materializer'],materializer_root_source_review=p['materializer_root_review'],runner_root_source_review={'path':str(w['RUNNER_REVIEW']),'sha256':None});check('independent request exact delta',rt==expectedrt)
expectedtc=copy.deepcopy(base_templates[2]);expectedtc.update(collection_path=str(E/'persistent-string-promotion-boundary-preparation-root-launch-v9/tool-terminal-collection.json'),outcome_path=str(w['ATTEMPT']/'outcome.json'));check('independent terminal exact delta',tc==expectedtc)
check('exact9argv loader/source/request handoff',len(cmd['argv'])==9 and [i for i,v in enumerate(cmd['argv'])if v is None]==[8] and cmd['argv'][:5]==base_templates[0]['argv'][:5] and 'sys.argv=[p,*sys.argv[3:]]' in cmd['argv'][4] and "source_sha,request_sha=sys.argv[1:]" in f1['main'])
check('full11 timed terminal contract unchanged',len(tc['collection_fields'])==11 and tc['poll_fields']==['tool','arguments','tool_result','recorded_utc'])
check('unissued request and source-only flags',len(rt)==10 and rt['issued_utc']is None and rt['runner_root_source_review']['sha256']is None and all(cmd[k]is None for k in ['actual_command_request','actual_root_request','actual_tool_terminal_collection']) and all(q[k]is None for k in ['actual_root_request','actual_tool_terminal_collection','actual_outcome']))
ag['validate_metadata'](q,cmd,tc,binding,history,contract);checks.append('concrete bounded acceptance metadata joins')
generated,ac=ag['generate_source'](oldaccept,q);check('exact concrete acceptance regeneration',generated==acceptance and ac==doc(H/'acceptance/conservation.json') and ac['replacement_count']==27)
af0,af1=defs(oldaccept),defs(acceptance);check('all4 acceptance helper bytes unchanged',af0==af1 and len(af1)==4)
# Independent closed AST substitution, separate from author renderer.
mapping={'persistent-string-promotion-boundary-preparation-root-launch-v8':'persistent-string-promotion-boundary-preparation-root-launch-v9','persistent-string-promotion-boundary-preparation-v8':'persistent-string-promotion-boundary-preparation-v9','persistent-string-promotion-boundary-preparation-source-v7':'persistent-string-promotion-boundary-preparation-source-v8','persistent-string-promotion-boundary-bindings-v6':'persistent-string-promotion-boundary-bindings-v7','persistent-string-promotion-boundary-preparation-root-disposition-v8.json':'persistent-string-promotion-boundary-preparation-root-disposition-v9.json','persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json':'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json','6748024a83b17f7fccebdc89d79cfa5213f0f47eedc553d3b92e40f631581f4c':q['command_template']['sha256'],'538c2863544a3ba505156386e96eebd423a8e5de88a79e5373f7d41f6ae51e8d':q['terminal_contract']['sha256'],'persistent-string-promotion-boundary-selection-v8-draft/boundary-bindings.draft.json':str(Path(p['binding']['path']).relative_to(E)),'901088aa25be4a5260e53135d94b3afce3f78208e9354c1b53ae51fff488e5ac':p['binding']['sha256'],'persistent-string-promotion-boundary-selection-v8-draft/history-selection.json':str(Path(p['selected_history']['path']).relative_to(E)),'999e6049c5150e82ebf307b423ebbb3f2952a6f4d8435b70e16cbea17e0128a3':p['selected_history']['sha256'],'persistent-string-promotion-boundary-preparation-acceptance-contract-v8.json':'persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json','1a115ef74dc468cf4032004c5cb49a23b790a8990188e2264bb937fc329b8a3d':q['acceptance_contract']['sha256'],7719:13200,1666193488:1930776005,7720:13201,467:585,42:59}
hits=[]
class Delta(ast.NodeTransformer):
 def visit_List(self,n):
  if all(isinstance(x,ast.Constant)and type(x.value)is int for x in n.elts)and [x.value for x in n.elts]==[35992,46479,64642,72360,73700,87689]:hits.append('sessions');return ast.parse(repr(sessions),mode='eval').body
  return self.generic_visit(n)
 def visit_Constant(self,n):
  if type(n.value)in(str,int) and n.value in mapping:hits.append(n.value);n.value=mapping[n.value]
  return n
check('independent acceptance full AST conservation',ast.dump(Delta().visit(ast.parse(oldaccept)))==ast.dump(ast.parse(acceptance)) and len(hits)==27 and hits.count('sessions')==1)
oldcontract=doc(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v8.json','1a115ef74dc468cf4032004c5cb49a23b790a8990188e2264bb937fc329b8a3d');keys={k for k in oldcontract if oldcontract[k]!=contract[k]};check('selected acceptance contract only4 paths',set(oldcontract)==set(contract) and keys=={'future_record_path','history_path','preparation_result_path','tool_terminal_collection_path'} and len(contract['exact_fields'])==24)
# Exact generator refusal boundaries and primitive types; all maps are metadata only.
for count in [1,8191,8192,12274,13200,16383]:
 for ns,base,key in [(g,p,'expected_input_count'),(ag,q,'input_count')]:x=copy.deepcopy(base);x[key]=count;ns['validate_parameters'](x);checks.append('one history slot count '+key+str(count))
for count in [0,-1,16384,16385,True,13200.0]:
 for ns,base,key in [(g,p,'expected_input_count'),(ag,q,'input_count')]:x=copy.deepcopy(base);x[key]=count;reject('invalid count '+key+repr(count),lambda:ns['validate_parameters'](x))
for size in [True,1930776005.0,0,2147483649]:
 for ns,base,key in [(g,p,'expected_input_bytes'),(ag,q,'input_bytes')]:x=copy.deepcopy(base);x[key]=size;reject('invalid bytes '+key+repr(size),lambda:ns['validate_parameters'](x))
for key in ['binding','selected_history','materializer','materializer_root_review']:
 x=copy.deepcopy(p);x[key]['sha256']=None;reject('pending capture hash '+key,lambda:g['validate_parameters'](x))
for key in ['actual_root_request','actual_tool_terminal_collection','actual_outcome']:
 x=copy.deepcopy(q);x[key]={'path':'/fictional','sha256':'a'*64};reject('invented actual anchor '+key,lambda:ag['validate_parameters'](x))
for key in ['expected_job_count','expected_leader_count','expected_control_count']:
 x=copy.deepcopy(p);x[key]=float(x[key]);reject('primitive history count '+key,lambda:g['validate_parameters'](x))
for vec in [[True],sessions[:-1],sessions+[sessions[-1]],list(reversed(sessions))]:
 x=copy.deepcopy(p);x['post_disposition_sessions']=vec
 if vec==sessions[:-1]:reject('missing selected session join',lambda:g['validate_metadata'](x,binding,root,matroot,history))
 else:reject('invalid sorted primitive sessions '+repr(vec),lambda:g['validate_parameters'](x))
for key in ['input_count','total_input_bytes_stat_only','declared_worker_groups','declared_control_pids']:
 bad=copy.deepcopy(root);bad[key]=bad[key]+1;reject('root census mismatch '+key,lambda:g['validate_metadata'](p,binding,bad,matroot,history))
bad=copy.deepcopy(root);bad['binding']['sha256']='a'*64;reject('replayed root binding',lambda:g['validate_metadata'](p,binding,bad,matroot,history))
bad=copy.deepcopy(history);bad['jobs'][0]['session_id']=True;reject('bool job session',lambda:g['validate_metadata'](p,binding,root,matroot,bad))
bad=copy.deepcopy(history);bad['control_pids']=bad['control_pids'][:-1];reject('missing control',lambda:g['validate_metadata'](p,binding,root,matroot,bad))
# Concrete runtime preflight only; its leaf observer is replaced by an owned in-memory stub.
fiction={str(R/'fictional-capture-v8'/str(i)):'a'*64 for i in range(13200)};base,rem=divmod(1930776005,13200);observed=[];adjustment=0
def inspector(path,d):
 observed.append(str(path));i=int(path.name);return {'identity':{'size':base+(i<rem)+(adjustment if i==0 else 0)}}
w['inspect_leaf']=inspector;inventory,total=w['preflight'](fiction);check('concrete13200 preflight exact fictional census',len(inventory)==len(observed)==13200 and total==1930776005)
for count in [0,1,13199,13201,16384,16385]:
 bad={str(R/'fictional-capture-v8'/str(i)):'a'*64 for i in range(count)};before=len(observed);reject('concrete fixed preflight count '+str(count),lambda:w['preflight'](bad));check('fixed count before observer '+str(count),len(observed)==before)
adjustment=1;reject('exact byte census mismatch',lambda:w['preflight'](fiction));adjustment=2147483648;before=len(observed);reject('2GiB cap before content',lambda:w['preflight'](fiction));check('byte cap early refusal',len(observed)==before+1);adjustment=0
for badkey in ['/tmp/not-input','relative',str(R/'fictional-capture-v8/.env')]:
 bad=dict(fiction);bad[badkey]=bad.pop(str(R/'fictional-capture-v8/0'));reject('canonical input domain '+badkey,lambda:w['preflight'](bad))
for raw in [b'{"x":1,"x":2}',b'{"x":NaN}',b'{"x":1e999}']:reject('strict capture JSON '+raw.decode(),lambda:w['strict_json'](raw))
# Selected acceptance assertions only, never its read helpers or top-level program.
tree=ast.parse(acceptance);assertions=[n for n in tree.body if isinstance(n,ast.Assert) and n.lineno in [24,25,26,27,28]];check('five exact acceptance outcome assertions selected',len(assertions)==5)
argv=copy.deepcopy(cmd['argv']);argv[8]='d'*64;outcome={'captured_input_count':13200,'second_full_read_count':13200,'final_identity_check_count':13200,'captured_input_bytes':1930776005,'source_arguments':[argv[5],argv[7],argv[8]],'root_request':{'path':str(w['REQUEST']),'sha256':'d'*64},'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
code=compile(ast.Module(body=assertions,type_ignores=[]),'<five exact acceptance assertions>','exec');ns={'outcome':outcome,'argv':argv,'request_path':w['REQUEST'],'ref':lambda path:{'path':str(path),'sha256':'d'*64}};exec(code,ns);checks.append('concrete acceptance counts/argv pure positive')
for key in ['captured_input_count','second_full_read_count','final_identity_check_count','captured_input_bytes']:
 for value in [True,float(outcome[key]),outcome[key]-1]:bad=copy.deepcopy(outcome);bad[key]=value;ns['outcome']=bad;reject('acceptance count typed '+key+repr(value),lambda:exec(code,ns))
for key in ['gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete']:
 bad=copy.deepcopy(outcome);bad[key]=0;ns['outcome']=bad;reject('acceptance false identity '+key,lambda:exec(code,ns))
prepared={'post_disposition_sessions':sessions,'leaders':history['leaders'],'required_absent_pids':history['control_pids']};canon=lambda v:(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();nodes=[n for n in tree.body if isinstance(n,ast.Assert) and n.lineno in [51,52]];check('two history assertions selected',len(nodes)==2);hc=compile(ast.Module(body=nodes,type_ignores=[]),'<exact acceptance history assertions>','exec');hn={'prepared':prepared,'binding':binding,'canonical':canon};exec(hc,hn);checks.append('concrete acceptance585leaders59controls10sessions')
for key in ['post_disposition_sessions','leaders','required_absent_pids']:
 bad=copy.deepcopy(prepared);bad[key]=bad[key][:-1];hn['prepared']=bad;reject('acceptance history omission '+key,lambda:exec(hc,hn))
# Root issuer is source-only and remains parameterized by the future final root source hash.
issuer=E/'persistent-string-promotion-boundary-preparation-root-launch-v9/issue-request.py';oldissuer=issuer.parent.with_name('persistent-string-promotion-boundary-preparation-root-launch-v8')/'issue-request.py';isrc=read(issuer,'5bc926feb64d76445a38d0082517018ef13667e0954d19d78ef9580e2f17be34').decode();ib=read(oldissuer,'3b7e7a7101de9b5345256bfba2bf6993de9f60c125002292e66f4a6d1ccad61b').decode();ider=doc(issuer.parent/'issue-source-derivation.json');expectedissuer=ib
pairs=[('boundary-preparation-source-v7','boundary-preparation-source-v8'),('boundary-preparation-root-launch-v8','boundary-preparation-root-launch-v9'),('boundary-preparation-root-source-review-v7.json','boundary-preparation-root-source-review-v8.json'),('boundary-preparation-root-disposition-v8.json','boundary-preparation-root-disposition-v9.json'),('boundary-preparation-v8','boundary-preparation-v9'),('boundary-bindings-v6','boundary-bindings-v7')]
for a,b in pairs:check('issuer unique substitution '+a,expectedissuer.count(a)==1);expectedissuer=expectedissuer.replace(a,b)
check('issuer exact6 substitutions and2defs',isrc==expectedissuer and defs(isrc)==defs(ib) and len(defs(isrc))==2 and ider['exact_path_replacements']==[list(v)for v in pairs] and ider['actual_request_issued']is False)
for record in [doc(H/'source-generation.json'),doc(H/'acceptance/source-generation.json')]:
 for k in ['execution_authorization','proof_acceptance','full_port_complete']:check('generation no authority '+k,record[k]is False)
for sub in ['', 'acceptance/']:
 for d in doc(H/(sub+'source-metadata-reads.json')):read(d['path'],d['sha256'])
read(__file__)
result={'schema':'persistent_string_promotion_capture_v8_independent_concrete_source_checks_v1','check_count':len(checks),'checks':checks,'checked_files':checked,'source_review_passed':True,'blocking_findings':[],'capture_changed_assignments':sorted(changed),'unchanged_capture_definitions':25,'acceptance_closed_changes_including_one_whole_session_vector':27,'unchanged_acceptance_definitions':4,'issuer_path_substitutions':6,'unchanged_issuer_definitions':2,'declared_input_count':13200,'declared_input_bytes_stat_only':1930776005,'jobs':11,'leaders':585,'controls':59,'scope':'Concrete source, closed substitutions and bounded metadata joins. Generator pure functions and capture preflight use owned fictional data; inspect_leaf is an in-memory stub. Seven selected acceptance assertions use in-memory fixtures. No capture/full_prepare/acceptance/issuer entrypoint or physical payload read/stat. Runtime maps and root/peer embedded checked maps are not followed.','actual_capture_or_prepare_executed':False,'actual_acceptance_helper_executed':False,'actual_request_issuer_executed':False,'binding_input_payloads_read_or_statted':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'results.json').open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'status':'passed','checks':len(checks),'checked_files':len(checked),'result_sha256':hashlib.sha256((O/'results.json').read_bytes()).hexdigest(),'full_port_complete':False},sort_keys=True))
