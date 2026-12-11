"""Fictional in-memory scaffold checks; no runtime target execution."""
import ast,copy,hashlib,json,sys
from pathlib import Path
from unittest.mock import patch
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-preparation-source-v8'
def loader(p,h):
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h
 n={'__name__':'_fictional_generator_tests','__file__':str(p)};exec(compile(b,str(p),'exec'),n);return n,b
g,gb=loader(H/'build-v8.py','e74633aedcfff0b30c92a37dd958c2cede1b3e01992327ab7e8156456b862318')
a,ab=loader(H/'acceptance/build-acceptance.py','8ed381df590bb48a89bb15c78cd444356d0f573c29a7f9e7a4016c85f510288a')
cases=[]
def case(name,accepted,call):
 try:call()
 except (ValueError,AssertionError,TypeError,KeyError) as e:
  if accepted:raise
  cases.append({'name':name,'accepted':False,'error':str(e)})
 else:
  assert accepted,name+' unexpectedly accepted';cases.append({'name':name,'accepted':True})
def good(x):assert x
def hs(s):return hashlib.sha256(('fictional-only:'+s).encode()).hexdigest()
pr=(H/'PARAMETERS.pending.json').read_bytes();pending=json.loads(pr);p=copy.deepcopy(pending)
for k in ('binding','selected_history','materializer','materializer_root_review'):p[k]['sha256']=hs(k)
p['selection_root_review']={'path':str(C/'persistent-string-promotion-boundary-selection-root-draft-review-v8.json'),'sha256':hs('root')}
p['selection_peer_review']={'path':str(C/'persistent-string-promotion-boundary-selection-independent-review-v9.json'),'sha256':hs('peer')}
p.update(selection_root_review_schema='persistent_string_promotion_boundary_selection_root_draft_review_v8',expected_input_count=2,expected_input_bytes=13,post_disposition_sessions=list(range(100,110)))
case('capture concrete fictional parameters',True,lambda:g['validate_parameters'](p))
case('capture pending parameters refuse',False,lambda:g['validate_parameters'](pending))
for k in ('binding','selected_history','selection_root_review','selection_peer_review','materializer','materializer_root_review'):
 q=copy.deepcopy(p);q[k]['sha256']=None;case('capture unresolved '+k,False,lambda q=q:g['validate_parameters'](q))
for k in ('expected_input_count','expected_input_bytes'):
 for v in (None,True,0,1.0):
  q=copy.deepcopy(p);q[k]=v;case('capture primitive '+k+repr(v),False,lambda q=q:g['validate_parameters'](q))
for k,v in [('expected_input_count',16384),('expected_input_bytes',2*2**30+1),('expected_job_count',10),('expected_leader_count',584),('expected_control_count',58),('post_disposition_sessions',[100,100]),('post_disposition_sessions',[None]),('selection_root_review_schema',None)]:
 q=copy.deepcopy(p);q[k]=v;case('capture bound '+k,False,lambda q=q:g['validate_parameters'](q))
for k in ('execution_authorization','proof_acceptance','full_port_complete'):
 q=copy.deepcopy(p);q[k]=True;case('capture authority '+k,False,lambda q=q:g['validate_parameters'](q))
q=copy.deepcopy(p);q['expected_input_count']=16383;case('capture16383 leaves history slot',True,lambda:g['validate_parameters'](q))
def pending_cli(scope,b,path):
 reads=[]
 def read(v,ledger):reads.append(v['path']);assert v['path']==str(path);return b
 def forbidden(*x,**y):raise AssertionError('pending attempted output or target probe')
 with patch.object(sys,'argv',['fixture','--parameters-path',str(path),'--parameters-sha256',hashlib.sha256(b).hexdigest()]),patch.dict(scope,{'bounded_read':read}),patch.object(Path,'open',forbidden),patch.object(Path,'exists',forbidden),patch.object(Path,'is_symlink',forbidden):
  try:scope['main']()
  except ValueError:assert reads==[str(path)];return
 raise AssertionError('pending accepted')
case('capture pending CLI stops before target read/probe/write',True,lambda:pending_cli(g,pr,H/'PARAMETERS.pending.json'))
jobs=[{'session_id':None}]+[{'session_id':s}for s in p['post_disposition_sessions']]
binding=dict.fromkeys(g['BINDING_FIELDS'])
binding.update(schema='persistent_string_promotion_v8_boundary_bindings_v1',issuer='root',recorded_utc='2030-01-01T00:00:01+00:00',input_refs={str(C/'fictional-a'):hs('a'),str(C/'fictional-b'):hs('b')},post_disposition_jobs=jobs,all_known_control_pids=list(range(200,259)),proof_acceptance=False,full_port_complete=False)
sel={'schema':p['selection_root_review_schema'],'issuer':'root','recorded_utc':'2030-01-01T00:00:02+00:00','binding':p['binding'],'independent_review':p['selection_peer_review'],'input_count':2,'total_input_bytes_stat_only':13,'post_disposition_command_jobs':11,'declared_worker_groups':585,'declared_control_pids':59,'all_writers_must_be_quiescent_during_physical_capture':True}
for k in ('actual_complete_closure_verified','all_original_payloads_reread','actual_full_preparation_accepted','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):sel[k]=False
mat={'schema':'persistent_string_promotion_boundary_builder_root_source_review_v7','issuer':'root','source_review_passed':True,'blocking_findings':[],'source':p['materializer'],'checked_files':{str(g['MATERIALIZER']):p['materializer']['sha256']},'output_generation':g['DEST'].name,'recorded_utc':'2030-01-01T00:00:00+00:00'}
for k in ('execution_authorization','actual_full_preparation_accepted','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):mat[k]=False
hist={'binding':p['binding'],'jobs':jobs,'leaders':[{'fixture':i}for i in range(585)],'control_pids':list(range(200,259)),'post_disposition_sessions':p['post_disposition_sessions'],'proof_acceptance':False,'full_port_complete':False}
case('capture complete fictional source metadata',True,lambda:g['validate_metadata'](p,binding,sel,mat,hist))
for k,v in [('input_count',3),('input_count',2.0),('total_input_bytes_stat_only',14),('post_disposition_command_jobs',10),('declared_worker_groups',584),('declared_control_pids',58),('all_writers_must_be_quiescent_during_physical_capture',False),('actual_full_preparation_accepted',True),('recorded_utc','2029-01-01T00:00:00+00:00')]:
 q=copy.deepcopy(sel);q[k]=v;case('capture selection '+k+repr(v),False,lambda q=q:g['validate_metadata'](p,binding,q,mat,hist))
for k,v in [('source_review_passed',False),('blocking_findings',['fixture']),('checked_files',{}),('output_generation','wrong'),('recorded_utc','2031-01-01T00:00:00+00:00'),('proof_acceptance',True)]:
 q=copy.deepcopy(mat);q[k]=v;case('capture MAT '+k,False,lambda q=q:g['validate_metadata'](p,binding,sel,q,hist))
for k in ('jobs','leaders','control_pids','post_disposition_sessions'):
 q=copy.deepcopy(hist);q[k]=q[k][:-1];case('capture complete vector '+k,False,lambda q=q:g['validate_metadata'](p,binding,sel,mat,q))
base={}
for n,h in g['BASELINES'].items():b=(g['OLD']/n).read_bytes();assert hashlib.sha256(b).hexdigest()==h;base[n]=b
runtime,con=g['generate_source'](base['prepare.py'].decode(),p);tree=ast.parse(runtime)
case('capture14 assignments25 byte-identical definitions',True,lambda:good(len(con['changed_assignments'])==14 and len(con['unchanged_functions_and_class'])==25 and con['all_function_and_class_bytes_unchanged']))
assign={n.targets[0].id:ast.unparse(n.value)for n in tree.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
case('capture16384 file cap and original byte caps',True,lambda:good(assign['MAX_FILES']=='16384' and assign['MAX_LEAF']=='256 * 2 ** 20' and assign['MAX_TOTAL']=='2 * 2 ** 30'))
case('capture altered baseline refuses',False,lambda:g['generate_source'](base['prepare.py'].decode()+'\n',p))
case('capture pending source generation refuses',False,lambda:g['generate_source'](base['prepare.py'].decode(),pending))
sr={'path':str(g['SELF']),'sha256':hashlib.sha256(runtime.encode()).hexdigest()}
templates=[json.loads(base[n])for n in ('command-template.json','root-request-template.json','terminal-collection-contract.json')]
command,request,terminal=g['derive_templates'](sr,p,*templates)
case('capture unchanged loader and nine argv',True,lambda:good(command['argv'][:5]==templates[0]['argv'][:5] and len(command['argv'])==9 and command['argv'][5:8]==[sr['path'],sr['sha256'],sr['sha256']] and command['argv'][8] is None))
case('capture unissued ten-field request',True,lambda:good(set(request)==set(templates[1]) and len(request)==10 and request['issued_utc'] is None and request['runner_root_source_review']['sha256'] is None))
case('capture terminal only two path changes',True,lambda:good({k:v for k,v in terminal.items()if k not in ('collection_path','outcome_path')}=={k:v for k,v in templates[2].items()if k not in ('collection_path','outcome_path')}))
for b in (b'{"x":1,"x":2}',b'{"x":NaN}',b'{"x":1e999}'):case('strict JSON '+b.decode(),False,lambda b=b:g['strict_json'](b))
apr=(H/'acceptance/PARAMETERS.pending.json').read_bytes();apending=json.loads(apr);ap=copy.deepcopy(apending)
for k in ('command_template','terminal_contract','binding','selected_history'):ap[k]['sha256']=hs(k)
ap.update(binding=p['binding'],selected_history=p['selected_history'],input_count=2,input_bytes=13,post_disposition_sessions=p['post_disposition_sessions'])
cb=a['CONTRACT'].read_bytes();assert hashlib.sha256(cb).hexdigest()==a['CONTRACT_SHA'];contract=json.loads(cb)
case('acceptance concrete fictional parameters',True,lambda:a['validate_parameters'](ap))
case('acceptance pending refuses',False,lambda:a['validate_parameters'](apending))
case('acceptance pending CLI no targets/writes',True,lambda:pending_cli(a,apr,H/'acceptance/PARAMETERS.pending.json'))
for k in ('command_template','terminal_contract','binding','selected_history','acceptance_contract'):
 q=copy.deepcopy(ap);q[k]['sha256']=None;case('acceptance unresolved '+k,False,lambda q=q:a['validate_parameters'](q))
for k,v in [('input_count',16384),('input_count',True),('input_bytes',2*2**30+1),('input_bytes',13.0),('job_count',10),('leader_count',584),('control_count',58),('post_disposition_sessions',[None]),('post_disposition_sessions',[100,100])]:
 q=copy.deepcopy(ap);q[k]=v;case('acceptance bound '+k+repr(v),False,lambda q=q:a['validate_parameters'](q))
for k in ('actual_root_request','actual_tool_terminal_collection','actual_outcome'):
 q=copy.deepcopy(ap);q[k]={'fixture':'actual'};case('acceptance future actual '+k,False,lambda q=q:a['validate_parameters'](q))
for k in ('execution_authorization','proof_acceptance','full_port_complete'):
 q=copy.deepcopy(ap);q[k]=True;case('acceptance authority '+k,False,lambda q=q:a['validate_parameters'](q))
case('acceptance complete fictional metadata',True,lambda:a['validate_metadata'](ap,command,terminal,binding,hist,contract))
for k in ('jobs','leaders','control_pids','post_disposition_sessions'):
 q=copy.deepcopy(hist);q[k]=q[k][:-1];case('acceptance complete vector '+k,False,lambda q=q:a['validate_metadata'](ap,command,terminal,binding,q,contract))
for k,v in [('future_record_path','/tmp/wrong'),('history_path','/tmp/wrong'),('exact_fields',contract['exact_fields'][:-1])]:
 q=copy.deepcopy(contract);q[k]=v;case('acceptance contract '+k,False,lambda q=q:a['validate_metadata'](ap,command,terminal,binding,hist,q))
abase=a['BASELINE'].read_bytes();assert hashlib.sha256(abase).hexdigest()==a['BASELINE_SHA']
helper,acon=a['generate_source'](abase.decode(),ap)
case('acceptance four byte-identical helpers and whole-session replacement',True,lambda:good(acon['function_bytes_and_AST_unchanged'] and len(acon['unchanged_functions'])==4 and acon['complete_session_vector_replaced_once']))
case('acceptance candidate parse only',True,lambda:ast.parse(helper))
case('acceptance pending cannot generate',False,lambda:a['generate_source'](abase.decode(),apending))
case('acceptance changed baseline refuses',False,lambda:a['generate_source'](abase.decode()+'\n',ap))
case('runtime sources remain absent',True,lambda:good(not(H/'prepare.py').exists() and not(H/'acceptance/confirm-preparation.candidate.py').exists()))
report={'schema':'persistent_string_promotion_capture_v8_generators_fictional_checks_v1','capture_generator':{'path':str(H/'build-v8.py'),'sha256':hashlib.sha256(gb).hexdigest()},'acceptance_generator':{'path':str(H/'acceptance/build-acceptance.py'),'sha256':hashlib.sha256(ab).hexdigest()},'total':len(cases),'positive':sum(x['accepted']for x in cases),'refusal':sum(not x['accepted']for x in cases),'cases':cases,'capture_changed_assignments':14,'capture_runtime_definitions_byte_identical':25,'acceptance_replacement_count':acon['replacement_count'],'acceptance_helper_definitions_byte_identical':4,'fictional_hashes_and_candidate_strings_only_in_memory':True,'actual_binding_or_runtime_metadata_read':False,'selected_payloads_read_or_statted':False,'generated_runtime_sources_written':False,'actual_prepare_capture_scan_gate_proof_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with(H/'generator-fictional-results.json').open('xb')as f:f.write(b)
print(json.dumps({k:v for k,v in report.items()if k!='cases'},sort_keys=True))
