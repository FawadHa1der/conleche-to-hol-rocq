"""In-memory driverV5 component checks; no runtime source import or physical reads."""
import ast,copy,hashlib,json,re,sys
from pathlib import Path,PurePosixPath
from unittest.mock import patch
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-boundary-review-source-v5'
raw=(H/'build-source.py').read_bytes();assert hashlib.sha256(raw).hexdigest()=='aa461bd13c087fa43195df04fd4c1da60f43b5e1168d8fc56543884e8fce3d19'
g={'__name__':'_driver_generator_fixtures','__file__':str(H/'build-source.py')};exec(compile(raw,str(H/'build-source.py'),'exec'),g)
cases=[]
def case(name,accept,call):
 try:call()
 except (ValueError,AssertionError,TypeError,KeyError)as e:
  if accept:raise
  cases.append({'name':name,'accepted':False,'error':str(e)})
 else:assert accept,name+' unexpectedly accepted';cases.append({'name':name,'accepted':True})
def good(v):assert v
def hs(label):return hashlib.sha256(('fictional-only:'+label).encode()).hexdigest()
pr=(H/'parameters.pending.json').read_bytes();pending=json.loads(pr);p=copy.deepcopy(pending)
for key,v in p['descriptors'].items():
 if v['sha256'] is None:v['sha256']=hs(key)
p['descriptors']['selection_root']['path']=str(C/'persistent-string-promotion-boundary-selection-root-draft-review-v8.json')
p['post_disposition_job_sessions']=[None]+list(range(100,110));refs=p['descriptors']
case('concrete fictional20 descriptors and11 session positions',True,lambda:g['validate_parameters'](p))
case('pending parameters refuse',False,lambda:g['validate_parameters'](pending))
for key in refs:
 q=copy.deepcopy(p);q['descriptors'][key]['sha256']=None;case('unresolved '+key,False,lambda q=q:g['validate_parameters'](q))
for key in ('capture','preparation_acceptance_contract'):
 q=copy.deepcopy(p);q['descriptors'][key]['sha256']=hs('wrong');case('fixed additive component '+key,False,lambda q=q:g['validate_parameters'](q))
for key in ('execution_authorization','proof_acceptance','full_port_complete'):
 q=copy.deepcopy(p);q[key]=True;case('authority '+key,False,lambda q=q:g['validate_parameters'](q))
for value in (None,[],[None]*10,[None]*10+[True],[None]*10+[0]):
 q=copy.deepcopy(p);q['post_disposition_job_sessions']=value;case('typed complete job positions '+repr(value),False,lambda q=q:g['validate_parameters'](q))
def pending_main():
 reads=[]
 def sr(path,digest):reads.append(str(path));assert str(path)==str(H/'parameters.pending.json');return pr
 def forbidden(*x,**y):raise AssertionError('pending read/write beyond parameter')
 with patch.object(sys,'argv',['fixture','--parameters-path',str(H/'parameters.pending.json'),'--parameters-sha256',hashlib.sha256(pr).hexdigest()]),patch.dict(g,{'source_read':sr}),patch.object(Path,'open',forbidden),patch.object(Path,'exists',forbidden),patch.object(Path,'is_symlink',forbidden):
  try:g['main']()
  except ValueError:assert reads==[str(H/'parameters.pending.json')];return
 raise AssertionError('pending main accepted')
case('pending main stops before metadata/target reads or writes',True,pending_main)
def review(keys):
 return {'issuer':'root','source_review_passed':True,'blocking_findings':[],'checked_files':{refs[k]['path']:refs[k]['sha256']for k in keys},'proof_acceptance':False,'full_port_complete':False}
metadata={'builder_root':review(['builder']),'collector_root':review(['collector','scan_template']),'preparation_root':review(['preparation','preparation_template','preparation_contract','builder','builder_root']),'writer_root':review([*g['WRITER_ROLES'],'builder','builder_root'])}
metadata['writer_root']['checked_files'][str(C/'fictional-required-writer-control.json')]=hs('extra-writer-control')
jobs=[{'session_id':s}for s in p['post_disposition_job_sessions']]
metadata['selection_root']={'issuer':'root','binding':refs['binding'],'post_disposition_command_jobs':11,'declared_worker_groups':585,'declared_control_pids':59,'proof_acceptance':False,'full_port_complete':False}
metadata['binding']={'schema':'persistent_string_promotion_v8_boundary_bindings_v1','post_disposition_jobs':jobs,'all_known_control_pids':list(range(200,259)),'proof_acceptance':False,'full_port_complete':False}
metadata['selected_history']={'binding':refs['binding'],'jobs':jobs,'leaders':[{'fixture':i}for i in range(585)],'control_pids':list(range(200,259)),'post_disposition_sessions':list(range(100,110)),'proof_acceptance':False,'full_port_complete':False}
contract=Path(refs['preparation_acceptance_contract']['path']).read_bytes();assert hashlib.sha256(contract).hexdigest()==refs['preparation_acceptance_contract']['sha256'];metadata['preparation_acceptance_contract']=json.loads(contract)
case('complete fictional reviewed source metadata',True,lambda:g['validate_metadata'](refs,metadata,p))
for role in ('builder_root','collector_root','preparation_root','writer_root'):
 for key,val in [('source_review_passed',False),('blocking_findings',['fixture']),('checked_files',{}),('proof_acceptance',True)]:
  q=copy.deepcopy(metadata);q[role][key]=val;case('root clearance '+role+key,False,lambda q=q:g['validate_metadata'](refs,q,p))
for role in g['WRITER_ROLES']:
 q=copy.deepcopy(metadata);del q['writer_root']['checked_files'][refs[role]['path']];case('writer dependency '+role,False,lambda q=q:g['validate_metadata'](refs,q,p))
for key,val in [('post_disposition_command_jobs',10),('declared_worker_groups',584),('declared_control_pids',58),('declared_control_pids',59.0)]:
 q=copy.deepcopy(metadata);q['selection_root'][key]=val;case('history census '+key+repr(val),False,lambda q=q:g['validate_metadata'](refs,q,p))
for key in ('jobs','leaders','control_pids','post_disposition_sessions'):
 q=copy.deepcopy(metadata);q['selected_history'][key]=q['selected_history'][key][:-1];case('complete selected vector '+key,False,lambda q=q:g['validate_metadata'](refs,q,p))
for key,val in [('future_record_path','/tmp/wrong'),('history_path','/tmp/wrong'),('exact_fields',[])]:
 q=copy.deepcopy(metadata);q['preparation_acceptance_contract'][key]=val;case('acceptance contract '+key,False,lambda q=q:g['validate_metadata'](refs,q,p))
baselines={}
for name,h in g['BASELINES'].items():
 b=(g['OLD']/name).read_bytes();assert hashlib.sha256(b).hexdigest()==h;baselines[name]=b
files,con=g['render'](p,baselines,metadata)
case('runtime changes8 assignments20 identical definitions2 count literals',True,lambda:good(len(con['changed_assignments'])==8 and len(con['unchanged_definitions'])==20 and len(con['authorized_count_literal_changes'])==2 and con['all20_definitions_byte_identical']))
case('runtime parses only',True,lambda:ast.parse(files['review.py']))
tree=ast.parse(files['review.py']);counts=[(fn.name,n.value)for fn in tree.body if isinstance(fn,ast.FunctionDef)for n in ast.walk(fn)if isinstance(n,ast.Constant)and type(n.value)is int and n.value in (8192,16384)]
case('only two driver16384 predicates',True,lambda:good(counts==[('capsule_pins',16384),('main',16384)]))
case('changed runtime baseline refuses',False,lambda:g['retarget_counts'](baselines['review.py']+b'\n'))
case('pending render refuses before source production',False,lambda:g['render'](pending,baselines,metadata))
command=json.loads(files['command-template.json']);oldcommand=json.loads(baselines['command-template.json']);capsule=json.loads(files['capsule-template.json']);terminal=json.loads(files['terminal-collection-contract.json']);closure=json.loads(files['writer-closure-requirements.json'])
case('nineargv unchanged bootstrap and finalnull',True,lambda:good(command['argv'][:5]==oldcommand['argv'][:5] and len(command['argv'])==9 and command['argv'][8]is None and command['argv'][6]==command['argv'][7]==hashlib.sha256(files['review.py']).hexdigest()))
case('capsule20fields and all actual authority false',True,lambda:good(len(capsule)==20 and capsule['recorded_utc']is None and capsule['input_refs']=={} and all(capsule[k]is False for k in ('actual_review_authorized','all_relevant_controls_listed','no_intervening_command_jobs','proof_acceptance','full_port_complete'))))
case('capsule future exact generations',True,lambda:good(capsule['original_preparation']['path']==str(g['DEST']/'preparation-result.json') and 'root-launch-v9/'in capsule['preparation_collection']['path'] and 'preparation-v9/'in capsule['preparation_outcome']['path'] and 'absence-root-launch-v7/'in capsule['scan_collection']['path'] and 'absence-v7/'in capsule['final_absence']['path']))
case('full writer checked map preserved including extra control',True,lambda:good(closure['required_writer_root_checked_files']==metadata['writer_root']['checked_files'] and closure['root_source_context_entries']==len(metadata['writer_root']['checked_files'])))
case('all5 writer controls plus root required',True,lambda:good(closure['fixed_source_control_pins']=={**{refs[k]['path']:refs[k]['sha256']for k in g['WRITER_ROLES']},refs['writer_root']['path']:refs['writer_root']['sha256']}))
case('terminal timed wrappers and fresh reviewV7',True,lambda:good(terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc'] and terminal['collection_path']==str(g['ROOT_LAUNCH']/'tool-terminal-collection.json') and terminal['outcome_path']==str(g['OUT']/'outcome.json')))
class StopBeforeOutputs(Exception):pass
def main_handoff():
 params=(json.dumps(p,sort_keys=True)+'\n').encode();reads=[]
 def sr(path,h):
  path=str(path);reads.append(path)
  if path==str(H/'fictional-parameters.json'):return params
  for n,b in baselines.items():
   if path==str(g['OLD']/n):return b
  for k,r in refs.items():
   if path==r['path']:return json.dumps(metadata[k]).encode() if k in metadata else b'fictional source metadata'
  return b'fictional unchanged dependency'
 def render(value,base,data):
  assert value==p and base==baselines and data==metadata
  raise StopBeforeOutputs()
 def forbidden(*x,**y):raise AssertionError('main fixture attempted outputs')
 with patch.object(sys,'argv',['fixture','--parameters-path',str(H/'fictional-parameters.json'),'--parameters-sha256',hashlib.sha256(params).hexdigest()]),patch.dict(g,{'source_read':sr,'render':render}),patch.object(Path,'open',forbidden),patch.object(Path,'exists',forbidden),patch.object(Path,'is_symlink',forbidden):
  try:g['main']()
  except StopBeforeOutputs:return
 raise AssertionError('main handoff not reached')
case('main passes complete parameter object without old shadowing bug',True,main_handoff)
cap=(H/'canonical_capture.py').read_bytes();assert hashlib.sha256(cap).hexdigest()=='7453207d8d8939fd809dc0347963d9734e153dae2edabb8ecc4769aee51c51c4'
ct=ast.parse(cap);nodes=[n for n in ct.body if isinstance(n,ast.FunctionDef)and n.name in ('need','validate_map')];assert len(nodes)==2
scope={'PurePosixPath':PurePosixPath,'re':re,'ROOT':str(R),'PYTHON':'/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','PYTHON_SHA':'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7','MAX_FILES':16384}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure local capture map validator>','exec'),scope)
pins={str(C/f'fictional-{i}.json'):hs(str(i))for i in range(16384)}
case('local capture accepts16384 in-memory descriptors',True,lambda:scope['validate_map'](pins))
case('local capture refuses16385',False,lambda:scope['validate_map']({**pins,str(C/'fictional-extra.json'):hs('extra')}))
case('local capture refuses alias',False,lambda:scope['validate_map']({'/tmp/not-allowed':hs('bad')}))
case('no final review.py published',True,lambda:good(not(H/'review.py').exists()))
report={'schema':'persistent_string_promotion_boundary_driver_v5_generator_fictional_checks_v1','generator':{'path':str(H/'build-source.py'),'sha256':hashlib.sha256(raw).hexdigest()},'total':len(cases),'positive':sum(x['accepted']for x in cases),'refusal':sum(not x['accepted']for x in cases),'cases':cases,'runtime_unchanged_definition_count':20,'runtime_count_literal_changes':2,'runtime_module_assignment_changes':8,'local_capture_file_cap':16384,'local_capture_definition_count':7,'full_writer_map_conserved':True,'main_parameter_shadowing_regression_checked':True,'fictional_params_and_runtime_strings_only_in_memory':True,'runtime_target_sources_imported':False,'actual_selected_inputs_read_or_statted':False,'actual_prepare_capture_scan_gate_proof_executed':False,'final_runtime_source_written':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with(H/'generator-fictional-results.json').open('xb')as f:f.write(b)
print(json.dumps({k:v for k,v in report.items()if k!='cases'},sort_keys=True))
