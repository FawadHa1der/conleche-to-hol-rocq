"""Fictional V7 integration, ordinary-dispatch and final-boundary sequencing tests.

Real pure capture binding, complete collection, actual-peer and guard absence
predicates run over memory. The expensive full post-validator and recovered
historical-context evaluator are explicit routing spies, NOT actual validation.
No original evidence, process, resource, compiler, audit or launcher is accessed.
"""
from pathlib import Path
HERE=Path(__file__).resolve().parent
_TEST_SOURCE=(HERE/'test_operational_v9.py').read_bytes()
_SCOPE={'__name__':'_fictional_components','__file__':str(HERE/'test_operational_v9.py')}
exec(compile(_TEST_SOURCE,_SCOPE['__file__'],'exec'),_SCOPE)
globals().update({k:v for k,v in _SCOPE.items() if not k.startswith('__')})
CAPTURE=load_source('capture')
AUDIT_GUARD=POST['guard_functions'](SOURCES['audit_guard'])

def complete_collection(summary,argv,at=14):
 result={'chunk_id':'fictional-complete','wall_time_seconds':0,'original_token_count':1,
         'output':POST['canon'](summary)+'\n','exit_code':0}
 args={'cmd':shlex.join(argv),'workdir':str(ROOT),'max_output_tokens':1000,'yield_time_ms':1000}
 start={'tool':'exec_command','arguments':args,'tool_result':result}
 return {'schema':'hol_completed_audit_post_capture_actual_tool_collection_v1','recorded_utc':when(at),
         'session_id':None,'tool':'exec_command','arguments':args,'tool_result':result,'start':start,
         'collections':[],'direct_tool_terminal_collected':True,**FALSE}

def bundle_fixture():
 i=FictionalInputs();events=[]
 for name,(path,sha) in H['FIXED'].items():
  key={'capture_loader':'loader'}.get(name,name)
  i.at({'path':path,'sha256':sha},{'fictional_source_descriptor':name},SOURCES.get(key,b'fictional source'))
 checked={}
 for n in range(45):
  r=i.put('capture-reviewed-source-'+str(n),{'fictional':n});checked[r['path']]=r['sha256']
 i.at(H['fixed']('capture_root'),{'checked_files':checked})
 refs={k:i.put('audit-'+k,{'fictional':k}) for k in POST['REF_KEYS'] if k!='root_evidence_observation'}
 refs['guard']=H['fixed']('audit_guard');refs['recipe']=H['fixed']('audit_recipe')
 previous={'leaders':[leader(n) for n in range(1000,1124)],'required_absent_pids':[3100]}
 leaders=previous['leaders']+[leader(n) for n in range(2000,2106)]+[leader(n) for n in range(2200,2203)]
 context={'leaders':leaders,'required_absent_pids':list(range(3100,3114))}
 recovery={'receipt_refs':[i.put('recovered-receipt-'+str(n),{}) for n in range(106)],'later_jobs':[]}
 i.at(refs['recovery_certificate'],recovery)
 i.at(refs['tool_collection'],{'session_id':50000,'tool':'write_stdin','recorded_utc':when(8)})
 i.at(refs['linux_job_receipt'],{'leader':leader(2300)})
 i.at(refs['outer_outcome'],{'launcher_pid':3200,'runner_pid':3201})
 launch={'launcher_pid':3200,'launcher_process_identity':{'pid':3200,'starttime':123}}
 runner={'runner_pid':3201,'runner_process_identity':{'pid':3201,'starttime':124}}
 i.at(refs['launch_start'],launch);i.at(refs['runner_start'],runner)
 base_abs=i.put('old124-absence',{'leaders':previous['leaders']})
 base_ref=i.put('old-base-gate',{'fresh_root_absence':base_abs})
 guard=dict(AUDIT_GUARD)
 guard['BASE_GATE']=PurePosixPath(base_ref['path']);guard['BASE_GATE_SHA']=base_ref['sha256']
 def recovered(*args):events.append('recovery-context-spy');return clone(context)
 guard['validate_recovery']=recovered
 capsule={'schema':'hol_remaining100_completed_audit_post_inputs_v1',
          'refs':{**refs,'root_evidence_observation':None},'expected_outer_argv':['fictional-auditor-loader']}
 cp={'schema':'hol_completed_audit_post_capture_plan_v1','issuer':'root','recorded_utc':when(9),
     'capsule':capsule,'input_refs':dict(i.pins),'source_review':H['fixed']('post_root'),
     'capture_directory':str(CAPTURE['OUT']),'expected_membership':{},'scope':CAPTURE['SCOPE'],**FALSE}
 plan_ref=i.put('capture-plan',cp)
 cr={'schema':'hol_completed_audit_post_capture_plan_root_review_v1','issuer':'root','recorded_utc':when(10),
     'plan':plan_ref,'validator_source_review':H['fixed']('post_root'),'helper_source':H['fixed']('capture'),
     'loader_source':H['fixed']('capture_loader'),'checked_files':{**cp['input_refs'],plan_ref['path']:plan_ref['sha256']},
     'source_review_passed':True,'blocking_findings':[],'execution_authorization':False,**FALSE}
 review_ref=i.put('capture-review',cr)
 observed={**cp['input_refs'],plan_ref['path']:plan_ref['sha256'],review_ref['path']:review_ref['sha256']}
 def out(name,value):
  r={'path':str(CAPTURE['OUT']/name),'sha256':hashlib.sha256(name.encode()).hexdigest()};return i.at(r,value)
 obs_ref=out('root-evidence-observation.json',{'input_refs':observed,'finished_utc':when(12)})
 late=clone(capsule);late['refs']['root_evidence_observation']=obs_ref
 capsule_ref=out('post-inputs.json',late)
 result={'schema':'hol_remaining100_completed_audit_post_validation_result_v2',
         'status':'retained_terminal_consistency_checked_pending_independent_root_disposition',
         'checked_refs':late['refs'],'original_transport_gap_preserved':True,
         'original_tool_terminal_collected':False,'original_parent_exit_reobserved':False,
         'root_disposition':None,'compiler_launch_authorized':False,**FALSE}
 result_ref=out('validator-result.json',result)
 summary={'schema':'hol_completed_audit_post_capture_result_v1',
  'status':'finite_capture_and_pure_validation_passed_pending_actual_peer','plan':plan_ref,'root_plan_review':review_ref,
  'helper_source':H['fixed']('capture'),'loader_source':H['fixed']('capture_loader'),'validator':H['fixed']('post'),
  'observation':obs_ref,'validator_result':result_ref,'captured_file_count':len(observed),
  'captured_total_bytes':sum(len(i.raw({'path':p,'sha256':h})) for p,h in observed.items()),
  'original_tool_terminal_collected':False,'original_parent_exit_reobserved':False,'compiler_launch_authorized':False,**FALSE}
 summary_ref=out('capture-summary.json',summary)
 argv=[H['PYTHON'],'-I','-B','-c',SOURCES['loader'].decode(),'--plan-sha256',plan_ref['sha256'],'--review-sha256',review_ref['sha256']]
 collection_ref=i.put('capture-collection',complete_collection(summary,argv))
 peer_refs={'source_contract':H['fixed']('post_contract'),'validator_source_review':H['fixed']('post_root'),
  'capture_plan_review':review_ref,'capture_result':summary_ref,'capture_tool_collection':collection_ref,
  'auditor_tool_collection':refs['tool_collection'],'auditor_report':refs['auditor_report'],
  'validator_result':result_ref,'root_evidence_observation':obs_ref}
 peer_pins={**observed,**{r['path']:r['sha256'] for r in [*peer_refs.values(),capsule_ref]}}
 actual_peer={'schema':'hol_completed_audit_independent_actual_terminal_review_v1','reviewer':'fictional-independent-peer',
  'recorded_utc':when(15),'scope':PEER['SCOPE'],'blocking_findings':[],'checked_files':peer_pins,
  **peer_refs,'original_tool_terminal_collected':False,'original_parent_exit_reobserved':False,
  'new_audit_tool_exit_code':0,'compiler_launch_authorized':False,**FALSE}
 for k in ('actual_review_passed','full_report_verified','full106_receipt_anchors_verified','complete_tool_output_verified',
           'original_transport_gap_preserved','new_audit_tool_terminal_collected'):actual_peer[k]=True
 peer_ref=i.put('actual-peer',actual_peer)
 all_leaders=leaders+[leader(2300)];pids=sorted(set(context['required_absent_pids'])|{3200,3201})
 a=absence(all_leaders,pids,16,17,'persistent_string_promotion_auditor_post_peer_absence_v7')
 absence_ref=i.put('post-peer-projection',a)
 full={k:clone(a[k]) for k in ('started_utc','finished_utc','groups','observations','members','errors','disappeared','leaders')}
 full.update(schema='hol_remaining100_completed_audit_root_absence_v3',all_known_launcher_pids=pids,
 source=H['fixed']('audit_guard'),root_finalizer_source=H['fixed']('finalizer'),admitted_recovery_context=refs['auditor_admission'],
 new_receipt=refs['linux_job_receipt'],new_launcher_start=refs['launch_start'],new_runner_start=refs['runner_start'],
 new_control_identities=[launch['launcher_process_identity'],runner['runner_process_identity']],independent_actual_review=peer_ref,**FALSE)
 full_ref=i.put('full-post-peer-absence',full)
 disposition={'schema':'hol_remaining100_completed_audit_root_terminal_disposition_v1','issuer':'root','recorded_utc':when(18),
  'status':'read_only_completed_auditor_report_verified','scope':'completed_remaining100_auditor_collection_only_not_compiler_admission',
  'source_contract':H['fixed']('post_contract'),'validator':H['fixed']('post'),'validator_result':result_ref,
  'root_evidence_observation':obs_ref,'independent_actual_review':peer_ref,'tool_collection':refs['tool_collection'],
  'outer_outcome':refs['outer_outcome'],'concrete_bindings':refs['concrete'],'root_activation':refs['activation'],
  'linux_job_receipt':refs['linux_job_receipt'],'auditor_admission':refs['auditor_admission'],'auditor_report':refs['auditor_report'],
  'recovery_certificate':refs['recovery_certificate'],'post_terminal_absence':full_ref,'all_jobs_since_audit_listed':True,
  'later_jobs':[],'original_transport_gap_preserved':True,'original_tool_terminal_collected':False,
  'original_parent_exit_reobserved':False,'new_audit_tool_terminal_collected':True,'new_audit_tool_exit_code':0,
  'compiler_launch_authorized':False,**FALSE}
 disposition_ref=i.put('root29',disposition)
 bundle={'capture_plan':plan_ref,'capture_plan_review':review_ref,'capture_summary':summary_ref,
 'capture_collection':collection_ref,'post_inputs':capsule_ref,'root_observation':obs_ref,'validator_result':result_ref,
 'actual_peer':peer_ref,'root_disposition':disposition_ref,'post_peer_absence':absence_ref}
 def full_post(c,b):
  events.append('full-post-routing-spy');check(c==late)
  check(set(b)==set(observed)|{obs_ref['path']});return clone(result)
 post={**POST,'validate':full_post,'guard_functions':lambda raw:guard}
 modules={'post':post,'peer':PEER,'capture':CAPTURE}
 return {'inputs':i,'bundle':bundle,'modules':modules,'previous':previous,'events':events,'refs':refs,
         'full_ref':full_ref,'observed':observed,'result':result}

def bundle_checks():
 def run(f):return H['bundle_checks'](f['inputs'],f['bundle'],f['modules'],LEGACY,f['previous'])
 f=bundle_fixture()
 yes('fictional full bundle routes actual pure capture/collection/peer/absence predicates',lambda:check(len(run(f)['leaders'])==234))
 yes('fictional bundle explicitly calls full post and recovered-context spies',lambda:check(f['events']==['full-post-routing-spy','recovery-context-spy']))
 def mutate(name,fn):
  f=bundle_fixture();fn(f);no('bundle '+name,lambda:run(f))
 def doc(f,k):return f['inputs'].doc(f['bundle'][k])
 for key in ('compiler_launch_authorized','proof_acceptance','full_port_complete','original_tool_terminal_collected','original_parent_exit_reobserved'):
  mutate('root authority '+key,lambda f,key=key:doc(f,'root_disposition').update({key:True}))
 mutate('root boolean audit exit',lambda f:doc(f,'root_disposition').update(new_audit_tool_exit_code=False))
 mutate('root unknown field',lambda f:doc(f,'root_disposition').update(extra=0))
 mutate('disposition-time later jobs forbidden',lambda f:doc(f,'root_disposition').update(later_jobs=[{'session_id':60000}]))
 mutate('all audit jobs assertion required',lambda f:doc(f,'root_disposition').update(all_jobs_since_audit_listed=False))
 mutate('full post output mismatch',lambda f:doc(f,'validator_result').update(extra=True))
 mutate('full post rejection propagated',lambda f:f['modules']['post'].update(validate=lambda *a:(_ for _ in ()).throw(ValueError('fictional full post refusal'))))
 mutate('capture root omitted from own input map',lambda f:doc(f,'capture_plan')['input_refs'].pop(H['fixed']('capture_root')['path']))
 mutate('reviewed capture source omitted from own map',lambda f:doc(f,'capture_plan')['input_refs'].pop(ref('capture-reviewed-source-44')['path']))
 mutate('capture peer omitted from own input map',lambda f:doc(f,'capture_plan')['input_refs'].pop(H['fixed']('capture_peer')['path']))
 mutate('capture claimed count bool',lambda f:doc(f,'capture_summary').update(captured_file_count=True))
 mutate('capture incomplete bytes',lambda f:doc(f,'capture_summary').update(captured_total_bytes=0))
 mutate('capture result accepts proof',lambda f:doc(f,'capture_summary').update(proof_acceptance=True))
 mutate('capture terminal incomplete output',lambda f:doc(f,'capture_collection')['tool_result'].update(output='{}'))
 mutate('capture wrong start argv',lambda f:doc(f,'capture_collection')['start']['arguments'].update(cmd='wrong'))
 mutate('capture boolean terminal exit',lambda f:doc(f,'capture_collection')['tool_result'].update(exit_code=False))
 mutate('capture chronological drift',lambda f:doc(f,'capture_collection').update(recorded_utc=when(11)))
 mutate('actual peer missing exact pin',lambda f:doc(f,'actual_peer')['checked_files'].pop(ref('capture-reviewed-source-44')['path']))
 mutate('actual peer extra pin',lambda f:doc(f,'actual_peer')['checked_files'].update({ref('extra')['path']:'f'*64}))
 mutate('actual peer is root',lambda f:doc(f,'actual_peer').update(reviewer='root'))
 mutate('actual peer missing full106 fact',lambda f:doc(f,'actual_peer').update(full106_receipt_anchors_verified=False))
 mutate('actual peer too early',lambda f:doc(f,'actual_peer').update(recorded_utc=when(13)))
 mutate('auditor not explicitly collected',lambda f:f['inputs'].doc(f['refs']['tool_collection']).update(tool='exec_command'))
 mutate('auditor reuses lost42729',lambda f:f['inputs'].doc(f['refs']['tool_collection']).update(session_id=42729))
 mutate('baseline not124',lambda f:f['previous']['leaders'].pop())
 mutate('recovered receipt count incomplete',lambda f:f['inputs'].doc(f['refs']['recovery_certificate'])['receipt_refs'].pop())
 for key in ('source','root_finalizer_source','admitted_recovery_context','new_receipt','new_launcher_start','new_runner_start','independent_actual_review'):
  mutate('full absence provenance '+key,lambda f,key=key:f['inputs'].doc(f['full_ref']).update({key:ref('different')}))
 mutate('full absence controls omitted',lambda f:f['inputs'].doc(f['full_ref'])['all_known_launcher_pids'].pop())
 mutate('full absence control identity differs',lambda f:f['inputs'].doc(f['full_ref'])['new_control_identities'][0].update(starttime=999))
 mutate('full absence unknown field',lambda f:f['inputs'].doc(f['full_ref']).update(extra=True))
 mutate('full absence wrong schema',lambda f:f['inputs'].doc(f['full_ref']).update(schema='persistent_string_promotion_auditor_post_peer_absence_v7'))
 mutate('full absence primitive flags',lambda f:f['inputs'].doc(f['full_ref']).update(proof_acceptance=0))
 for key in ('started_utc','finished_utc','leaders','groups','observations','members','errors','disappeared'):
  mutate('projection differs '+key,lambda f,key=key:doc(f,'post_peer_absence').update({key:when(16) if key=='finished_utc' else when(15) if key=='started_utc' else ['fictional mismatch'] if key in ('members','errors','disappeared') else []}))
 mutate('projection controls differ',lambda f:doc(f,'post_peer_absence')['required_absent_pids'].pop())
 for name in ('capture_root','capture_peer'):
  f=bundle_fixture();path=H['fixed'](name)['path']
  doc(f,'capture_plan')['input_refs'].pop(path);doc(f,'capture_plan_review')['checked_files'].pop(path)
  try:run(f)
  except ValueError as error:
   yes('capture own closure specifically rejects '+name,lambda error=error:check('capture plan itself must include complete' in str(error)))
  else:raise AssertionError('capture closure omission accepted')

def dispatch_checks():
 node=next(n for n in ast.parse(SOURCES['guard_fragment']).body if isinstance(n,ast.FunctionDef) and n.name=='main_v7')
 def run(schema):
  events=[]
  class Probe:
   def bind(self,*a,**k):events.append('finite-probe-bind');return b''
   def json(self,*a,**k):events.append('finite-probe-json');return {'schema':schema}
  def ordinary():events.append('unchanged-V6-main');return 'ordinary unchanged'
  scope={'runtime_guard':lambda:events.append('runtime-check'),'require':LEGACY['require'],
   'sys':types.SimpleNamespace(argv=['guard','/fictional/gate','a'*64]),'V7BoundInputs':Probe,
   'PYTHON':'/fictional/python','PYTHON_SHA':'b'*64,'main':ordinary}
  exec(compile(ast.Module(body=[node],type_ignores=[]),'<V7 main dispatch only>','exec'),scope)
  result=scope['main_v7']();return result,events
 yes('ordinary gate literally delegates unchanged V6 main',lambda:check(run('persistent_string_promotion_root_one_shot_schedule_v2')==('ordinary unchanged',['runtime-check','finite-probe-bind','finite-probe-json','unchanged-V6-main'])))
 for schema in ('','future','persistent_string_promotion_root_one_shot_schedule_v7',None):
  no('unknown route refuses '+str(schema),lambda schema=schema:run(schema))
 tree=ast.parse(SOURCES['guard6']);main=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='main')
 yes('ordinary original lower_bound remains mandatory',lambda:check('lower_bound(bound,gate,known)' in ast.unparse(main).replace(' ','')))
 lower=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='lower_bound')
 yes('ordinary original actual42729 remains explicitly required',lambda:check('42729' in ast.unparse(lower) and 'zero-command diagnosis forbidden' in ast.unparse(lower)))

def preflight_fixture(change=None):
 """Call the exact new preflight function with every external edge replaced by spies."""
 events=[]
 class P(PurePosixPath):
  def resolve(self,strict=False):return self
  def absolute(self):return self
 v7path=P('/fictional/plan7');basepath=P('/fictional/plan6');outerpath=P('/fictional/outer7')
 gatepath=P('/fictional/gate');build=P('/fictional/build/target');log=P('/fictional/log/target');out=P('/fictional/out/target')
 base={'source_pins':{'/fictional/old-source':'e'*64},'command_argv':['python3','fictional-producer'],
       'expected_request_sha256':'f'*64}
 plan={'schema':'persistent_string_promotion_recovery_source_plan_v9','base_plan':{'path':str(basepath),'sha256':'b'*64},
       'source_inputs':{'/fictional/new-source':'d'*64},'ready':False,'actual_anchors':{str(n):None for n in range(18)},
       'execution_authorization':False,'compiler_launch_authorized':False,**FALSE}
 gate={'plan':{'path':str(v7path),'sha256':'a'*64},'guard':ref('guard'),'launcher':{'path':str(outerpath),'sha256':'c'*64},
       'issued_utc':when(10),'input_refs':{str(v7path):'a'*64,str(basepath):'b'*64,str(outerpath):'c'*64,
         '/fictional/old-source':'e'*64,'/fictional/new-source':'d'*64,'/fictional/python':'1'*64}}
 bound=types.SimpleNamespace(inputs={},finish=lambda:events.append('bound.finish'))
 result={'leaders':[leader(1000)],'required_absent_pids':[2000]}
 recipe={'python':{'which_path':'/fictional/python','resolved_path':'/fictional/python','sha256':'1'*64},
         'command_argv':base['command_argv']}
 class Snapshot:
  def __init__(self):self.files={}
  def json(self,p,h):
   events.append('snapshot.json');self.files[str(p)]=h
   return {str(v7path):plan,str(basepath):base,str(gatepath):gate}[str(p)]
  def file(self,p,h=None):events.append('snapshot.file');self.files[str(p)]=h or 'c'*64
  def bind(self,p):events.append('snapshot.bind');return P(p),P(p)
  def finish(self):events.append('snapshot.finish');return {'fictional_snapshot':True}
 def recover(*args):events.append('all-provenance');return result
 def memory():events.append('resource.memory');return {'effective_headroom_bytes':12*1024**3}
 def disks(p):events.append('resource.disk');return types.SimpleNamespace(free=5*1024**3)
 def scan(leaders):events.append('final.live.scan');return {'observations':[observation()]}
 frame={'bound':bound,'source_refs':{'guard':gate['guard'],'outer':gate['launcher']},
        'modules':{'recovery':{'validate':recover}}}
 scope={'v7_checked_frame':lambda *a:frame,'V7_PLAN':v7path,'V7_PLAN_SHA':'a'*64,'PLAN':basepath,'PLAN_SHA':'b'*64,
  'require':LEGACY['require'],'same_json':H['same'],'__file__':str(outerpath),'Path':P,
  'verify_recipe':lambda *a:recipe,'os':types.SimpleNamespace(environ={}),
  'shutil':types.SimpleNamespace(which=lambda *a,**k:'/fictional/python',disk_usage=disks),
  'sys':types.SimpleNamespace(executable='/fictional/python'),'predecessors':lambda *a:{'fictional_history':True},
  'canonical_gate_path':lambda *a:gatepath,'ROOT':P('/fictional/repo'),'BUILD':build,'LOG':log,'OUT':out,
  'fresh':lambda *a:events.append('destination.fresh'),'timestamp':H['utc'],'utc':lambda:when(11),
  'scan_groups':scan}
 runtime=types.SimpleNamespace(memory_sample=memory,DEFAULT_LOCK=P('/workspace/.proof-linux/proof.lock'))
 if change:change(scope,plan,gate,frame,runtime,result)
 closure_nodes=[n for n in ast.parse(SOURCES['outer_fragment']).body if isinstance(n,ast.FunctionDef)and n.name=='v9_validate_observed_input_closure' or isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id.startswith('V9_PYTHON_')for t in n.targets)]
 assert len(closure_nodes)==4
 exec(compile(ast.Module(body=closure_nodes,type_ignores=[]),'<exact V9 closure over fictional labels>','exec'),scope)
 node=next(n for n in ast.parse(SOURCES['outer_fragment']).body if isinstance(n,ast.FunctionDef) and n.name=='preflight_v7')
 exec(compile(ast.Module(body=[node],type_ignores=[]),'<exact V7 preflight over spies>','exec'),scope)
 output=scope['preflight_v7'](Snapshot(),runtime,str(gatepath),'2'*64)
 return events,output

def preflight_checks():
 events,result=preflight_fixture()
 yes('exact V7 preflight completes through fictional boundary',lambda:check(result[2]['proof_acceptance'] is False and result[2]['full_port_complete'] is False))
 yes('last callbacks finish then final live scan',lambda:check(events[-3:]==['bound.finish','snapshot.finish','final.live.scan']))
 yes('all provenance and resource checks precede final finish',lambda:check(events.index('all-provenance')<events.index('bound.finish') and max(i for i,e in enumerate(events) if e.startswith('resource.'))<events.index('bound.finish')))
 no('preflight refuses missing historical pin',lambda:preflight_fixture(lambda s,p,g,f,r,o:g['input_refs'].pop('/fictional/old-source')))
 no('preflight refuses missing new source pin',lambda:preflight_fixture(lambda s,p,g,f,r,o:g['input_refs'].pop('/fictional/new-source')))
 no('preflight refuses nonnull actual anchor',lambda:preflight_fixture(lambda s,p,g,f,r,o:p['actual_anchors'].update({'0':{}})))
 no('preflight refuses source execution authority',lambda:preflight_fixture(lambda s,p,g,f,r,o:p.update(execution_authorization=True)))
 no('preflight refuses insufficient memory',lambda:preflight_fixture(lambda s,p,g,f,r,o:setattr(r,'memory_sample',lambda:{'effective_headroom_bytes':10*1024**3})))
 no('preflight refuses bool memory',lambda:preflight_fixture(lambda s,p,g,f,r,o:setattr(r,'memory_sample',lambda:{'effective_headroom_bytes':True})))
 no('preflight refuses insufficient disk',lambda:preflight_fixture(lambda s,p,g,f,r,o:setattr(s['shutil'],'disk_usage',lambda p:types.SimpleNamespace(free=3*1024**3))))
 no('preflight refuses stale gate',lambda:preflight_fixture(lambda s,p,g,f,r,o:s.update(utc=lambda:when(131))))
 no('preflight refuses future gate',lambda:preflight_fixture(lambda s,p,g,f,r,o:s.update(utc=lambda:when(9))))
 no('preflight refuses changed lock',lambda:preflight_fixture(lambda s,p,g,f,r,o:setattr(r,'DEFAULT_LOCK',PurePosixPath('/other-lock'))))
 no('preflight refuses known control in final scan',lambda:preflight_fixture(lambda s,p,g,f,r,o:s.update(scan_groups=lambda leaders:{'observations':[observation(pid=2000)]})))
 no('preflight refuses changed snapshot at final finish',lambda:preflight_fixture(lambda s,p,g,f,r,o:setattr(f['bound'],'finish',lambda:(_ for _ in ()).throw(ValueError('fictional changed input')))))
 no('preflight propagates final raw scan refusal',lambda:preflight_fixture(lambda s,p,g,f,r,o:s.update(scan_groups=lambda leaders:(_ for _ in ()).throw(ValueError('fictional scan error')))))

def gate_fixture(change=None):
 f=bundle_fixture();i=f['inputs'];bundle=f['bundle']
 context=H['bundle_checks'](i,bundle,f['modules'],LEGACY,f['previous'])
 history={'schema':'persistent_string_promotion_post_disposition_history_v7','issuer':'root','recorded_utc':when(20),
  'root_disposition':bundle['root_disposition'],'all_jobs_since_disposition_listed':True,'all_command_receipts_listed':True,
  'jobs':[],'all_known_control_pids':context['pids'],**FALSE}
 hr=i.put('post-disposition-history',history)
 ar=i.put('final-gate-absence',absence(context['leaders'],context['pids'],21,22))
 baseline=ref('old124-absence')
 base={'recipe':{'sha256':'a'*64},'expected_request_sha256':'b'*64,'concrete_recipe':ref('frozen-concrete'),
       'command_argv':['fictional-frozen-producer'],'resource_contract':{'fictional':True},
       'predecessors':{'preservation2664':{'absence':baseline['path'],'pins':{baseline['path']:baseline['sha256']}}}}
 plan={'base_plan':ref('frozen-base-plan'),'destinations':{'fictional':'unchanged'}}
 gate={'schema':'persistent_string_promotion_root_recovery_one_shot_schedule_v7','issuer':'root','issued_utc':when(24),
  'one_shot':True,'serial_slot_assigned':True,'all_intervening_jobs_listed':True,'all_command_receipts_listed':True,
  'plan':ref('plan7'),'base_plan':plan['base_plan'],'guard':ref('guard7'),'launcher':ref('outer7'),
  'recipe_sha256':base['recipe']['sha256'],'expected_request_sha256':base['expected_request_sha256'],
  'concrete_recipe':base['concrete_recipe'],'command_argv':base['command_argv'],'resource_contract':base['resource_contract'],
  'destinations':plan['destinations'],'source_root_review':ref('source-root-review'),'source_peer_review':ref('source-peer-review'),
  'input_refs':{},'auditor_bundle':bundle,'post_disposition_history':hr,'fresh_root_absence':ar,
  'independent_boundary_review':ref('final-boundary-review'),**FALSE}
 boundary={'schema':'persistent_string_promotion_v7_independent_final_boundary_review_v1','reviewer':'fictional-final-peer',
  'recorded_utc':when(23),'scope':'complete_post_disposition_serial_boundary_only_not_compiler_or_proof_acceptance',
  'blocking_findings':[],'checked_files':dict(i.pins),'root_auditor_disposition':bundle['root_disposition'],
  'historical_baseline':baseline,'post_disposition_history':hr,'final_root_absence':ar,'compiler_launch_authorized':False,**FALSE}
 for key in ('actual_boundary_review_passed','all_jobs_since_disposition_listed','all_command_receipts_listed',
  'complete_leader_and_control_union_verified','raw_absence_reparsed','failed_generations_preserved_and_unusable'):boundary[key]=True
 i.at(gate['independent_boundary_review'],boundary);gate['input_refs']=dict(i.pins)
 i.all=lambda:f['events'].append('all-finite-inputs-spy')
 old_inputs,old_reviews=H['Inputs'],H['source_reviews']
 H['Inputs']=lambda snapshot,bound,pins,parser:i
 H['source_reviews']=lambda inputs:f['events'].append('fixed-source-review-spy')
 try:
  if change:change(gate,i)
  result=H['validate'](None,None,gate,ref('root-gate'),plan,base,f['previous'],LEGACY,f['modules'])
 finally:H['Inputs'],H['source_reviews']=old_inputs,old_reviews
 return result,f['events']

def gate_checks():
 result,events=gate_fixture()
 yes('complete fictional dedicated gate returns234leader16control boundary',lambda:check(len(result['leaders'])==234 and len(result['required_absent_pids'])==16))
 yes('complete gate preserves original transport gap and no acceptance',lambda:check(all(result[k] is False for k in ('original_tool_terminal_collected','original_parent_exit_reobserved','proof_acceptance','full_port_complete'))))
 yes('complete gate calls finite inventory and source-review boundary spies',lambda:check('all-finite-inputs-spy' in events and 'fixed-source-review-spy' in events))
 for key in ('one_shot','serial_slot_assigned','all_intervening_jobs_listed','all_command_receipts_listed'):
  no('gate requires literal true '+key,lambda key=key:gate_fixture(lambda g,i:g.update({key:1})))
 for key in ('proof_acceptance','full_port_complete'):
  no('gate refuses authority '+key,lambda key=key:gate_fixture(lambda g,i:g.update({key:True})))
 for key in ('base_plan','recipe_sha256','expected_request_sha256','concrete_recipe','command_argv','resource_contract','destinations'):
  no('gate refuses changed frozen input '+key,lambda key=key:gate_fixture(lambda g,i:g.update({key:None})))
 no('gate refuses ordinary schema in recovery validator',lambda:gate_fixture(lambda g,i:g.update(schema='persistent_string_promotion_root_one_shot_schedule_v2')))
 no('gate refuses extra compiler authority field',lambda:gate_fixture(lambda g,i:g.update(compiler_launch_authorized=True)))
 no('gate refuses missing complete job assertion',lambda:gate_fixture(lambda g,i:g.pop('all_intervening_jobs_listed')))
 no('gate refuses self-pinning hash cycle',lambda:gate_fixture(lambda g,i:i.pins.update({ref('root-gate')['path']:ref('root-gate')['sha256']})))

def run_integration():
 saved=barrier()
 try:bundle_checks();dispatch_checks();preflight_checks();gate_checks()
 finally:
  for obj,name,value in reversed(saved):setattr(obj,name,value)
 return {'schema':'persistent_string_promotion_v7_fictional_integration_checks_v1','source_only':True,
  'actual_guard_or_outer_run':False,'actual_full_post_validator_run':False,
  'routing_spies':['full post-validator','recovered historical context','finite input identity boundary','fixed source review boundary',
                    'preflight filesystem/environment/resource/process boundary'],
  'real_pure_predicates':['capture.check_binding','post.validate_collection','peer.validate_actual_peer',
    'peer.validate_capture_collection','guard.validate_absence','legacy raw process/leader/collection checks'],
  'fictional_checks':len(RESULTS),'all_passed':True,'source_pins':SOURCE_PINS,'checks':RESULTS,**FALSE}
if __name__=='__main__':print(json.dumps(run_integration(),sort_keys=True,indent=2))
