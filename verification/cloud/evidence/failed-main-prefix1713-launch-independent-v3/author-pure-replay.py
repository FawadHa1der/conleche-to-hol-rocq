"""Pure recipe/guard mutations and retained-metadata checks; no actual launch."""
import ast,copy,datetime,hashlib,json,math,re
from pathlib import Path
from types import SimpleNamespace
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence/failed-main-prefix1713-launch-source-v3';ROOT=C.parent.parent
PP=C/'failed-main-prefix1713-preparation-launch-candidate-v3.json';XP=C/'failed-main-prefix1713-execute-launch-candidate-v3.json'
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
p=read(PP);x=read(XP);oldp=read(C/'failed-main-prefix1713-preparation-launch-candidate-v2.json');oldx=read(C/'failed-main-prefix1713-execute-launch-candidate-v2.json');guard=Path(p['guard_program']['path']).read_text();cases=[]
def require(b,msg):
 if not b:raise ValueError(msg)
def same(a,b):return json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)
def equal(a,b,msg):require(same(a,b),msg)
def validate(p,x):
 B='/workspace/.proof-native/worker-count-decision-prefix1713-v3';producer=str(C/'rocq_failed_main_prefix_v4.py');auditor=str(C/'review_rocq_failed_main_prefix_v4.py');runner=str(C/'linux_job.py');h=p['source_pins']['rocq_failed_main_prefix_v4.py'];rh=oldp['outer_runner']['sha256'];g=p['guard_program'];python=oldp['python']['path']
 for q,schema in [(p,'failed_main_prefix1713_preparation_launch_candidate_v3'),(x,'failed_main_prefix1713_execute_launch_candidate_v3')]:
  require(q['schema']==schema and q['build']==B,'schema/build');equal(q['origin_spec'],oldp['origin_spec'],'original origin');equal(q['origin_input_schema_unchanged'],oldp['origin_input_schema_unchanged'],'origin schema')
  for flag in ('actual_execution','actual_preparation','actual_prefix_or_failed_build_read','actual_path_absence_or_alias_checks_performed','proof_lock_acquired','resource_sufficiency_claimed','certificate_exists','proof_acceptance','usable_as_origin','full_port_complete','launchable','failed_prefix_v2_is_an_origin','failed_prefix_v2_resumable'):require(q[flag] is False,'false '+flag)
  require(q['fresh_V4_generation_required'] is True and q['no_automatic_retry_or_resume'] is True,'fresh one-shot')
  require(q['new_request_sha256'] is None and q['new_preflight_sha256'] is None and q['new_request_schema']=='rocq_failed_main_prefix_request_v4','no invented anchors')
  for key in ('path','sha256','flags','required_optimization_level','current_executable_read'):equal(q['python'][key],oldp['python'][key],'python '+key)
  equal(q['guard_program'],g,'shared guard');require(g['sha256']==hashlib.sha256(guard.encode()).hexdigest(),'guard exact bytes')
  for name in ('rocq_failed_main_prefix_v4.py','rocq_failed_main_prefix_common_v4.py','review_rocq_failed_main_prefix_v4.py'):require(q['source_pins'][name]==sha(C/name),'V4 source pin')
  for name,value in oldp['source_pins'].items():require(q['source_pins'][name]==value,'historical source pin')
  for field,filename in [('root_source_clearance','failed-main-prefix-root-source-review-v4.json'),('independent_source_clearance','failed-main-prefix-independent-source-review-v4.json')]:equal(q[field],{'path':str(C/filename),'sha256':sha(C/filename)},field)
  equal(q['completed_auditor'],{'path':auditor,'sha256':sha(auditor),'required_before_any_certificate_disposition':True,'future_origin_consumer_authorized':False},'completed auditor')
  expectedenv={k:v.replace(oldp['build'],B) for k,v in oldx['expected_runtime_environment'].items()};equal(q['expected_runtime_environment'],expectedenv,'exact runtime mapping')
  gate=q['root_scheduling_gate'];require(gate['required'] is True and gate['issuer']=='root' and gate['one_shot_serial_slot_required'] is True,'root slot')
  for key in ('gate_path','gate_sha256','future_HOL_V6_session'):require(gate[key] is None,'future gate not fabricated')
  for key in ('canonical_gate_must_equal_lexical_path_inside_repository_evidence','all_intervening_jobs_and_command_receipts_must_be_listed','fresh_raw_absence_must_cover124_baseline_and_all_later_recorded_groups','no_readiness_inferred_from_source_clearance'):require(gate[key] is True,'root gate '+key)
  require(type(gate['latest_known_session_at_preparation']) is int and gate['latest_known_session_at_preparation']==2664 and gate['actual_root_wrapper_or_gate_created'] is False and gate['future_HOL_V6_terminal_known'] is False,'known boundary only')
 equal(p['outer_policy'],oldp['outer_policy'],'prepare resources');equal(x['dependency_policy'],oldx['dependency_policy'],'dependency resources');equal(x['kernel_policy'],oldx['kernel_policy'],'kernel resources')
 equal(x['maximum_measured_admission_requirement_bytes'],oldx['maximum_measured_admission_requirement_bytes'],'kernel headroom');equal(x['exact_roles'],oldx['exact_roles'],'three roles')
 for key in ('whole_recursive_kernel_modules','whole_recursive_kernel_targets'):equal(x[key],oldx[key],'complete1713 frontier')
 require(p['outer_evidence']=='/workspace/.proof-native/worker-count-decision-prefix1713-prepare-v3-evidence' and p['outer_log']=='/workspace/.proof-native/cloud-bootstrap/main-prefix1713-prepare-v3.log','fresh preparation destinations')
 require(x['outer_log']=='/workspace/.proof-native/cloud-bootstrap/main-prefix1713-execute-v3.log' and x['inner_evidence']==B+'/evidence','fresh execute destinations')
 for key in ('outer_shared_runner','outer_lock','command_argv','actual_runtime_environment_manifest_sha256'):require(x[key] is None,'no outer lock or invented execute')
 require(p['shared_lock']==oldp['shared_lock'],'shared lock')
 for name,value in oldp['expected_input_sha256_except_self'].items():require(p['expected_input_sha256_except_self'][name]==value,'original descriptor retained')
 equal(p['runner_input_paths'],sorted([*p['expected_input_sha256_except_self'],str(PP)]),'exact runner inputs+self')
 equal(p['runner_expected_output_paths'],[B+'/'+n for n in oldp['output_coverage']['outer_runner_hashes_exact_bounded_controls']],'bounded outputs');equal(p['output_coverage'],oldp['output_coverage'],'allcopy coverage')
 prepare=[python,'-I','-B','-c',guard,producer,h,'prepare','--origin-spec',oldp['origin_spec']['path'],'--origin-spec-sha256',oldp['origin_spec']['sha256'],'--build',B];equal(p['producer_command_argv'],prepare,'literal prepare')
 command=[python,'-I','-B','-c',guard,runner,rh,'--cwd',str(ROOT),'--evidence',p['outer_evidence'],'--timeout','1800','--rss-gib','2','--reserve-gib','7','--lock',oldp['shared_lock']]+[v for name in p['runner_input_paths'] for v in ('--input',name)]+[v for name in p['runner_expected_output_paths'] for v in ('--output',name)]+['--']+prepare;equal(p['command_argv'],command,'literal runner argv')
 equal(x['preparation_candidate'],{'path':str(PP),'sha256':sha(PP)},'prepare candidate pin')
 execute=[python,'-I','-B','-c',guard,producer,h,'execute','--build',B,'--request-sha256',{'requires':'actual_verified_request_sha256'},'--preflight-sha256',{'requires':'actual_verified_preflight_sha256'}];equal(x['command_argv_template'],execute,'execute template')
 audit=[python,'-I','-B','-c',guard,auditor,sha(auditor),'--result',B+'/failed-main-prefix-result.json','--result-sha256',{'requires':'actual_successful_result_sha256'},'--request-sha256',{'requires':'actual_verified_request_sha256'},'--preflight-sha256',{'requires':'actual_verified_preflight_sha256'}];equal(x['completed_auditor_argv_template'],audit,'auditor template')
 return True

def good(name,fn):fn();cases.append({'case':name,'accepted':True})
def bad(name,fn):
 try:fn()
 except (ValueError,KeyError,TypeError,RuntimeError):cases.append({'case':name,'rejected':True});return
 raise AssertionError('counterexample accepted: '+name)
good('exact-literal-recipes',lambda:validate(p,x))
def mutate(which,keys,value):
 pp,xx=copy.deepcopy(p),copy.deepcopy(x);target=pp if which=='prepare' else xx
 for key in keys[:-1]:target=target[key]
 target[keys[-1]]=value;return lambda:validate(pp,xx)
for which in ('prepare','execute'):
 for key in ('actual_execution','actual_preparation','actual_prefix_or_failed_build_read','actual_path_absence_or_alias_checks_performed','proof_lock_acquired','resource_sufficiency_claimed','certificate_exists','proof_acceptance','usable_as_origin','full_port_complete','launchable','failed_prefix_v2_is_an_origin','failed_prefix_v2_resumable'):bad(which+'-'+key,mutate(which,[key],True))
 for key,value in [('build',oldp['build']),('new_request_sha256','0'*64),('new_preflight_sha256','0'*64),('new_request_schema','rocq_failed_main_prefix_request_v3'),('fresh_V4_generation_required',False),('no_automatic_retry_or_resume',False)]:bad(which+'-'+key,mutate(which,[key],value))
 for key,value in [('required',False),('issuer','child'),('one_shot_serial_slot_required',False),('gate_path','/tmp/invented'),('gate_sha256','0'*64),('canonical_gate_must_equal_lexical_path_inside_repository_evidence',False),('all_intervening_jobs_and_command_receipts_must_be_listed',False),('fresh_raw_absence_must_cover124_baseline_and_all_later_recorded_groups',False),('latest_known_session_at_preparation',True),('future_HOL_V6_terminal_known',True),('actual_root_wrapper_or_gate_created',True)]:bad(which+'-gate-'+key,mutate(which,['root_scheduling_gate',key],value))
 for key in ('path','sha256'):bad(which+'-origin-'+key,mutate(which,['origin_spec',key],'other'))
 bad(which+'-python-flags',mutate(which,['python','flags'],['-B']));bad(which+'-runtime-home',mutate(which,['expected_runtime_environment','HOME'],oldp['build']+'/runtime-home'))
 bad(which+'-source',mutate(which,['source_pins','rocq_failed_main_prefix_v4.py'],'0'*64))
for which,key in [('prepare','outer_policy'),('execute','dependency_policy'),('execute','kernel_policy')]:
 for field in ('rss_cap_bytes','reserve_bytes','timeout_seconds'):bad(which+'-resource-'+field,mutate(which,[key,field],0))
for which,key,value in [('prepare','runner_input_paths',[]),('prepare','runner_expected_output_paths',[]),('prepare','producer_command_argv',[]),('prepare','command_argv',[]),('prepare','shared_lock','/tmp/lock'),('prepare','outer_evidence',oldp['outer_evidence']),('execute','command_argv',[]),('execute','command_argv_template',[]),('execute','completed_auditor_argv_template',[]),('execute','outer_lock','/tmp/lock'),('execute','exact_roles',['recursive_kernel']),('execute','whole_recursive_kernel_modules',1712),('execute','whole_recursive_kernel_targets',[]),('execute','outer_log',oldx['outer_log'])]:bad(which+'-'+key,mutate(which,[key],value))

# Run only the guard AST against explicit fake Python/source/path modules.
gtree=ast.parse(guard);gnodes=[n for n in gtree.body if not isinstance(n,(ast.Import,ast.ImportFrom))]
allowed=next(n.value for n in gtree.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='allowed');allowed=ast.literal_eval(allowed)
def guard_case(env=None,flags=None,script=None,digest=None,alias=False,python_bad=False):
 selected=str(C/'rocq_failed_main_prefix_v4.py') if script is None else script;expected=allowed.get(selected,'bad') if digest is None else digest;calls=[]
 flags=SimpleNamespace(isolated=1,ignore_environment=1,no_user_site=1,optimize=0) if flags is None else flags
 sys=SimpleNamespace(flags=flags,dont_write_bytecode=True,executable=oldp['python']['path'],argv=['guard',selected,expected,'prepare'],path=[])
 class FakePath:
  def __init__(self,v):self.v=str(v)
  def resolve(self,strict=True):return FakePath('/alias' if alias and self.v==selected else self.v)
  def read_bytes(self):return self.v.encode()
  @property
  def parent(self):return FakePath(str(Path(self.v).parent))
  def __str__(self):return self.v
  def __eq__(self,other):return isinstance(other,FakePath) and self.v==other.v
 class FakeHash:
  def __init__(self,b):self.path=b.decode()
  def hexdigest(self):return ('bad' if python_bad else oldp['python']['sha256']) if self.path==oldp['python']['path'] else allowed.get(self.path,'bad')
 ns={'sys':sys,'os':SimpleNamespace(environ={} if env is None else env),'hashlib':SimpleNamespace(sha256=FakeHash),'runpy':SimpleNamespace(run_path=lambda *a,**k:calls.append((a,k))),'Path':FakePath}
 exec(compile(ast.Module(body=gnodes,type_ignores=[]),'<fake-guard-only>','exec'),ns);require(len(calls)==1,'fake guard did not dispatch once')
for script in allowed:good('fake-guard-allowed-'+Path(script).name,lambda script=script:guard_case(script=script))
for key in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES','LD_PRELOAD','DYLD_LIBRARY_PATH'):bad('fake-guard-override-'+key,lambda key=key:guard_case(env={key:'active'}))
for key in ('isolated','ignore_environment','no_user_site','optimize'):
 flags={'isolated':1,'ignore_environment':1,'no_user_site':1,'optimize':0};flags[key]=1 if key=='optimize' else 0;bad('fake-guard-flag-'+key,lambda flags=flags:guard_case(flags=SimpleNamespace(**flags)))
for name,kw in [('alias',{'alias':True}),('python-bytes',{'python_bad':True}),('script-not-allowed',{'script':'/tmp/fake.py'}),('script-hash',{'digest':'0'*64})]:bad('fake-guard-'+name,lambda kw=kw:guard_case(**kw))

# Strict retained raw observations via the reviewed V5 parser, AST only.
source=C/'evidence/launch-persistent-string-promotion-actual-v5.py';require(sha(source)=='6dadae1dd26d72cb6623a165022bfd82c71c32dbffecfcd60f1d5af88b5241ec','parser source')
selected={'require','integer','timestamp','parse_proc_stat','validate_leader','validate_absence'};nodes=[n for n in ast.parse(source.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in selected]
snap=C/'hol_remaining100_snapshot_v2.py';require(sha(snap)=='33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa','strict JSON source');nodes.extend(n for n in ast.parse(snap.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in ('same_json','strict_json_loads'))
ns={'re':re,'json':json,'math':math,'datetime':datetime};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure-retained-parser>','exec'),ns)
boundary=p['scheduling_predecessor'];rows={name:read(d['path']) for name,d in boundary['controls'].items() if name.endswith('.json')}
for d in boundary['controls'].values():require(sha(d['path'])==d['sha256'],'known repository control bytes')
def check_boundary(rows):
 c=rows['outer-session-collection.json'];o=rows['outer-outcome.json'];t=rows['root-terminal-observation.json'];a=rows['post-terminal-group-absence.json'];r=rows['raw-preservation-attempt/receipt.json'];q=rows['raw-preservation-attempt/request.json']
 require(c['schema']=='promotion_generation3_preservation_outer_session_collection_v1' and o['schema']=='promotion_generation3_preservation_outer_outcome_v1','known schemas');require(c['tool']=='write_stdin','explicit collection')
 for value in (c['session_id'],c['arguments']['session_id'],t['session_id']):require(type(value)is int and value==2664,'session2664')
 for value in (c['tool_result']['exit_code'],o['outer_exit_code'],t['outer_exit_code'],r['exit_code']):require(type(value)is int and value==0,'terminal exit0')
 require(ns['same_json'](ns['strict_json_loads'](c['tool_result']['output']),o),'exact terminal output')
 require(r['status']==o['runner_status']=='command_passed_not_proof_accepted' and r['failure'] is None,'preserver terminal')
 identity={'path':str(Path(o['attempt'])/'receipt.json'),'sha256':boundary['controls']['raw-preservation-attempt/receipt.json']['sha256']};equal(t['receipt'],identity,'root receipt');equal(a['receipt'],identity,'absence receipt');require(o['receipt_sha256']==identity['sha256'],'outcome receipt')
 equal(r['command'],o['command_argv'],'actual command');equal(a['leader'],r['leader'],'actual leader');equal(r['leader'],boundary['last_leader'],'pinned leader')
 for key in ('command','cwd','inputs','expected_outputs','executable','runner_sha256','policy','started_utc','proof_acceptance','full_port_complete'):equal(q[key],r[key],'request receipt '+key)
 require(q['status']=='not_started' and q['exit_code']is None and q['failure']is None,'initial request')
 for name,digest in r['evidence_files'].items():require(boundary['controls']['raw-preservation-attempt/'+name]['sha256']==digest,'raw receipt evidence')
 require(type(a['leaders'])is list and len(a['leaders'])==124 and len({v['pid'] for v in a['leaders']})==124,'124 distinct groups');require(r['leader']in a['leaders'],'latest group included')
 ns['validate_absence'](a,a['leaders'],boundary['raw_observation_count']);equal(a['groups'],sorted(v['pgrp'] for v in a['leaders']),'exactgroups')
 require(a['launcher_pid_absent']is True and all(v['pid']!=a['launcher_pid'] for v in a['observations']),'launcher absent')
 times=[r['finished_utc'],o['finished_utc'],c['recorded_utc'],a['started_utc'],a['finished_utc'],t['recorded_utc']];times=[ns['timestamp'](v) for v in times];require(times==sorted(times),'chronology')
 require(t['whole_generation_preservation_verified']is True and t['usable_as_origin']is False,'preservation only')
 for row in (c,o,t,a,r,q):require(row['proof_acceptance']is False and row['full_port_complete']is False,'no acceptance')
good('known2664-124groups-189rawrows',lambda:check_boundary(rows))
for name,path,keys,value in [('wrong-session','outer-session-collection.json',['session_id'],True),('pending','outer-session-collection.json',['tool_result','exit_code'],None),('not-collected','outer-session-collection.json',['tool'],'exec_command'),('invented-terminal','outer-session-collection.json',['tool_result','output'],'{}'),('claim-proof','root-terminal-observation.json',['proof_acceptance'],True),('usable-origin','root-terminal-observation.json',['usable_as_origin'],True),('missing-group','post-terminal-group-absence.json',['leaders'],rows['post-terminal-group-absence.json']['leaders'][:-1]),('raw-truncated','post-terminal-group-absence.json',['observations'],rows['post-terminal-group-absence.json']['observations'][:-1]),('raw-mismatch','post-terminal-group-absence.json',['observations',0,'pgrp'],rows['post-terminal-group-absence.json']['observations'][0]['pgrp']+1),('raw-malformed','post-terminal-group-absence.json',['observations',0,'raw_stat'],'bad'),('process-disappeared','post-terminal-group-absence.json',['disappeared'],[1]),('launcher-present','post-terminal-group-absence.json',['launcher_pid_absent'],False),('wrong-receipt','post-terminal-group-absence.json',['receipt','sha256'],'0'*64),('wrong-resource-link','raw-preservation-attempt/request.json',['policy','rss_cap_bytes'],0)]:
 rr=copy.deepcopy(rows);target=rr[path]
 for key in keys[:-1]:target=target[key]
 target[keys[-1]]=value;bad('known-boundary-'+name,lambda rr=rr:check_boundary(rr))
record={'schema':'prefix1713_v3_recipe_pure_tests_v1','positive':sum(v.get('accepted',False) for v in cases),'negative':sum(v.get('rejected',False) for v in cases),'cases':cases,'preparation_sha256':sha(PP),'execute_sha256':sha(XP),'guard_sha256':sha(p['guard_program']['path']),'harness_sha256':sha(__file__),'actual_launcher_or_guard_execution':False,'actual_prefix_or_toolchain_or_archive_read':False,'actual_process_or_resource_read':False,'actual_proof_execution':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
with Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/failed-main-prefix1713-launch-independent-v3/author-pure-replay.json').open('x')as out:json.dump(record,out,indent=2,sort_keys=True);out.write('\n')
print(json.dumps({k:record[k] for k in ('positive','negative','preparation_sha256','execute_sha256','guard_sha256')},sort_keys=True))
