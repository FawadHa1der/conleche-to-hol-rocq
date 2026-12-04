"""Conditional launch-plan preparation: repository source/metadata only."""
import hashlib,json,os,re,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[4];C=ROOT/'verification/cloud';HERE=Path(__file__).parent
sys.path.insert(0,str(C))
def deny(event,args):
 if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn'):raise AssertionError('process forbidden')
 if event in ('open','os.scandir','os.listdir')and args and isinstance(args[0],(str,bytes,os.PathLike))and ('/workspace/.proof-native'in os.fsdecode(args[0])or os.fsdecode(args[0]).startswith(('/proc','/sys/'))):raise AssertionError('actual preflight/proof/native read forbidden')
sys.addaudithook(deny)
from hol_remaining100_snapshot_v2 import strict_json_loads
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def read(name,expected=None):
 p=C/name
 if expected:assert sha(p)==expected
 return strict_json_loads(p.read_bytes())
rootreview=read('hol-remaining100-root-source-review-v2.json','5e7da58cf72debb4b3f3a8df56eba8356271c8c0da09e413b09fd3315e88ba07')
for path,digest in rootreview['checked_inputs'].items():assert str(Path(path)).startswith(str(ROOT)+'/')and sha(Path(path))==digest
producer=read('remaining100-linux-plan-v2.json','d0d6e83a47c761ca4a45a6f505fdf665643a3870c4a0b1a56f47788dafe3ffd1')
native=read('native-conagua-root-serial-launch-plan-v1.json','5492e6f44d18e0959b1e969515677b8c9526f3818d791945b12d966fee660de1')
promotion=read('persistent-string-promotion-root-launch-plan-v1.json','0c8f25805c19558ac873ee9de709cdd7a3d2b8e66b01dd29483f1a6f9f79efdd')
selection=read('persistent-string-promotion-root-launcher-selection-v2.json','def4e09bc41b60903dab611674d48dba2832f5d58e6fe7faa242a6d8e1bd0994')
native_argv=native['command_argv'];worker=native_argv[native_argv.index('--')+1:]
build=promotion['expected_request']['build']
assert hashlib.sha256((json.dumps(promotion['expected_request'],indent=2,sort_keys=True)+'\n').encode()).hexdigest()==promotion['expected_request_sha256']
source_names=['hol-remaining100-root-source-review-v2.json','hol-remaining100-independent-source-review-v2.json','remaining100-linux-plan-v2.json',
 'rebuild_hol_remaining100_v2.py','review_hol_remaining100_v2.py','hol_remaining100_contract_v1.py','hol_remaining100_snapshot_v2.py','hol_remaining100_evidence_v2.py',
 'linux_job.py','remaining100-contract-v1.json','evidence/hol-remaining100-source-v1/interpreter-chain.json',
 'native-conagua-root-serial-launch-plan-v1.json','evidence/launch-native-conagua-default-actual-v1.py',
 'persistent-string-promotion-root-launch-plan-v1.json','persistent-string-promotion-root-launcher-selection-v2.json',
 'persistent-string-promotion-root-launcher-independent-review-v2.json','persistent-string-promotion-root-launch-review-v1.json',
 'evidence/launch-persistent-string-promotion-actual-v2.py','rocq_extend_partial_v3.py']
pins={str(C/name):sha(C/name)for name in source_names}
assert pins[str(ROOT/selection['selected_launcher']['path'])]==selection['selected_launcher']['sha256']
policy={'timeout_seconds':float(native_argv[native_argv.index('--timeout')+1]),'rss_cap_bytes':int(float(native_argv[native_argv.index('--rss-gib')+1])*2**30),
 'reserve_bytes':int(float(native_argv[native_argv.index('--reserve-gib')+1])*2**30),'sampling_seconds':0.1,
 'admission':'headroom >= RSS cap + reserve','live':'headroom >= reserve; summed process-group RSS <= cap','warning':'sampling is not an allocation reservation or hard cgroup limit'}
plan={'schema':'hol_remaining100_conditional_outer_launch_plan_v2','status':'source_only_conditional_candidate_requires_outer_source_review_and_separate_root_scheduling',
 'ready':False,'authorized':False,'actual_job_started':False,'actual_preflight_observed':False,'proof_acceptance':False,'full_port_complete':False,
 'root_review':{'path':str(C/'hol-remaining100-root-source-review-v2.json'),'sha256':sha(C/'hol-remaining100-root-source-review-v2.json')},
 'source_pins':pins,'producer_plan_sha256':sha(C/'remaining100-linux-plan-v2.json'),'argv':producer['launch_argv'],'cwd':str(ROOT),
 'launcher':'verification/cloud/evidence/launch-hol-remaining100-actual-v2.py','launcher_argv':['python3','-B','verification/cloud/evidence/launch-hol-remaining100-actual-v2.py'],
 'build_dir':producer['build_dir'],'evidence_dir':producer['evidence_dir'],'outer_evidence_dir':str(C/'evidence/hol-remaining100-actual-launch-v2'),
 'outer_log':'/workspace/.proof-native/cloud-bootstrap/hol-remaining100-v2.log','python':promotion['python'],
 'interpreter_observation_sha256':sha(C/'evidence/hol-remaining100-source-v1/interpreter-chain.json'),
 'resource_policy':{**producer['resource_policy'],'minimum_admission_headroom_bytes':8*2**30,'minimum_free_disk_bytes':4*2**30,
     'disk_observation_roots':[str(ROOT),'/workspace/.proof-native'],'shared_runner_lock':'/workspace/.proof-linux/proof.lock','automatic_retry':False},
 'predecessors':{
  'native':{'planned_launcher':str(C/'evidence/launch-native-conagua-default-actual-v1.py'),'planned_launcher_sha256':pins[str(C/'evidence/launch-native-conagua-default-actual-v1.py')],
   'collection_path':str(C/'evidence/native-conagua-default-actual-launch-v1/outer-session-collection.json'),'collection_schema':'native_conagua_default_actual_outer_session_collection_v1',
   'outcome_path':str(C/'evidence/native-conagua-default-actual-launch-v1/outer-outcome.json'),'outcome_schema':'native_conagua_default_actual_outer_outcome_v1',
   'outer_log':'/workspace/.proof-native/cloud-bootstrap/native-conagua-default-v1.log','expected_session_id':2970,'argv':native_argv,'worker_argv':worker,
   'receipt_path':'/workspace/.proof-native/native-core-jobs-v1/conagua/20261204T062720-214457ab7b844ec0a7f93e59cbbafd99/receipt.json',
   'actual_terminal_receipt_sha256':None,'actual_terminal_collection_sha256':None,'runner_policy':policy,'command_inputs_sha256':native['command_inputs_sha256']},
  'promotion694':{'planned_launcher':str(ROOT/selection['selected_launcher']['path']),'planned_launcher_sha256':selection['selected_launcher']['sha256'],
   'collection_path':str(C/'evidence/persistent-string-promotion-actual-launch-v1/outer-session-collection.json'),'collection_schema':'persistent_string_promotion_actual_outer_session_collection_v1',
   'outcome_path':str(C/'evidence/persistent-string-promotion-actual-launch-v1/outer-outcome.json'),'outcome_schema':'persistent_string_promotion_actual_outer_outcome_v1',
   'outer_log':'/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v1.log','expected_session_id':None,'argv':promotion['command_argv'],
   'build':build,'request_path':build+'/request.json','expected_request':promotion['expected_request'],'expected_request_sha256':promotion['expected_request_sha256'],
   'result_path':build+'/partial-extension-result.json','driver_sha256':promotion['driver_sha256'],
   'kernel_argv':[promotion['expected_request']['prefix']+'/bin/coqchk','-silent','-o','-R','.','ConLeche']+['ConLeche.'+n for n in promotion['targets']],
   'actual_kernel_receipt_sha256':None,'actual_terminal_collection_sha256':None}},
 'collection_contract':{'required_top_fields':['schema','recorded_utc','session_id','tool_result','proof_acceptance','full_port_complete'],
   'tool_result_requires':['exit_code','chunk_id','output','wall_time_seconds'],'incidental_tool_result_fields_allowed':True,
   'actual_collection_required':True,'stdout_must_parse_as_exact_persisted_outcome':True,'no_exit_inference_from_log_or_outcome_alone':True},
 'failure_policy':'Never overwrite/retry. Preserve launch-start, preflight if reached, launch-failure if raised, producer log/build/attempts and actual terminal outcome; root separately collects outer tool completion.',
 'scope':'Queue/resource admission only. No predecessor or new proof acceptance, no registry446/stage2/full-port claim.'}
p=C/'remaining100-root-outer-launch-plan-v2.json'
with p.open('x')as f:json.dump(plan,f,indent=2,sort_keys=True);f.write('\n')
digest=sha(p);script=C/'evidence/launch-hol-remaining100-actual-v2.py';text=script.read_text();assert text.count("PLAN_SHA = 'TO_BE_FROZEN'")==1
script.write_text(text.replace("PLAN_SHA = 'TO_BE_FROZEN'","PLAN_SHA = '"+digest+"'"))
with (HERE/'preparation.json').open('x')as f:json.dump({'schema':'hol_remaining100_outer_plan_preparation_v2','root_refs_rehashed':len(rootreview['checked_inputs']),
 'plan_sha256':digest,'script_sha256':sha(script),'actual_preflight_or_producer_executed':False,'actual_native_prefix_build_or_proc_read':False,'proof_lock_acquired':False,'full_port_complete':False},f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'plan_sha256':digest,'script_sha256':sha(script)}))
