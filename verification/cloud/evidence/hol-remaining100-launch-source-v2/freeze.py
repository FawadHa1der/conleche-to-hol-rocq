"""Freeze conditional outer-launch source; do not perform its preflight."""
import hashlib,json,os,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[4];C=ROOT/'verification/cloud';HERE=Path(__file__).parent
sys.path.insert(0,str(C))
def deny(event,args):
 if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn'):raise AssertionError('process forbidden')
 if event in ('open','os.scandir','os.listdir')and args and isinstance(args[0],(str,bytes,os.PathLike))and ('/workspace/.proof-native'in os.fsdecode(args[0])or os.fsdecode(args[0]).startswith(('/proc','/sys/'))):raise AssertionError('actual preflight/proof/native read forbidden')
sys.addaudithook(deny)
from hol_remaining100_snapshot_v2 import strict_json_loads
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
review_path=C/'hol-remaining100-root-source-review-v2.json';assert sha(review_path)=='5e7da58cf72debb4b3f3a8df56eba8356271c8c0da09e413b09fd3315e88ba07'
review=strict_json_loads(review_path.read_bytes())
for name,digest in review['checked_inputs'].items():assert sha(Path(name))==digest
plan_path=C/'remaining100-root-outer-launch-plan-v2.json';plan=strict_json_loads(plan_path.read_bytes())
for name,digest in plan['source_pins'].items():assert sha(Path(name))==digest
producer=strict_json_loads((C/'remaining100-linux-plan-v2.json').read_bytes());assert plan['argv']==producer['launch_argv']
tests=strict_json_loads((HERE/'tests-final.json').read_bytes());assert tests['tests']==26 and tests['failures']==tests['errors']==0
names=[C/'remaining100-root-outer-launch-plan-v2.json',C/'evidence/launch-hol-remaining100-actual-v2.py',C/'HOL_REMAINING100_OUTER_LAUNCH_V2.md']
files=['prepare-plan.py','preparation.json','pre-freeze-launcher.py','test-launcher-first22.py','tests.json','tests.log','test-launcher.py','tests-final.json','tests-final.log','freeze.py']
record={'schema':'hol_remaining100_conditional_outer_source_freeze_v2','status':'frozen_source_candidate_pending_independent_and_root_outer_review',
 'source_pins':{str(p.relative_to(ROOT)):sha(p)for p in names},'evidence_pins':{str((HERE/n).relative_to(ROOT)):sha(HERE/n)for n in files},
 'root_source_review_sha256':sha(review_path),'root_reference_count_rehashed':len(review['checked_inputs']),
 'producer_argv_unchanged':True,'source_tests':26,'failures':0,'errors':0,'actual_preflight_or_producer_executed':False,
 'launcher_main_tested_only_with_temporary_destinations_and_stubbed_preflight_producer':True,
 'actual_prefix_build_native_proc_or_memory_read':False,'proof_lock_acquired':False,
 'queued694_actual_session_or_receipt_invented':False,'ready':False,'authorized':False,'proof_acceptance':False,'full_port_complete':False}
with (HERE/'freeze.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'plan_sha256':sha(names[0]),'launcher_sha256':sha(names[1]),'freeze_sha256':sha(HERE/'freeze.json'),'tests_sha256':sha(HERE/'tests-final.json')}))
