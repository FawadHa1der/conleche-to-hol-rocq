"""Frozen V2 regression suite, with all proof/native access and jobs forbidden."""
import hashlib,json,os,sys,unittest
from pathlib import Path
from unittest.mock import patch
ROOT=Path(__file__).resolve().parents[4];C=ROOT/'verification/cloud';HERE=Path(__file__).parent
sys.path.insert(0,str(C))
def deny(event,args):
 if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn'):raise AssertionError('process forbidden')
 if event in ('open','os.scandir','os.listdir')and args and isinstance(args[0],(str,bytes,os.PathLike))and '/workspace/.proof-native'in os.fsdecode(args[0]):raise AssertionError('actual proof/native/prefix access forbidden')
sys.addaudithook(deny)
from hol_remaining100_snapshot_v2 import strict_json_loads
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
freeze=strict_json_loads((HERE/'freeze.json').read_bytes())
peer=strict_json_loads((C/'evidence/hol-remaining100-independent-source-v1/manifest.json').read_bytes())
pins={**freeze['pins'],**freeze['unchanged_reused_sources'],**freeze['preserved_v1'],**peer['files']}
for name,digest in pins.items():assert sha(ROOT/name)==digest,(name,'before')
with patch('fcntl.flock',side_effect=AssertionError('proof lock forbidden')):
 suite=unittest.defaultTestLoader.loadTestsFromName('test_hol_remaining100_v2')
 result=unittest.TextTestRunner(verbosity=2).run(suite)
for name,digest in pins.items():assert sha(ROOT/name)==digest,(name,'after')
record={'schema':'hol_remaining100_isolated_tests_v2','candidate_freeze_sha256':sha(HERE/'freeze.json'),
 'tests':result.testsRun,'failures':len(result.failures),'errors':len(result.errors),'all_bound_paths_unchanged':len(pins),
 'peer_preserved_file_count':len(peer['files']),'strict_primitives_metadata_and_sample_json_tested':True,
 'original_six_primary_plus_five_additional_attack_shapes_covered':True,'full_completed_malformed_fixtures_rejected':True,
 'actual_proof_native_prefix_access_forbidden':True,'process_and_lock_calls_forbidden':True,
 'proof_acceptance':False,'full_port_complete':False}
with (HERE/'tests.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
raise SystemExit(not result.wasSuccessful())
