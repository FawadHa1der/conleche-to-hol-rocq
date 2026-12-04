"""Frozen-candidate tests; prohibit actual proof/native paths, processes, locks."""
import hashlib,json,sys,unittest
from pathlib import Path
from unittest.mock import patch
ROOT=Path(__file__).resolve().parents[4];C=ROOT/'verification/cloud';HERE=Path(__file__).parent
sys.path.insert(0,str(C));freeze=json.loads((HERE/'freeze.json').read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for name,digest in freeze['pins'].items():assert sha(ROOT/name)==digest,(name,'before')
def deny(event,args):
 if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn'):raise AssertionError('actual process forbidden')
 if event=='open' and isinstance(args[0],(str,bytes)) and '/workspace/.proof-native' in str(args[0]):raise AssertionError('actual proof/native input forbidden')
sys.addaudithook(deny)
with patch('fcntl.flock',side_effect=AssertionError('proof lock forbidden')):
 suite=unittest.defaultTestLoader.loadTestsFromName('test_hol_remaining100_v1')
 result=unittest.TextTestRunner(verbosity=2).run(suite)
for name,digest in freeze['pins'].items():assert sha(ROOT/name)==digest,(name,'after')
record={'schema':'hol_remaining100_isolated_tests_v1','candidate_freeze_sha256':sha(HERE/'freeze.json'),'tests':result.testsRun,'failures':len(result.failures),'errors':len(result.errors),
 'frozen_paths_unchanged':len(freeze['pins']),'actual_proof_native_paths_forbidden':True,'process_and_lock_calls_forbidden':True,
 'actual_remaining100_evidence_read':False,'proof_acceptance':False,'full_port_complete':False}
with (HERE/'isolated-tests.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
raise SystemExit(not result.wasSuccessful())
