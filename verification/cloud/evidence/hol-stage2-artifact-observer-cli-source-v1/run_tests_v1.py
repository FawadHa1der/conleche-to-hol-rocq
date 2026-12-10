"""Finite fictional source tests; preserve complete runner output."""
from pathlib import Path
import hashlib
import io
import json
import runpy
import sys
import unittest

H=Path(__file__).resolve().parent
N=runpy.run_path(str(H/'test_cli_v1.py'))
suite=N['inherited_suite']()
inherited=suite.countTestCases()
for name in('CLIIngress','ActivationFixture','OwnedCatalogIngress'):suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(N[name]))
stream=io.StringIO();result=unittest.TextTestRunner(stream=stream,verbosity=2).run(suite)
record={'schema':'hol_stage2_artifact_observer_cli_source_tests_v1','source_sha256':hashlib.sha256((H.parents[1]/'hol_stage2_artifact_observer_cli_v1.py').read_bytes()).hexdigest(),
 'tests':result.testsRun,'inherited_tests_on_successor':inherited,'new_tests':result.testsRun-inherited,
 'failures':len(result.failures),'errors':len(result.errors),'all_passed':result.wasSuccessful(),'output':stream.getvalue(),
 'actual_production_observation':False,'actual_cli_subprocess':False,'proof_acceptance':False,'full_port_complete':False}
suffix=sys.argv[1];assert suffix.isalnum()
with(H/('test-results-'+suffix+'.json')).open('x')as output:json.dump(record,output,sort_keys=True,indent=2);output.write('\n')
print(json.dumps({k:record[k]for k in('tests','inherited_tests_on_successor','new_tests','failures','errors','all_passed','source_sha256')}))
if not result.wasSuccessful():raise SystemExit(1)
