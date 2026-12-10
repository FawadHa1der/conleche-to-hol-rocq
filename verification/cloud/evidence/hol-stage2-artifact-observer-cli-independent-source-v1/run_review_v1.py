"""Reproduce author tests and run independent fixtures without changing inputs."""
from pathlib import Path
import hashlib
import io
import json
import runpy
import sys
import unittest

HERE=Path(__file__).resolve().parent
AUTHOR=HERE.parent/'hol-stage2-artifact-observer-cli-source-v1'
suffix=sys.argv[1];assert suffix.isalnum()
author=runpy.run_path(str(AUTHOR/'test_cli_v1.py'))
suite=author['inherited_suite']()
for name in('CLIIngress','ActivationFixture','OwnedCatalogIngress'):suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(author[name]))
ind=runpy.run_path(str(HERE/'test_cli_independent_v1.py'))
independent=unittest.TestSuite()
for name in('ContractReview','IngressReview','ActivationReview','OwnedIngressReview'):independent.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(ind[name]))
records=[]
for scope,cases in(('author_reproduction',suite),('independent',independent)):
    stream=io.StringIO();result=unittest.TextTestRunner(stream=stream,verbosity=2).run(cases)
    records.append({'scope':scope,'tests':result.testsRun,'failures':len(result.failures),'errors':len(result.errors),'output':stream.getvalue()})
record={'schema':'hol_stage2_artifact_observer_cli_independent_tests_v1','source_sha256':hashlib.sha256((HERE.parents[1]/'hol_stage2_artifact_observer_cli_v1.py').read_bytes()).hexdigest(),
 'results':records,'all_passed':all(r['errors']==r['failures']==0 for r in records),'actual_cli_or_production_entry':False,'actual_artifact_process_resource_map_lock_access':False,
 'ready':False,'execution_authorized':False,'activation_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with(HERE/('test-results-'+suffix+'.json')).open('x')as stream:json.dump(record,stream,sort_keys=True,indent=2);stream.write('\n')
print(json.dumps({'all_passed':record['all_passed'],'results':[{k:r[k]for k in('scope','tests','errors','failures')}for r in records]}))
if not record['all_passed']:raise SystemExit(1)
