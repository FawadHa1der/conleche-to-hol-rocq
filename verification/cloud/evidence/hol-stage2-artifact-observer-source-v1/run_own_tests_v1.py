"""Run two separately scoped source fixture suites; no real artifact observer."""
from pathlib import Path
import hashlib
import io
import json
import runpy
import unittest

HERE=Path(__file__).resolve().parent
CLOUD=HERE.parents[1]

def main():
    results=[]
    for name,scope in (
        ('test_artifact_observer_v1.py','in-memory filesystem; actual _OS excluded from executed AST'),
        ('test_artifact_observer_owned_files_v1.py','actual _OS methods under guard on exclusively owned disposable synthetic files; only / and /tmp ancestor identities outside fixture')):
        namespace=runpy.run_path(str(HERE/name));suite=unittest.TestSuite()
        for value in namespace.values():
            if isinstance(value,type)and issubclass(value,unittest.TestCase):suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(value))
        stream=io.StringIO();result=unittest.TextTestRunner(stream=stream,verbosity=1).run(suite)
        results.append({'source':name,'source_sha256':hashlib.sha256((HERE/name).read_bytes()).hexdigest(),'scope':scope,
                        'tests':result.testsRun,'failures':len(result.failures),'errors':len(result.errors),'output':stream.getvalue()})
    record={'schema':'hol_stage2_artifact_observer_own_tests_v1','source_sha256':hashlib.sha256((CLOUD/'hol_stage2_artifact_observer_v1.py').read_bytes()).hexdigest(),
            'suites':results,'tests':sum(r['tests']for r in results),'all_passed':all(not r['errors']and not r['failures']for r in results),
            'independent_review':None,'unguarded_production_entry_invoked':False,'cli_invoked':False,
            'actual_artifact_observation':False,'actual_toolchain_process_resource_map_lock_read':False,
            'ready':False,'execution_authorized':False,'activation_authorized':False,'proof_acceptance':False,'full_port_complete':False}
    with (HERE/'own-test-results-v1.json').open('x')as output:json.dump(record,output,sort_keys=True,indent=2);output.write('\n')
    print(json.dumps({'tests':record['tests'],'all_passed':record['all_passed'],'source_sha256':record['source_sha256']}))
    if not record['all_passed']:raise SystemExit(1)

if __name__=='__main__':main()
