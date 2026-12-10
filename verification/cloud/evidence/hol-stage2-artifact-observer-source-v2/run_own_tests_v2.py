"""Only source checks and memory/guarded owned-/tmp fixtures; no production entry."""
from pathlib import Path
import hashlib
import io
import json
import runpy
import sys
import unittest

HERE=Path(__file__).resolve().parent
CLOUD=HERE.parents[1]

def main():
    suffix=sys.argv[1]
    assert suffix.isascii()and suffix.isalnum()
    results=[]
    for name in ('test_artifact_observer_v2.py','test_artifact_observer_owned_files_v2.py','test_preserved_blocker_regressions_v2.py','test_anchor_regressions_v2.py'):
        namespace=runpy.run_path(str(HERE/name));suite=unittest.TestSuite()
        for value in namespace.values():
            if isinstance(value,type)and issubclass(value,unittest.TestCase):suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(value))
        stream=io.StringIO();result=unittest.TextTestRunner(stream=stream,verbosity=2).run(suite)
        results.append({'source':name,'source_sha256':hashlib.sha256((HERE/name).read_bytes()).hexdigest(),
                        'tests':result.testsRun,'failures':len(result.failures),'errors':len(result.errors),'output':stream.getvalue()})
    record={'schema':'hol_stage2_artifact_observer_own_tests_v2','source_sha256':hashlib.sha256((CLOUD/'hol_stage2_artifact_observer_v2.py').read_bytes()).hexdigest(),
            'suites':results,'tests':sum(r['tests']for r in results),'all_passed':all(not r['errors']and not r['failures']for r in results),
            'prior_independent_cases_are_author_regressions':True,'independent_review':None,
            'unguarded_production_entry_invoked':False,'cli_invoked':False,'actual_artifact_observation':False,
            'actual_toolchain_process_resource_map_lock_read':False,'ready':False,'execution_authorized':False,
            'activation_authorized':False,'proof_acceptance':False,'full_port_complete':False}
    with(HERE/('own-test-results-'+suffix+'.json')).open('x')as stream:json.dump(record,stream,sort_keys=True,indent=2);stream.write('\n')
    print(json.dumps({'tests':record['tests'],'all_passed':record['all_passed'],'source_sha256':record['source_sha256'],'suites':[{k:r[k]for k in ('source','tests','failures','errors')}for r in results]}))
    if not record['all_passed']:raise SystemExit(1)

if __name__=='__main__':main()
