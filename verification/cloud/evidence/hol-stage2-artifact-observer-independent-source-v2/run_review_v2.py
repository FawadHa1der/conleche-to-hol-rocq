"""Reproduce author's 41 cases and run independent bounded source fixtures."""
from pathlib import Path
import hashlib
import io
import json
import runpy
import sys
import unittest

HERE=Path(__file__).resolve().parent
AUTHOR=HERE.parent/'hol-stage2-artifact-observer-source-v2'

def main():
    suffix=sys.argv[1];assert suffix.isascii()and suffix.isalnum()
    cases=[(AUTHOR/name,'author_reproduction')for name in('test_artifact_observer_v2.py','test_artifact_observer_owned_files_v2.py','test_preserved_blocker_regressions_v2.py','test_anchor_regressions_v2.py')]+[(HERE/'test_independent_v2.py','independent')]
    results=[]
    for path,scope in cases:
        ns=runpy.run_path(str(path));suite=unittest.TestSuite()
        for item in ns.values():
            if isinstance(item,type)and issubclass(item,unittest.TestCase):suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(item))
        stream=io.StringIO();result=unittest.TextTestRunner(stream=stream,verbosity=2).run(suite)
        results.append({'path':str(path),'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'scope':scope,
         'tests':result.testsRun,'failures':len(result.failures),'errors':len(result.errors),'output':stream.getvalue()})
    record={'schema':'independent_artifact_observer_source_test_results_v2','results':results,
     'author_reproduced_tests':sum(r['tests']for r in results if r['scope']=='author_reproduction'),
     'independent_tests':sum(r['tests']for r in results if r['scope']=='independent'),
     'all_passed':all(r['failures']==r['errors']==0 for r in results),
     'cli_or_production_entry_invoked':False,'actual_artifact_process_resource_map_lock_access':False,
     'execution_authorized':False,'activation_authorized':False,'proof_acceptance':False,'full_port_complete':False}
    with(HERE/('test-results-'+suffix+'.json')).open('x')as stream:json.dump(record,stream,sort_keys=True,indent=2);stream.write('\n')
    print(json.dumps({k:record[k]for k in('author_reproduced_tests','independent_tests','all_passed','full_port_complete')}))
    if not record['all_passed']:raise SystemExit(1)

if __name__=='__main__':main()
