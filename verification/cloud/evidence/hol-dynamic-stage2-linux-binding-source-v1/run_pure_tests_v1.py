"""Run only fixed fictional source suites; never import an operational adapter."""
from pathlib import Path
import hashlib
import io
import json
import runpy
import unittest

HERE=Path(__file__).resolve().parent
CLOUD=HERE.parents[1]
TESTS=('test_binding_source_v1.py','test_independent_runtime_consumer_v1.py',
       'runtime-consumer/test_runtime_receipt_source_v10.py',
       'runtime-consumer/test_independent_binding_path_corrected_v6.py')

def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    results=[]
    for name in TESTS:
        path=HERE/name;namespace=runpy.run_path(str(path));suite=unittest.TestSuite()
        for item in namespace.values():
            if isinstance(item,type)and issubclass(item,unittest.TestCase):
                suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(item))
        output=io.StringIO();result=unittest.TextTestRunner(stream=output,verbosity=1).run(suite)
        results.append({'test':name,'test_sha256':sha(path),'tests':result.testsRun,
                        'errors':len(result.errors),'failures':len(result.failures),'output':output.getvalue()})
    record={'schema':'hol_stage2_binding_pure_tests_v1','scope':'repository source and fictional byte fixtures only',
            'binder_sha256':sha(CLOUD/'hol_stage2_linux_binding_v1.py'),
            'consumer_sha256':sha(CLOUD/'hol_stage2_linux_receipt_v1.py'),
            'results':results,'tests':sum(r['tests']for r in results),
            'all_passed':all(not r['errors']and not r['failures']for r in results),
            'production_positive_origin_bundle_run':False,'actual_toolchain_or_resource_observations':None,
            'execution_authorized':False,'proof_acceptance':False,'full_port_complete':False}
    with (HERE/'pure-test-results-v1.json').open('x')as stream:json.dump(record,stream,sort_keys=True,indent=2);stream.write('\n')
    print(json.dumps({key:record[key]for key in('tests','all_passed','binder_sha256','consumer_sha256')}))
    if not record['all_passed']:raise SystemExit(1)

if __name__=='__main__':main()
