#!/usr/bin/env python3
"""Independent 45-test run with all real process/lock entry points blocked."""
from pathlib import Path
import ast
import datetime
import fcntl
import hashlib
import json
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[4]
C = ROOT / 'verification/cloud'
OUT = Path(__file__).resolve().parent
sys.path.insert(0, str(C))
sys.dont_write_bytecode = True
def blocked(*args, **kwargs):
    raise RuntimeError('No real compiler, kernel, process, runner or proof lock during source review')
subprocess.Popen = blocked
fcntl.flock = blocked
def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def need(x, why):
    if not x:
        raise RuntimeError(why)
expected = {
    'rocq_extend_main_partial.py':'1b44c32cb467adc288cc06d108c9eb6cc33251a1c5f862f091884d71f2a88ad2',
    'test_rocq_extend_main_partial.py':'2215d8f45f44de6854c5fe2e4fa9437334b0ec0ceec75611eb8c4297b4fbe218',
    'rocq_extend_partial_v3.py':'0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417',
    'rocq_extend.py':'d68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa',
    'rocq_partial.py':'5172bd4bfc24d8d70fcff0f4a0382ac4424b2a06a602edb71ac5de16b36ab271',
    'rocq_fresh.py':'b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f',
    'rocq_dependencies.py':'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
    'linux_job.py':'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
    'review_rocq_extension_v3.py':'35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281',
}
for name, value in expected.items():
    need(sha(C/name) == value, 'changed reviewed input: '+name)
import rocq_extend_main_partial as driver
driver.linux_job.run = blocked
import test_rocq_extend_main_partial as tests
old_ast = ast.parse((C/'rocq_extend_partial_v3.py').read_text())
new_ast = ast.parse((C/'rocq_extend_main_partial.py').read_text())
fn = lambda tree, name: next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == name)
need(ast.dump(fn(old_ast,'verify_modules'), include_attributes=False) == ast.dump(fn(new_ast,'verify_modules'), include_attributes=False), 'module replay changed beyond resource selector binding')
baseline = driver.baseline
before_profile = dict(baseline.PROFILE)
before_contract = baseline.resource_contract()
for name in ('runner_policy','verify_policy','verify_dependency_policies','copy_record'):
    need(getattr(driver,name) is getattr(baseline,name), 'semantic helper not delegated unchanged: '+name)
suite = unittest.defaultTestLoader.loadTestsFromModule(tests)
need(suite.countTestCases() == 45, 'unexpected test count')
with (OUT/'synthetic-tests.log').open('x') as stream:
    result = unittest.TextTestRunner(stream=stream,verbosity=2).run(suite)
need(result.wasSuccessful() and result.testsRun == 45, 'fake tests failed')
need(baseline.PROFILE == before_profile and baseline.resource_contract() == before_contract, 'frozen policy mutated')
for name, value in expected.items():
    need(sha(C/name) == value, 'reviewed input changed during tests: '+name)
record = {
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'inputs_sha256':expected,
    'runner_sha256':sha(__file__),
    'log_sha256':sha(OUT/'synthetic-tests.log'),
    'tests_passed':result.testsRun,
    'verify_modules_ast_identical_to_frozen_0e':True,
    'semantic_function_aliases_unchanged':True,
    'frozen_profile_unchanged':True,
    'real_processes_and_proof_lock_blocked':True,
    'proof_acceptance':False,
    'full_port_complete':False,
}
with (OUT/'test-results.json').open('x') as stream:
    json.dump(record,stream,indent=2,sort_keys=True);stream.write('\n')
print(json.dumps({'tests_passed':result.testsRun,'record':str(OUT/'test-results.json'),'sha256':sha(OUT/'test-results.json')}))
