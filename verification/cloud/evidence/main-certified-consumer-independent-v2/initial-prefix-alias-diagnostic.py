#!/usr/bin/env python3
"""Synthetic pre-consumer prefix inventory expansion diagnostic."""
import sys
sys.dont_write_bytecode = True
import contextlib
import fcntl
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time
import unittest
from unittest.mock import patch
C=Path(__file__).resolve().parents[2];E=Path(__file__).resolve().parent
sys.path.insert(0,str(C))
def native_guard(event,args):
    if event=='open' and args and isinstance(args[0],(str,bytes)):
        value=args[0].decode() if isinstance(args[0],bytes) else args[0]
        if Path(value).absolute().is_relative_to('/workspace/.proof-native'):
            raise AssertionError('actual Main evidence forbidden')
sys.addaudithook(native_guard)
import rocq_extend_main_certified_v2 as candidate
from test_rocq_extend_main_certified_v2 import ConsumerCase
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
pins={'rocq_extend_main_certified_v2.py':'03b350e7ca8cbdfe8a456a44847222f57db2cb43ecfbc548b67a3914161963ce',
      'rocq_main_origin_certificate_v3.py':'355f70ba548bf4b2caa4a6403654af736742a2f3aef21526c4412d36bb307bb0'}
assert all(sha(C/n)==h for n,h in pins.items())
observations=[]
class InitialAlias(unittest.TestCase):
    def test_unlisted_nested_prefix_alias_added_after_certificate_before_consumer_is_accepted(self):
        with tempfile.TemporaryDirectory(prefix='independent-initial-prefix-') as tmp:
            c=ConsumerCase(Path(tmp))
            before=candidate.ext.fresh.libraries(c.old.main.prefix)
            certificate_sha=sha(c.certificate)
            outside=c.base/'unlisted-library-directory';outside.mkdir()
            unlisted=outside/'Unlisted.cmi';unlisted.write_bytes(b'UNLISTED SYNTHETIC TOOLCHAIN FILE\n')
            alias=c.old.main.prefix/'lib/unlisted-directory-alias'
            alias.symlink_to(outside,target_is_directory=True)
            relative='lib/unlisted-directory-alias/Unlisted.cmi'
            self.assertTrue((c.old.main.prefix/relative).is_file())
            self.assertEqual(candidate.ext.fresh.libraries(c.old.main.prefix),before)
            result=c.run()
            self.assertEqual(result['status'],'certified_main_extension_recursive_kernel_check_passed')
            identity=candidate.ext.read(c.build/'identity.json')
            self.assertEqual(identity['library_sha256'],before)
            self.assertNotIn(relative,identity['library_sha256'])
            self.assertEqual(sha(c.certificate),certificate_sha)
            observations.append({'case':'new_nested_prefix_directory_alias_before_consumer',
                'added_after_synthetic_certificate_issuance':True,
                'certificate_bytes_unchanged':True,'old_library_inventory_unchanged':True,
                'new_unlisted_file_reachable_under_prefix':relative,
                'new_unlisted_file_sha256':sha(unlisted),'accepted_status':result['status'],
                'passed_result_published':True,'proof_acceptance':False,'full_port_complete':False})
started=time.monotonic()
with contextlib.ExitStack() as guards:
    for obj,name in ((subprocess,'Popen'),(subprocess,'run'),(fcntl,'flock')):
        guards.enter_context(patch.object(obj,name,side_effect=AssertionError('real process or lock forbidden')))
    guards.enter_context(patch('linux_job.run',side_effect=AssertionError('real runner forbidden')))
    with (E/'initial-prefix-alias-tests.log').open('x') as stream:
        result=unittest.TextTestRunner(stream=stream,verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(InitialAlias))
assert all(sha(C/n)==h for n,h in pins.items())
report={'schema':'certified_main_initial_prefix_alias_diagnostic_v2',
    'status':'blocking_counterexample_reproduced' if result.wasSuccessful() else 'diagnostic_failed',
    'tests':result.testsRun,'failures':len(result.failures),'errors':len(result.errors),
    'elapsed_seconds':time.monotonic()-started,'observations':observations,'source_sha256':pins,
    'script_sha256':sha(__file__),'test_log_sha256':sha(E/'initial-prefix-alias-tests.log'),
    'actual_main_evidence_read':False,'actual_certificate_issued':False,'actual_consumer_authorization_created':False,
    'compiler_or_kernel_executed':False,'proof_lock_acquired':False,'temporary_fake_fixtures_only':True,
    'proof_acceptance':False,'full_port_complete':False}
with (E/'initial-prefix-alias-diagnostic.json').open('x') as stream:json.dump(report,stream,indent=2);stream.write('\n')
print(json.dumps({k:report[k] for k in ('status','tests','elapsed_seconds','failures','errors','observations')}))
raise SystemExit(0 if result.wasSuccessful() else 1)
