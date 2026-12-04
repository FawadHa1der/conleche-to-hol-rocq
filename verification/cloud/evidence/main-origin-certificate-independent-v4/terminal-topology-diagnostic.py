#!/usr/bin/env python3
"""Fake-only topology boundary review; no actual prefix/evidence access."""
import sys
sys.dont_write_bytecode=True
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
        name=args[0].decode() if isinstance(args[0],bytes) else args[0]
        if Path(name).absolute().is_relative_to('/workspace/.proof-native'):
            raise AssertionError('actual Main/native evidence forbidden')
sys.addaudithook(native_guard)
import rocq_main_origin_certificate_v4 as candidate
from test_rocq_main_origin_certificate_v4 import CertificateCase
from test_rocq_main_origin_certificate_v4_topology import TopologyTests
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
freeze=C/'evidence/main-origin-certificate-source-v4/source-freeze.json'
assert sha(freeze)=='ddbca7ade30b80c31505f8e1491dd25a1475424fea4a6e86d9a2b766a6ec7c29'
m=json.loads(freeze.read_text())
pins={name:row['sha256'] for name,row in m['files'].items()};pins.update(m['preserved_sources'])
assert all(sha(C/n)==h for n,h in pins.items())
observations=[]

class TerminalTopology(unittest.TestCase):
    def case(self):
        temp=tempfile.TemporaryDirectory(prefix='independent-v4-topology-')
        self.addCleanup(temp.cleanup)
        return CertificateCase(Path(temp.name))

    def insert(self,c):
        outside=c.base/'late-unlisted-directory';outside.mkdir()
        (outside/'Unlisted.cmi').write_text('UNLISTED SYNTHETIC LIBRARY\n')
        (c.main.prefix/'lib/late-directory-alias').symlink_to(outside,target_is_directory=True)

    def test_verify_request_final_code_guard_insertion_is_currently_accepted(self):
        c=self.case();original=candidate.code_guard;calls=0
        def changed():
            nonlocal calls
            original();calls+=1
            if calls==2:self.insert(c)
        with patch.object(candidate,'code_guard',side_effect=changed),patch.object(candidate,'CONSUMER_SOURCE',c.consumer):
            _,payload=candidate.verify_request(c.request_path,c.request_sha)
        self.assertEqual(calls,2)
        self.assertNotIn('lib/late-directory-alias/Unlisted.cmi',payload['library_sha256'])
        with self.assertRaisesRegex(RuntimeError,'nested toolchain directory alias'):
            candidate.supported_prefix_topology(c.main.prefix)
        observations.append({'case':'gather_final_code_guard','accepted':True,'unsupported_alias_persists':True})

    def test_verify_certificate_final_binding_check_insertion_is_currently_accepted(self):
        c=self.case();issued=c.issue();original_code=candidate.code_guard
        original_binding=candidate.main_audit.Audit.check_bindings
        calls=0;armed=False;inserted=False
        def code():
            nonlocal calls,armed
            original_code();calls+=1
            if calls==4:armed=True
        def bindings(audit):
            nonlocal armed,inserted
            value=original_binding(audit)
            if armed:
                armed=False;self.insert(c);inserted=True
            return value
        with patch.object(candidate,'code_guard',side_effect=code),\
             patch.object(candidate.main_audit.Audit,'check_bindings',new=bindings),\
             patch.object(candidate,'CONSUMER_SOURCE',c.consumer):
            verified=candidate.verify_certificate(Path(issued['certificate']),issued['certificate_sha256'])
        self.assertEqual(calls,4);self.assertTrue(inserted)
        self.assertEqual(verified['schema'],'verified_main_origin_certificate_v4')
        with self.assertRaisesRegex(RuntimeError,'nested toolchain directory alias'):
            candidate.supported_prefix_topology(c.main.prefix)
        observations.append({'case':'validator_final_check_bindings','accepted':True,'unsupported_alias_persists':True})

    def test_issue_post_validation_code_guard_insertion_is_currently_accepted(self):
        c=self.case();original=candidate.code_guard;calls=0
        def changed():
            nonlocal calls
            original();calls+=1
            if calls==9:self.insert(c)
        with patch.object(candidate,'code_guard',side_effect=changed):issued=c.issue()
        self.assertEqual(calls,9)
        self.assertEqual(sha(issued['certificate']),issued['certificate_sha256'])
        with self.assertRaisesRegex(RuntimeError,'nested toolchain directory alias'):
            c.verify(issued['certificate_sha256'])
        observations.append({'case':'issuer_final_code_guard','accepted':True,'unsupported_alias_persists':True,
                             'subsequent_validator_rejects':True})

selected=['test_ordinary_tree_is_metadata_only',
          'test_prefix_ancestor_scan_root_and_regular_file_aliases_are_supported',
          'test_nested_directory_alias_rejected_without_descendant_traversal',
          'test_fifo_and_symlink_to_fifo_rejected_before_bytes',
          'test_alias_added_after_certificate_issuance_rejects_before_main_audit']
suite=unittest.TestSuite(TopologyTests(n) for n in selected)
suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(TerminalTopology))
started=time.monotonic()
with contextlib.ExitStack() as guards:
    for obj,name in ((subprocess,'Popen'),(subprocess,'run'),(fcntl,'flock')):
        guards.enter_context(patch.object(obj,name,side_effect=AssertionError('real process or lock forbidden')))
    guards.enter_context(patch('linux_job.run',side_effect=AssertionError('real proof runner forbidden')))
    with (E/'tests.log').open('x') as stream:
        result=unittest.TextTestRunner(stream=stream,verbosity=2).run(suite)
assert all(sha(C/n)==h for n,h in pins.items())
report={'schema':'main_origin_issuer_v4_terminal_topology_diagnostic',
        'status':'blocking_counterexamples_reproduced' if result.wasSuccessful() else 'diagnostic_failed',
        'tests':result.testsRun,'positive_guard_tests':selected,'independent_counterexamples':3,
        'elapsed_seconds':time.monotonic()-started,'failures':len(result.failures),'errors':len(result.errors),
        'observations':observations,'source_sha256':pins,'script_sha256':sha(__file__),'test_log_sha256':sha(E/'tests.log'),
        'actual_main_evidence_or_prefix_accessed':False,'actual_certificate_issued':False,
        'actual_consumer_authorization_created':False,'compiler_or_kernel_executed':False,'proof_lock_acquired':False,
        'temporary_fake_fixtures_only':True,'proof_acceptance':False,'full_port_complete':False}
with (E/'diagnostic.json').open('x') as stream:json.dump(report,stream,indent=2);stream.write('\n')
print(json.dumps({k:report[k] for k in ('status','tests','elapsed_seconds','failures','errors','observations')}))
raise SystemExit(0 if result.wasSuccessful() else 1)
