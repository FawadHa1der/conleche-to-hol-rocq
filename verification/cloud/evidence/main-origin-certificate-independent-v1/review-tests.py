#!/usr/bin/env python3
"""Independent synthetic-only issuer checks; never access actual Main evidence."""
import sys
sys.dont_write_bytecode=True
import contextlib
import fcntl
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch
C=Path(__file__).resolve().parents[2]
E=Path(__file__).resolve().parent
sys.path.insert(0,str(C))
def deny_native(event,args):
    if event=='open' and args and isinstance(args[0],(str,bytes)):
        p=args[0].decode() if isinstance(args[0],bytes) else args[0]
        if str(Path(p).absolute()).startswith('/workspace/.proof-native/'):
            raise AssertionError('actual native/Main evidence prohibited')
sys.addaudithook(deny_native)
import test_rocq_main_origin_certificate as tests
import rocq_main_origin_certificate as candidate
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
pins={'rocq_main_origin_certificate.py':'29d177e1f7e1f788b94eb4c5a43699e928dcd309b1461a32b4216470c288ba7f',
 'test_rocq_main_origin_certificate.py':'3b2e0abdb2bd3153891e848aa22dd8a24e5f2af8f5fe5579678b038f8a5c1261',
 'ROCQ_MAIN_ORIGIN_CERTIFICATE_CONTRACT_V1.md':'11d38e16cd7f06b37696933a5f004f5a405f14011fe5fdc8143b96e0141dcebb'}
frozen=json.loads((C/'evidence/main-origin-certificate-source-v1/source-preparation.json').read_text())
pins.update(frozen['frozen_helper_pins_unchanged'])
assert all(sha(C/n)==h for n,h in pins.items())
diagnostics=[]
class Independent(unittest.TestCase):
    def case(self):
        temporary=tempfile.TemporaryDirectory(prefix='independent-fake-main-origin-')
        self.addCleanup(temporary.cleanup)
        return tests.CertificateCase(Path(temporary.name))

    def test_production_consumer_absence_refuses_before_auditing(self):
        c=self.case()
        with patch.object(candidate.main_audit,'verify_completed_main_extension',side_effect=AssertionError('must fail before traversal')):
            with self.assertRaises(RuntimeError):
                candidate.verify_request(c.request_path,c.request_sha)
        self.assertFalse(c.destination.exists())

    def test_certificate_mutation_after_final_verify_is_returned_with_new_unverified_hash(self):
        c=self.case();original=candidate.verify_certificate;observed={}
        def changed(path,expected):
            verified=original(path,expected)
            observed['verified_sha256']=expected
            row=candidate.main_audit.full.read(path)
            row['reuse_scope']='UNVERIFIED MUTATED CERTIFICATE'
            path.chmod(0o644);tests.put(path,row)
            observed['changed_sha256']=sha(path)
            return verified
        with patch.object(candidate,'verify_certificate',side_effect=changed):
            issued=c.issue()
        self.assertNotEqual(observed['verified_sha256'],observed['changed_sha256'])
        self.assertEqual(issued['certificate_sha256'],observed['changed_sha256'])
        with self.assertRaises(RuntimeError):c.verify(issued['certificate_sha256'])
        diagnostics.append({'case':'post-verification issuer hash read',
            'issuer_returned_new_unverified_anchor':True,'strict_validator_rejects_returned_certificate':True})

    def test_hardlinked_terminal_certificate_is_currently_accepted(self):
        c=self.case();issued=c.issue();path=Path(issued['certificate'])
        extra=c.base/'outside-certificate-hardlink';extra.hardlink_to(path)
        self.assertEqual(path.stat().st_nlink,2)
        verified=c.verify(issued['certificate_sha256'])
        self.assertEqual(verified['schema'],'verified_main_origin_certificate_v1')
        diagnostics.append({'case':'hardlinked terminal certificate','nlink':2,'accepted':True})

    def test_group_kernel_finished_after_collection_rejects_even_reanchored_terminal(self):
        c=self.case()
        c.mutate('terminal',lambda row:row.update(collected_utc='2025-12-31T23:59:59Z'))
        with self.assertRaises(RuntimeError):c.verify_request()

    def test_nonprimitive_true_consumer_authorization_rejected(self):
        c=self.case();c.mutate('consumer_review',lambda row:row.update(future_full_recursive_kernel_required=1))
        with self.assertRaises(RuntimeError):c.verify_request()

    def test_raw_group_observation_evidence_change_is_not_an_attestation(self):
        c=self.case();c.raw['group_observation'].write_text('changed raw observation')
        with self.assertRaises(RuntimeError):c.verify_request()

suite=unittest.defaultTestLoader.loadTestsFromName('test_rocq_main_origin_certificate')
suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(Independent))
with contextlib.ExitStack() as guards:
    for obj,name in ((subprocess,'Popen'),(fcntl,'flock')):
        guards.enter_context(patch.object(obj,name,side_effect=AssertionError('real process or lock forbidden')))
    guards.enter_context(patch('linux_job.run',side_effect=AssertionError('real runner forbidden')))
    with (E/'tests.log').open('x') as stream:result=unittest.TextTestRunner(stream=stream,verbosity=2).run(suite)
assert all(sha(C/n)==h for n,h in pins.items())
report={'status':'independent_tests_completed_with_blocking_diagnostic','tests':result.testsRun,
 'author_tests':22,'independent_tests':6,'failures':len(result.failures),'errors':len(result.errors),
 'source_sha256':pins,'diagnostics':diagnostics,'script_sha256':sha(__file__),
 'test_log_sha256':sha(E/'tests.log'),'actual_main_evidence_or_real_proof_process_or_lock':False,
 'actual_certificate_issued':False,'temporary_fake_certificate_fixtures_only':True,
 'proof_acceptance':False,'full_port_complete':False}
with (E/'diagnostic.json').open('x') as out:json.dump(report,out,indent=2);out.write('\n')
print(json.dumps({k:report[k] for k in ('status','tests','failures','errors','diagnostics')}))
raise SystemExit(0 if result.wasSuccessful() else 1)
