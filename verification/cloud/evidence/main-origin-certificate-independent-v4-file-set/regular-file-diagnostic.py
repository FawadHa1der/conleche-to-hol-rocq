#!/usr/bin/env python3
"""Fake-only late ordinary prefix-file membership diagnostics."""
import sys
sys.dont_write_bytecode=True
import contextlib,fcntl,hashlib,json,subprocess,tempfile,time,unittest
from pathlib import Path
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
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
pins={'rocq_main_origin_certificate_v4.py':'fdd68a50d550ba4dd392fb0af28e6c005d388b61849c83553fa2f25960ae7de2',
      'test_rocq_main_origin_certificate_v4.py':'f498ad479fcd467ff286f0d9854b3440cd9435237444ec0a2644ae46fde5d9c3',
      'rocq_main_origin_certificate_v3.py':'355f70ba548bf4b2caa4a6403654af736742a2f3aef21526c4412d36bb307bb0'}
assert all(sha(C/n)==h for n,h in pins.items())
observations=[]

class LateRegularFile(unittest.TestCase):
    def case(self):
        tmp=tempfile.TemporaryDirectory(prefix='independent-v4-file-membership-')
        self.addCleanup(tmp.cleanup);return CertificateCase(Path(tmp.name))
    def add(self,c,relative):
        (c.main.prefix/relative).write_text('UNLISTED LATE REGULAR SYNTHETIC FILE\n')
    def check_omission(self,c,payload,relative):
        candidate.supported_prefix_topology(c.main.prefix)
        self.assertNotIn(relative,payload['library_sha256'])
        self.assertIn(relative,candidate.main_audit.full.fresh.libraries(c.main.prefix))

    def test_gather_late_bin_regular_file_is_accepted_and_type_guard_allows_it(self):
        c=self.case();original=candidate.code_guard;calls=0;relative='bin/unlisted-late-tool'
        def changed():
            nonlocal calls
            original();calls+=1
            if calls==2:self.add(c,relative)
        with patch.object(candidate,'code_guard',side_effect=changed),patch.object(candidate,'CONSUMER_SOURCE',c.consumer):
            _,payload=candidate.verify_request(c.request_path,c.request_sha)
        self.assertEqual(calls,2);self.check_omission(c,payload,relative)
        observations.append({'case':'gather_final_code_guard','relative':relative,'accepted':True,'type_only_guard_also_accepts':True,'certified_file_map_omits_new_file':True})

    def test_validator_late_lib_regular_file_is_accepted_and_type_guard_allows_it(self):
        c=self.case();issued=c.issue();original_code=candidate.code_guard
        original_binding=candidate.main_audit.Audit.check_bindings
        calls=0;armed=False;inserted=False;relative='lib/UnlistedLate.cmi'
        def code():
            nonlocal calls,armed
            original_code();calls+=1
            if calls==4:armed=True
        def bindings(audit):
            nonlocal armed,inserted
            value=original_binding(audit)
            if armed:armed=False;self.add(c,relative);inserted=True
            return value
        with patch.object(candidate,'code_guard',side_effect=code),\
             patch.object(candidate.main_audit.Audit,'check_bindings',new=bindings),\
             patch.object(candidate,'CONSUMER_SOURCE',c.consumer):
            verified=candidate.verify_certificate(Path(issued['certificate']),issued['certificate_sha256'])
        self.assertEqual(calls,4);self.assertTrue(inserted)
        self.check_omission(c,verified['payload'],relative)
        observations.append({'case':'validator_final_check_bindings','relative':relative,'accepted':True,'type_only_guard_also_accepts':True,'certified_file_map_omits_new_file':True})

    def test_issuer_late_lib_regular_file_is_accepted_and_type_guard_allows_it(self):
        c=self.case();original=candidate.code_guard;calls=0;relative='lib/UnlistedIssued.cmi'
        def changed():
            nonlocal calls
            original();calls+=1
            if calls==9:self.add(c,relative)
        with patch.object(candidate,'code_guard',side_effect=changed):issued=c.issue()
        self.assertEqual(calls,9)
        certificate=candidate.main_audit.full.read(issued['certificate'])
        self.check_omission(c,certificate['payload'],relative)
        self.assertEqual(sha(issued['certificate']),issued['certificate_sha256'])
        with self.assertRaises(RuntimeError):c.verify(issued['certificate_sha256'])
        observations.append({'case':'issuer_final_code_guard','relative':relative,'accepted':True,'type_only_guard_also_accepts':True,'certified_file_map_omits_new_file':True,'subsequent_validator_rejects':True})

started=time.monotonic()
with contextlib.ExitStack() as guards:
    for obj,name in ((subprocess,'Popen'),(subprocess,'run'),(fcntl,'flock')):
        guards.enter_context(patch.object(obj,name,side_effect=AssertionError('real process or lock forbidden')))
    guards.enter_context(patch('linux_job.run',side_effect=AssertionError('real proof runner forbidden')))
    with (E/'tests.log').open('x') as stream:
        result=unittest.TextTestRunner(stream=stream,verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(LateRegularFile))
assert all(sha(C/n)==h for n,h in pins.items())
report={'schema':'main_origin_issuer_v4_regular_file_membership_diagnostic',
        'status':'blocking_counterexamples_reproduced' if result.wasSuccessful() else 'diagnostic_failed',
        'tests':result.testsRun,'elapsed_seconds':time.monotonic()-started,
        'failures':len(result.failures),'errors':len(result.errors),'observations':observations,
        'source_sha256':pins,'script_sha256':sha(__file__),'test_log_sha256':sha(E/'tests.log'),
        'actual_main_evidence_or_prefix_accessed':False,'actual_certificate_issued':False,
        'actual_consumer_authorization_created':False,'compiler_or_kernel_executed':False,'proof_lock_acquired':False,
        'temporary_fake_fixtures_only':True,'proof_acceptance':False,'full_port_complete':False}
with (E/'diagnostic.json').open('x') as stream:json.dump(report,stream,indent=2);stream.write('\n')
print(json.dumps({k:report[k] for k in ('status','tests','elapsed_seconds','failures','errors','observations')}))
raise SystemExit(0 if result.wasSuccessful() else 1)
