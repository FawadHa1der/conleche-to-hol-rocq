#!/usr/bin/env python3
"""Exact v1 late-evidence attacks and expanded final-inventory regressions."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import rocq_extend_main_certified_v3 as candidate
from test_rocq_extend_main_certified_v3 import ConsumerCase
from test_rocq_main_origin_certificate_v2 import CertificateCase as OldCertificateCase
from test_rocq_extend import sha


class LateTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-main-consumer-v2-late-')
        self.addCleanup(self.tmp.cleanup); self.base = Path(self.tmp.name)
        for name in ('linux_job.run', 'subprocess.Popen', 'subprocess.run', 'fcntl.flock'):
            guard = patch(name, side_effect=AssertionError('real process/proof/lock forbidden'))
            guard.start(); self.addCleanup(guard.stop)

    def late_case(self, mode, all_reused=False):
        c = ConsumerCase(self.base)
        if all_reused:
            c.plan['modules'].pop('FixtureD'); c.plan['order'].remove('FixtureD')
            c.plan['targets'] = ['FixtureC']; c.refresh()
        original = candidate.review.check_receipt; kernel_calls = 0; observed = {}
        def checked(audit, ref, command, cwd, *args, **kwargs):
            nonlocal kernel_calls
            value = original(audit, ref, command, cwd, *args, **kwargs)
            if Path(cwd) == c.build and Path(command[0]).name == 'coqchk':
                kernel_calls += 1
                if kernel_calls == 2:
                    # The exact rejected7171 injection point: original final
                    # kernel-only check has returned after full closure_guard.
                    if mode in ('compiler_log', 'compiler_samples', 'dependency_log'):
                        marker = candidate.ext.read(c.build / ('coqdep.json' if mode == 'dependency_log' else 'compiled/FixtureD.json'))
                        attempt = Path(marker['receipt']).parent
                        filename = 'samples.jsonl' if mode == 'compiler_samples' else 'command.log'
                        path = attempt / filename; receipt = candidate.ext.read(attempt / 'receipt.json')
                        observed['before'] = sha(path); observed['receipt_hash'] = receipt['evidence_files'][filename]
                        path.write_bytes(path.read_bytes() + b'PERSISTENT LATE SYNTHETIC TAMPER\n')
                        observed['after'] = sha(path)
                    elif mode == 'unexpected_attempt':
                        (c.build / 'evidence/unlisted-late-attempt').mkdir()
                    elif mode == 'extra_source':
                        (c.build / 'Unlisted.v').write_text('(* late unlisted synthetic source *)\n')
                    elif mode == 'extra_object':
                        (c.build / 'Unlisted.vo').write_text('late fake object; never compiled')
                    elif mode == 'extra_marker':
                        (c.build / 'compiled/Unlisted.json').write_text('{}\n')
                    elif mode == 'extra_copy':
                        (c.build / 'copies/Unlisted.json').write_text('{}\n')
                    else:
                        raise AssertionError(mode)
                    observed['injected'] = True
            return value
        with patch.object(candidate.review, 'check_receipt', side_effect=checked), self.assertRaises(RuntimeError):
            c.run()
        self.assertEqual(kernel_calls, 2); self.assertTrue(observed['injected'])
        if 'before' in observed:
            self.assertEqual(observed['before'], observed['receipt_hash'])
            self.assertNotEqual(observed['after'], observed['receipt_hash'])
        result = candidate.ext.read(c.build / candidate.RESULT_NAME)
        self.assertEqual(result['status'], 'not_passed')
        self.assertFalse(result['usable_as_origin']); self.assertFalse(result['proof_acceptance']); self.assertFalse(result['full_port_complete'])
        self.assertTrue((c.build / 'evidence').is_dir())

    def test_all_reused_final_inventory_still_rejects_extra_object(self):
        self.late_case('extra_object', all_reused=True)

    def test_old_issuer_v2_certificate_is_not_an_adapter_input(self):
        old = OldCertificateCase(self.base); issued = old.issue()
        with self.assertRaises(RuntimeError):
            candidate.verify_origin(Path(issued['certificate']), issued['certificate_sha256'], old.main.prefix)

    def test_new_version_output_schemas_and_strict_origin_pair(self):
        c = ConsumerCase(self.base); result = c.run()
        self.assertEqual(result['schema'], 'rocq_certified_main_extension_result_v3')
        self.assertEqual(candidate.ext.read(c.build / 'identity.json')['schema'], 'rocq_certified_main_extension_identity_v3')
        index = candidate.ext.read(c.build / 'origin-index.json')
        self.assertEqual(index['schema'], 'rocq_certified_main_origin_index_v3')
        self.assertEqual(index['verified_certificate']['schema'], 'verified_main_origin_certificate_v5')
        self.assertEqual(result['issuer_sha256'], 'f8ecf4fd3143d4e01d5b7872d38a07e70929aadcff08cc906e8fe2f778ae7304')
        self.assertEqual(candidate.resource_contract()['schema'], 'rocq_certified_main_extension_linux_profile_v3')


def add_late_test(mode):
    def test(self): self.late_case(mode)
    test.__name__ = 'test_post_closure_' + mode + '_rejected'
    setattr(LateTests, test.__name__, test)

for _mode in ('compiler_log', 'compiler_samples', 'dependency_log', 'unexpected_attempt',
              'extra_source', 'extra_object', 'extra_marker', 'extra_copy'):
    add_late_test(_mode)

if __name__ == '__main__':
    unittest.main()
