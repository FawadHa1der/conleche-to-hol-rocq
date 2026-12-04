#!/usr/bin/env python3
"""Late kernel evidence and initial/final prefix boundary regressions."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import rocq_extend_main_certified_v3 as candidate
from test_rocq_extend_main_certified_v3 import ConsumerCase
from test_rocq_extend import sha


class TerminalTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-main-consumer-v3-terminal-')
        self.addCleanup(self.tmp.cleanup); self.base = Path(self.tmp.name)
        for name in ('linux_job.run', 'subprocess.Popen', 'subprocess.run', 'fcntl.flock'):
            guard = patch(name, side_effect=AssertionError('real process/proof/lock forbidden'))
            guard.start(); self.addCleanup(guard.stop)

    def prefix_change(self, c, kind):
        if kind == 'alias':
            outside = self.base / 'unlisted-prefix-target'; outside.mkdir()
            (outside / 'Unlisted.cmi').write_text('synthetic unlisted file')
            (c.old.main.prefix / 'lib/unlisted-directory-alias').symlink_to(outside, target_is_directory=True)
        else:
            (c.old.main.prefix / 'lib/unlisted-ordinary.cmi').write_text('synthetic late ordinary library')

    def initial_prefix(self, kind):
        c = ConsumerCase(self.base); self.prefix_change(c, kind)
        expected = 'nested toolchain directory alias' if kind == 'alias' else 'inventory|library|membership'
        with self.assertRaisesRegex(RuntimeError, expected): c.run()
        self.assertFalse(c.build.exists()); self.assertFalse(c.calls)

    def final_mutation(self, mode):
        c = ConsumerCase(self.base)
        original_check = candidate.review.check_receipt
        original_recheck = candidate.review.Audit.recheck
        kernel_calls = 0; final_audit = None; attempt = None; rechecks = 0; injected = False
        def checked(audit, ref, command, cwd, *args, **kwargs):
            nonlocal kernel_calls, final_audit, attempt
            result = original_check(audit, ref, command, cwd, *args, **kwargs)
            if Path(cwd) == c.build and Path(command[0]).name == 'coqchk':
                kernel_calls += 1
                if kernel_calls == 2:
                    final_audit, attempt = audit, Path(ref['receipt']).parent
                    # Kernel, compiler and dependency bytes and their inventories
                    # must inhabit one retained observer, not separate locals.
                    compiled = candidate.ext.read(c.build / 'compiled/FixtureD.json')
                    dep = candidate.ext.read(c.build / 'coqdep.json')
                    for filename in ('receipt.json', 'request.json', 'command.log', 'samples.jsonl'):
                        self.assertIn(str(attempt / filename), audit.metadata)
                    for row in (compiled, dep):
                        self.assertIn(str(Path(row['receipt']).parent / 'command.log'), audit.metadata)
            return result
        def rechecked(audit):
            nonlocal rechecks, injected
            result = original_recheck(audit)
            if audit is final_audit:
                rechecks += 1
                trigger = 2 if mode.startswith('prefix_') else 1
                if rechecks == trigger:
                    if mode.startswith('prefix_'):
                        self.prefix_change(c, mode.removeprefix('prefix_'))
                    elif mode == 'kernel_extra_file':
                        (attempt / 'unlisted-late-raw.txt').write_text('UNLISTED SYNTHETIC RAW FILE\n')
                    elif mode == 'kernel_attempt_alias':
                        moved = self.base / 'moved-kernel-attempt'; attempt.rename(moved)
                        attempt.symlink_to(moved, target_is_directory=True)
                    else:
                        filename = {'kernel_log': 'command.log', 'kernel_samples': 'samples.jsonl',
                                    'kernel_receipt': 'receipt.json', 'kernel_request': 'request.json'}[mode]
                        path = attempt / filename; before = sha(path)
                        path.write_bytes(path.read_bytes() + b' \n')
                        self.assertNotEqual(sha(path), before)
                    injected = True
            return result
        with patch.object(candidate.review, 'check_receipt', side_effect=checked), \
                patch.object(candidate.review.Audit, 'recheck', new=rechecked):
            with self.assertRaises(RuntimeError): c.run()
        self.assertEqual(kernel_calls, 2); self.assertTrue(injected)
        self.assertGreaterEqual(rechecks, 2 if mode.startswith('prefix_') else 1)
        result = candidate.ext.read(c.build / candidate.RESULT_NAME)
        self.assertEqual(result['status'], 'not_passed')
        self.assertFalse(result['usable_as_origin']); self.assertFalse(result['proof_acceptance']); self.assertFalse(result['full_port_complete'])


def add_final(mode):
    def test(self): self.final_mutation(mode)
    test.__name__ = 'test_terminal_' + mode + '_rejected'
    setattr(TerminalTests, test.__name__, test)

for _mode in ('kernel_log', 'kernel_samples', 'kernel_receipt', 'kernel_request',
              'kernel_extra_file', 'kernel_attempt_alias', 'prefix_alias', 'prefix_file'):
    add_final(_mode)

for _kind in ('alias', 'file'):
    def make(kind):
        def test(self): self.initial_prefix(kind)
        return test
    setattr(TerminalTests, 'test_initial_prefix_' + _kind + '_rejected_before_creation', make(_kind))

if __name__ == '__main__':
    unittest.main()
