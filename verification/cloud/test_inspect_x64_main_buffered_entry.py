"""Boundary and mutation checks for the concrete buffered entry."""
import os
from pathlib import Path
import unittest
from unittest.mock import patch

import inspect_x64_main_buffered_entry as entry


class LayoutTests(unittest.TestCase):
    def test_demo(self):
        row = entry.layout(2)
        self.assertEqual(row['input'], 6837000)
        self.assertEqual(row['region'], 6253479219994)
        self.assertEqual(row['entry_pc'], 5869366)
        self.assertEqual(row['return_pc'], 5693353)
        self.assertNotEqual(row['region'] % 4096, 0)

    def test_stack_and_bias(self):
        for args in [(-1,), (0, -1), (0, 0, (1 << 64) - 248)]:
            with self.subTest(args=args), self.assertRaisesRegex(ValueError, 'word range'):
                entry.layout(*args)

    def test_growth_bound(self):
        entry.layout(35184368670344)
        with self.assertRaisesRegex(ValueError, 'reserve'):
            entry.layout(35184368670345)

    def test_caller_window(self):
        sp = 2642696 + 2 * entry.SPAN + 24
        self.assertEqual(entry.layout(0, 0, sp)['region_end'], sp - 24)
        with self.assertRaisesRegex(ValueError, 'reserve'):
            entry.layout(1, 0, sp)

    def test_read_partitions(self):
        self.assertEqual(entry.schedules(), 550)

    @unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF')
    def test_instructions(self):
        code = bytearray(Path(os.environ['X64_CHECKER_ELF']).read_bytes())
        for i, name in [(1494948, 'CALL opcode'), (1494952, 'CALL target'),
                        (1493439, 'region size'), (1495782, 'RET opcode')]:
            altered = bytearray(code)
            altered[i] ^= 1
            with self.subTest(offset=i), self.assertRaisesRegex(ValueError, 'ELF digest'):
                entry.inspect(altered, None)
            with self.subTest(offset=i), patch.object(entry, 'ELF_SHA', entry.sha(altered)), \
                    self.assertRaisesRegex(ValueError, name):
                entry.inspect(altered, None)
