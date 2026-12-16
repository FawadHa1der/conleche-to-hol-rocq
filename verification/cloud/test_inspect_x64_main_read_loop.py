"""Read-loop byte mutations and small exhaustive short-read partitions."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_read_loop as check


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the pinned image')
class ReadLoopTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(os.environ['X64_CHECKER_ELF'])
        cls.raw = path.read_bytes()
        if check.sha(cls.raw) != check.ELF_SHA:
            raise ValueError('wrong image')
        cls.ins = check.instructions(path)
        folder = Path(os.environ.get('X64_LOOP_SOURCE', check.meta.SOURCE.parent))
        cls.src = check.sources(folder, check.meta.SOURCE.parent)

    def test_original(self):
        out = check.inspect(self.raw, self.ins, self.src)
        self.assertEqual((out['code_bytes'], out['instructions']), (48, 16))
        self.assertFalse(out['full_port_complete'])
        self.assertFalse(out['proof_acceptance'])

    def alter(self, pos, error):
        data = bytearray(self.raw)
        data[pos] ^= 1
        with self.subTest(offset=pos), self.assertRaisesRegex(ValueError, error):
            check.inspect(data, self.ins, self.src)

    def test_code(self):
        for _, label, start, stop, _, _ in check.BLOCKS:
            for pos in range(start, stop):
                self.alter(pos-4096, 'instruction bytes '+label)
        for start, n, reason in [(1498635, 3, 'growth'), (1498697, 7, 'region'), (1499878, 1, 'RET')]:
            for pos in range(start, start+n):
                self.alter(pos-4096, reason)

    def test_partitions(self):
        def jump(a):
            bs = self.ins[a][0]
            return a+len(bs)+int.from_bytes(bs[-1:], 'little', signed=True)
        count = 0
        for n in range(11):
            data = bytes((255*i) % 256 for i in range(n))
            for cuts in range(1 << max(n-1, 0)):
                ends = [i for i in range(1, n) if cuts & (1 << (i-1))]
                if n:
                    ends.append(n)
                # Adjacent buffer and CALL slot, including exact fill.
                for cap in (n, n+1, n+2):
                    if not cap:
                        continue
                    count += 1
                    mem = bytearray(b'\x55' * (cap+8))
                    used = 0
                    pc = 1498592
                    for end in ends+[n]:
                        self.assertEqual(pc, 1498592)
                        self.assertLess(used, cap)
                        mem[cap:] = (1498609).to_bytes(8, 'little')
                        chunk = data[used:end]
                        self.assertLessEqual(len(chunk), cap-used)
                        mem[used:end] = chunk
                        used += len(chunk)
                        self.assertEqual(mem[:used], data[:used])
                        if not chunk:
                            pc = jump(1498677)
                            self.assertEqual(pc, 1498690)
                            mem[cap:] = (1498697).to_bytes(8, 'little')
                            break
                        if used == cap:
                            pc = jump(1498688)
                            break
                        pc = jump(1498686)
                    self.assertEqual(pc, 1498635 if cap == n else 1498690)
                    self.assertEqual(mem[:used], data)
                    self.assertEqual(mem[used:cap], b'\x55' * (cap-n))
                    self.assertEqual(int.from_bytes(mem[cap:], 'little'),
                                     1498609 if cap == n else 1498697)
        self.assertEqual(count, 3071)

    def test_source(self):
        cases = (
            ['B 117', 'B 160', 'B 235', 'B 201', '++ toRead', '1494583', '(-96)',
             '(-55)', 'R14 <> regs', 'R14 = regs', 'closeExecute 3', 'closeExecute 4'],
            ['U ptr + U cap', 'dmem sent) ptr xs', 'after (offset ptr i)', 'regs sent RSI',
             'ptr (xs ++ ys)', 'store 8 m', 'U cap - amount xs'],
            ['PrefixFrame ptr xs', 'RAX = used ys', 'ys) < U cap', 'ys) = U cap',
             'readExecute 14', 'readExecute 10', 'readExecute 8', 'R12 = add cap cap',
             'CloseAtCall false', 'dmem out) ptr xs'],
            ['List.length xs) ys', 'amount ys < U', 'ptr (xs ++ ys) tail',
             'Nonempty ys ->', 'used (List.concat chunks)', 'dmem out) ptr (List.concat chunks)',
             'readExecute 1', '1498697', 'used input) ptr d', 'dmem d) ptr input'],
            ['U q - U dst', 'RAX (used ys)', 'input = ys ++ tail', '1495782', '1499878',
             '2642696+b', 'Schedule (sample', 'Finishes (closeSample'],
            ['B 79', 'B 238'], ['B 75', 'B 191'], ['B 121', 'B 11', 'B 71'], ['B 239'], ['B 195'],
        )
        for file, group in zip(check.FILES+check.SHARED, cases):
            for old in group:
                changed = dict(self.src)
                self.assertIn(old, changed[file])
                changed[file] = changed[file].replace(old, old[:-1]+'?')
                with self.subTest(file=file, old=old), self.assertRaises(ValueError):
                    check.inspect(self.raw, self.ins, changed)
