"""Read-growth instruction, relocation and bounded service regressions."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_grow as check


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the pinned image')
class GrowthTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(os.environ['X64_CHECKER_ELF'])
        cls.raw = path.read_bytes()
        if check.sha(cls.raw) != check.ELF_SHA:
            raise ValueError('wrong image')
        cls.ins = check.instructions(path)
        folder = Path(os.environ.get('X64_GROW_SOURCE', check.meta.SOURCE.parent))
        cls.src = check.sources(folder, check.meta.SOURCE.parent)

    def test_original(self):
        out = check.inspect(self.raw, self.ins, self.src)
        self.assertEqual((out['code_bytes'], out['instructions']), (36, 10))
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
        for start, n, reason in [(1498688, 2, 'incoming'), (1499656, 7, 'overflow'),
                                 (1498592, 4, 'read continuation'), (1499633, 5, 'failure'),
                                 (1499878, 1, 'RET'), (2633424, 6, 'GOT')]:
            for pos in range(start, start+n):
                self.alter(pos-4096, reason)

    def test_import(self):
        loads = check.meta.check_header(self.raw[:680])
        pos = check.meta.file_offset(loads, 0x283fc0, 416, 6)
        tags = check.meta.check_dynamic(self.raw[pos:pos+416])
        def where(a, n=1):
            return check.meta.file_offset(loads, a, n, 4)
        ident = where(tags[6]+24*15, 24)
        name = where(tags[5]+int.from_bytes(self.raw[ident:ident+4], 'little'))
        for i in range(8):
            self.alter(name+i, 'realloc import')
        self.alter(where(tags[0x6ffffff0]+2*15), 'realloc version')
        self.alter(where(tags[5]+300), 'realloc version')
        self.alter(where(tags[23]+24*12), '.*')

    def target(self, pc, width):
        raw = self.ins[pc][0]
        return pc + len(raw) + int.from_bytes(raw[-width:], 'little', signed=True)

    def test_signed_guard_and_null(self):
        high = 1 << 63
        for cap in (1, high//2, high-1, high, high+1, 2*high-1):
            wrapped = (cap+cap) % (2*high)
            sign = bool(cap & high)
            self.assertEqual(sign, wrapped != 2*cap)
            if sign:
                self.assertEqual(self.target(1498638, 4), 1499656)
                continue
            self.assertEqual(self.target(1498650, 4), 2633424)
            self.assertEqual(wrapped-cap, cap)
            for new in (0, 1, high):
                pc = self.target(1498664, 1) if new else self.target(1498666, 4)
                self.assertEqual(pc, 1498592 if new else 1499633)

    def test_growth(self):
        # Enumerate every positive short-read partition that respects the
        # current request. A moved allocation invalidates the old block.
        cases = doubles = moved = exact = 0
        for n in range(11):
            data = bytes((255*i) % 256 for i in range(n))
            for cuts in range(1 << max(0, n-1)):
                ends = [i for i in range(1, n) if cuts & (1 << (i-1))] + ([n] if n else [])
                for initial in range(1, 6):
                    for relocate in (False, True):
                        cap, ptr = initial, 32
                        sp = 128
                        mem = bytearray(b'\x55' * (sp+8))
                        pos, pc = 0, 1498592
                        for end in ends+[n]:
                            self.assertEqual(pc, 1498592)
                            self.assertLess(pos, cap)
                            if end-pos > cap-pos:
                                break
                            mem[sp:] = (1498609).to_bytes(8, 'little')
                            chunk = data[pos:end]
                            mem[ptr+pos:ptr+end] = chunk
                            pos = end
                            self.assertEqual(mem[ptr:ptr+pos], data[:pos])
                            if not chunk:
                                self.assertEqual(self.target(1498677, 1), 1498690)
                                mem[sp:] = (1498697).to_bytes(8, 'little')
                                self.assertEqual(mem[ptr:ptr+n], data)
                                self.assertGreater(cap, n)
                                cases += 1
                                break
                            if pos != cap:
                                pc = self.target(1498686, 1)
                                continue
                            self.assertEqual(self.target(1498688, 1), 1498635)
                            mem[sp:] = (1498655).to_bytes(8, 'little')
                            old = mem[ptr:ptr+cap]
                            self.assertEqual(old, data[:pos])
                            if relocate:
                                mem[ptr:ptr+cap] = b'\xcc' * cap
                                ptr = 128-ptr
                                mem[ptr:ptr+cap] = old
                                moved += 1
                            cap *= 2
                            doubles += 1
                            exact += end == n
                            self.assertLessEqual(ptr+cap, sp)
                            self.assertEqual(mem[ptr:ptr+pos], data[:pos])
                            pc = self.target(1498664, 1)
        self.assertEqual(moved*2, doubles)
        self.assertGreater(exact, 0)
        # Every interior doubling boundary requires a cut. Every other
        # interior position is independently optional.
        expected = 0
        for cap in range(1, 6):
            for n in range(11):
                required = sum((cap << i) < n for i in range(n))
                expected += 2 * (1 << (max(0, n-1) - required))
        self.assertEqual(cases, expected)

    def test_source(self):
        cases = (
            ['B 77', 'B 244', 'B 255', 'B 230', 'B 177', 'B 199', 'B 229', 'B 192', 'B 182',
             'B 194', '++ testNew', '1494539', '1498635', '1134769', 'R14) <? halfModulus'],
            ['RDI = ptr', 'RSI = add cap cap', 'amount xs = U cap', 'halfModulus <= U cap',
             'readExecute 12', 'readExecute 15', '1498655', '1499656', '2633424'],
            ['(-74)', '962', 'RAX <> W 0', 'readExecute 5', 'readExecute 4'],
            ['regs req RDI) i', 'Below sp', 'readExecute 6', 'readExecute 10',
             '1499633', '2633392', 'RDX) = U cap', 'RAX) xs out'],
            ['2642696+b', 'amount ys <= U', 'amount input <', 'triple bits', '2633424'],
            ['pending = ys', 'suffix < n', 'readExecute 8', '1498697',
             'used input) result d', 'dmem d) result input'],
            ['2 * amount input', '1495782', '1499878', 'amount [x] <= U', 'Stream (sample'],
            ['B 195'], ['B 201'],
        )
        for file, group in zip(check.FILES+check.SHARED, cases):
            for old in group:
                changed = dict(self.src)
                self.assertIn(old, changed[file])
                changed[file] = changed[file].replace(old, old[:-1]+'?')
                with self.subTest(file=file, old=old), self.assertRaises(ValueError):
                    check.inspect(self.raw, self.ins, changed)
