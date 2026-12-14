"""Layout regressions. Set X64_CHECKER_ELF for the complete pinned census."""
import json
import os
from pathlib import Path
import struct
import tempfile
import unittest

import inspect_x64_checker_layout as check


ELF = os.environ.get('X64_CHECKER_ELF')
START = check.TEXT


class Matching(unittest.TestCase):
    def test_operand_conventions(self):
        examples = [
            ('movq $-9223372036854775808, %rax', 'movabsq $0x8000000000000000,%rax'),
            ('movq $-1, %r13', 'movq $0xffffffffffffffff,%r13'),
            ('movq $0, 42976(%r8)', 'movq $0x0,0xa7e0(%r8)'),
            ('movl 4(%rdx,%rax,8), %eax', 'movl 0x4(%rdx,%rax,8),%eax'),
            ('lea (%r13,%rdi,1), %rax', 'leaq 0x0(%r13,%rdi,1),%rax'),
            ('lea -8(%r11), %rax', 'leaq -0x8(%r11),%rax'),
            ('imulq $3, %rax', 'imulq $0x3,%rax,%rax'),
            ('shlq $1, %rax', 'shlq $1,%rax'),
            ('shrq %cl, %r8', 'shrq %cl,%r8'),
            ('cmovne %rbx, %rax', 'cmovneq %rbx,%rax'),
            ('ret', 'retq'),
        ]
        for src, dst in examples:
            mnemonic, _, args = src.partition(' ')
            self.assertEqual(check.att(mnemonic, args), dst.split())

    def test_rejects_other_forms(self):
        for src in ['nop', 'movq %eax, %ebx', 'movl %rax, (%rcx)', 'addq $2147483648, %rdi',
                    'movq $9223372036854775808, %rdi', 'movq $-9223372036854775809, %rdi',
                    'movq $01, %rax', 'movq $0, (%rip)', 'movq (%rax,%rsp,8), %rbx',
                    'movq (%rax,%rbx,3), %rcx', 'shrq $64, %rbx', 'lea 3(%rax), %eax',
                    'ret $1', 'cmpq (%rdx), (%r11)']:
            with self.subTest(source=src), self.assertRaises(ValueError):
                check.att(src.partition(' ')[0], src.partition(' ')[2])

    def test_data(self):
        lines = ['.section .rodata', '.globl ca_a', '.globl ca_b',
                 'ca_a: .quad -1', 'ca_b: .byte 255, 0, 42']
        data = b'\xff' * 9 + b'\x00*'
        names, _ = check.read_data(lines, data)
        self.assertEqual(names, {'ca_a': check.DATA, 'ca_b': check.DATA + 8})
        for changed, blob in [(lines, data[:-1]), (lines, data + b'!'),
                              (lines[:-1] + ['ca_b: .byte 255, 0, 256'], data),
                              (lines + ['ca_b: .byte 255'], data + b'\xff'),
                              (lines + ['.align 4'], data)]:
            with self.assertRaises(ValueError):
                check.read_data(changed, blob)


class Layout(unittest.TestCase):
    def setUp(self):
        self.source = ['ca_test:', 'jmp .Lca_second', '.Lca_first:', '.Lca_second:',
                       'movq $-1, %rax', 'jb ca_test', 'call .Lca_first', 'ret']
        self.symbols = {'ca_test': START}
        self.rows = [
            (START, bytes.fromhex('eb00'), ['jmp', f'{START + 2:x}', '<ca_test+0x2>']),
            (START + 2, bytes.fromhex('48c7c0ffffffff'), ['movq', '$0xffffffffffffffff,%rax']),
            (START + 9, bytes.fromhex('72f5'), ['jb', f'{START:x}', '<ca_test>']),
            (START + 11, bytes.fromhex('e8f2ffffff'), ['callq', f'{START + 2:x}', '<ca_test+0x2>']),
            (START + 16, b'\xc3', ['retq']),
        ]
        self.image = b''.join(raw for _, raw, _ in self.rows)

    def test_aliases_and_backward_targets(self):
        report, tables = check.layout(self.source, self.image, iter(self.rows), self.symbols)
        self.assertEqual((report['instructions'], report['labels'], report['alias_labels']), (5, 3, 1))
        self.assertEqual(tables['widths.u8'], bytes([0, 2, 0, 0, 7, 2, 5, 1]))
        self.assertEqual(struct.unpack('<9I', tables['offsets.u32le']), (0, 0, 2, 2, 2, 9, 11, 16, 17))
        self.assertEqual(tables['transfers.tsv'].decode().splitlines()[1:], [
            '1\t0\tjmp\t.Lca_second\t0\t3\t4\t2', '5\t9\tjb\tca_test\t-11\t0\t1\t0',
            '6\t11\tcall\t.Lca_first\t-14\t2\t4\t2'])

    def test_near_conditional_branch(self):
        self.assertEqual(check.transfer('jb', 'ca_test', START + 128, bytes.fromhex('0f827affffff'),
                                        ['jb', f'{START:x}', '<ca_test>'], self.symbols),
                         (-134, START))

    def test_layout_rejects_mutations(self):
        for i, source in [(1, 'jmp ca_test'), (2, '.Lca_second:'), (3, '.Lca_other:'),
                          (4, 'movq $0, %rax'), (4, 'movq $-1, %rbx'), (5, 'jbe ca_test')]:
            changed = self.source.copy()
            changed[i] = source
            with self.subTest(source=source), self.assertRaises(ValueError):
                check.layout(changed, self.image, iter(self.rows), self.symbols)
        for rows in (self.rows[:-1], self.rows[1:], self.rows + self.rows[-1:]):
            with self.assertRaises(ValueError):
                check.layout(self.source, self.image, iter(rows), self.symbols)
        for i in range(len(self.image)):
            image = bytearray(self.image)
            image[i] ^= 1
            with self.assertRaises(ValueError):
                check.layout(self.source, image, iter(self.rows), self.symbols)

    def test_rejects_bad_opcode_displacement_or_annotation(self):
        address, original, op = self.rows[2]
        for raw, decoded in [(b'\x73\xf5', op), (b'\x72\xf4', op), (b'\x72\xf5\x00', op),
                             (original, ['jb', f'{START:x}', '<ca_test+0x1>']),
                             (original, ['jb', f'{START + 1:x}', '<ca_test>'])]:
            with self.assertRaises(ValueError):
                check.transfer('jb', 'ca_test', address, raw, decoded, self.symbols)


@unittest.skipUnless(ELF, 'set X64_CHECKER_ELF to verify the full checker')
class ActualChecker(unittest.TestCase):
    def test_all_directives(self):
        with tempfile.TemporaryDirectory() as temp:
            out = Path(temp) / 'layout'
            report = check.check(Path(ELF), output=out)
            self.assertEqual(report, json.loads((out / 'receipt.json').read_text()))
            self.assertFalse(report['proof_acceptance'] or report['full_port_complete'])
            for name, digest in check.TABLE_SHA.items():
                self.assertEqual(check.sha((out / name).read_bytes()), digest)
            self.assertEqual((report['instructions'], report['labels'], report['alias_labels'],
                              report['text_bytes'], report['transfers'], report['rodata_symbols']),
                             (206894, 19297, 5034, 1132694, 39698, 12))
            self.assertEqual((report['widths']['11'], report['widths']['12'],
                              report['instructions_over_ten_bytes'], report['wide_negative_immediates']),
                             (206, 136, 342, 686))
            # Check the compact tables against every original source position,
            # including consecutive labels and the final address sentinel.
            source = check.ASSEMBLY.read_text().splitlines()[7:226198]
            widths = (out / 'widths.u8').read_bytes()
            offsets = struct.unpack('<226192I', (out / 'offsets.u32le').read_bytes())
            self.assertEqual(len(widths), len(source))
            self.assertEqual((offsets[0], offsets[-1]), (0, 1132694))
            for k, line in enumerate(source):
                self.assertEqual(widths[k] == 0, line.endswith(':'))
                self.assertEqual(offsets[k + 1] - offsets[k], widths[k])
            code = (out / 'text.bin').read_bytes()
            for edge in (out / 'transfers.tsv').read_text().splitlines()[1:]:
                k, start, kind, label, displacement, label_k, dest_k, dest = edge.split('\t')
                i, j, target = int(k), int(label_k), int(dest_k)
                self.assertEqual(source[i], kind + ' ' + label)
                self.assertEqual(source[j], label + ':')
                self.assertEqual(offsets[i], int(start))
                self.assertEqual((offsets[j], offsets[target]), (int(dest), int(dest)))
                self.assertGreater(widths[target], 0)
                end = offsets[i + 1]
                width = 1 if widths[i] == 2 else 4
                delta = int.from_bytes(code[end - width:end], 'little', signed=True)
                self.assertEqual(delta, int(displacement))
                self.assertEqual(end + delta, offsets[target])


if __name__ == '__main__':
    unittest.main()
