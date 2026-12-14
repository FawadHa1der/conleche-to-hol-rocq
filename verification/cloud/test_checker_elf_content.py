"""Malformed literal, slice and exact PIE comparison tests."""
import os
from pathlib import Path
import unittest

import check_checker_elf_content as content


class Content(unittest.TestCase):
    def test_strict_rows(self):
        def rows(value):
            source = ('Definition rows : list (list byte) := List.concat [\n  [\n    '
                      + value + '\n  ]\n].\n')
            return list(content.read_rows(source))

        self.assertEqual(rows('[];\n    map B [0;255]'), [b'', b'\0\xff'])
        for value in ('map B [256]', 'map B [00]', 'map B [1+1]', '[];[]', 'map B []',
                      'map B [' + ';'.join(['1'] * 16) + ']', '[]\n  ];\n  [\n    []'):
            with self.subTest(value=value), self.assertRaises(ValueError):
                rows(value)

    def test_exact_file_positions(self):
        raw = bytes(2711704)
        slices = {name: bytes(size) for name, size in content.LENGTH.items()}
        content.compare(raw, slices)
        for name, offset in content.OFFSET.items():
            for i in (offset, offset + content.LENGTH[name] - 1):
                with self.subTest(position=i), self.assertRaisesRegex(ValueError, 'different ' + name):
                    content.compare(raw[:i] + b'\1' + raw[i + 1:], slices)
        with self.assertRaises(ValueError):
            content.compare(raw[:-1], slices)

    def test_metadata(self):
        tables = content.read_metadata()
        self.assertEqual(set(tables), {'header', 'dynamic', 'relas'})
        for name, data in tables.items():
            self.assertEqual(len(data), content.LENGTH[name])

    @unittest.skipUnless(os.getenv('X64_CHECKER_ELF') and os.getenv('X64_CHECKER_GROUPS'),
                         'requires the pinned ELF and grouped witnesses')
    def test_binary(self):
        report = content.inspect(Path(os.environ['X64_CHECKER_ELF']), Path(os.environ['X64_CHECKER_GROUPS']))
        self.assertEqual(report['compared_bytes'], 1134630)
        self.assertFalse(report['full_port_complete'] or report['proof_acceptance'])


if __name__ == '__main__':
    unittest.main()
