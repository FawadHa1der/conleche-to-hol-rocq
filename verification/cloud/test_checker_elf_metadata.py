"""Metadata checks. Set X64_CHECKER_ELF for the complete pinned PIE comparison."""
import os
from pathlib import Path
import re
import struct
import tempfile
import unittest
from unittest.mock import patch

import checker_elf_metadata as meta


ELF = os.environ.get('X64_CHECKER_ELF')


def literal_bytes():
    source = meta.SOURCE.read_text(encoding='ascii')
    blocks = re.findall(r'Definition (\w+) : list byte := List.concat \[(.*?)\n\]\.', source, re.S)
    result = {}
    for name, body in blocks:
        groups = re.findall(r'map B \[([\d;\s]+)\]', body)
        result[name] = b''.join(bytes(map(int, group.split(';'))) for group in groups)
    return result


def changed(blob, offset, value, fmt='<Q'):
    copy = bytearray(blob)
    struct.pack_into(fmt, copy, offset, value)
    return bytes(copy)


class Metadata(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.slices = literal_bytes()
        cls.loads = meta.check_header(cls.slices['header'])
        cls.tags = meta.check_dynamic(cls.slices['dynamic'])

    def test_literal_round_trip(self):
        self.assertEqual({key: len(raw) for key, raw in self.slices.items()},
                         {'header': 680, 'dynamic': 416, 'relas': 840})
        self.assertEqual(meta.render(self.slices), meta.SOURCE.read_bytes())
        meta.check_relas(self.slices['relas'], self.tags, self.loads)
        self.assertEqual(meta.file_offset(self.loads, 0x16E53C, 1132694, 5), 0x16D53C)
        self.assertEqual(meta.file_offset(self.loads, 0x283FC0, 416, 6), 0x281FC0)

    def test_header_rejects_bad_identity_geometry_and_permissions(self):
        h = self.slices['header']
        for blob in (h[:-1], changed(h, 5, 2, '<B'), changed(h, 56, 10, '<H'),
                     changed(h, 64 + 3 * 56 + 4, 7, '<I'),  # writable text
                     changed(h, 64 + 3 * 56 + 8, 0x16BBD0),  # wrong file displacement
                     changed(h, 64 + 6 * 56 + 8, 0x281FC8),  # wrong PT_DYNAMIC
                     changed(h, 64 + 4 * 56 + 40, 0x2000)):  # overlapping loads
            with self.subTest(blob=meta.sha(blob)), self.assertRaises(ValueError):
                meta.check_header(blob)

    def test_dynamic_rejects_bad_tables(self):
        raw = self.slices['dynamic']
        for blob in (raw[:-16], changed(raw, 0, 7), changed(raw, 0, 36),  # duplicate / DT_RELR
                     changed(raw, 24, 0), changed(raw, 3 * 16 + 8, 0x7C8),
                     changed(raw, 5 * 16 + 8, 16), changed(raw, 7 * 16 + 8, 0x8A0),
                     changed(raw, 8 * 16 + 8, 600), changed(raw, 10 * 16 + 8, 17)):
            with self.subTest(blob=meta.sha(blob)), self.assertRaises(ValueError):
                meta.check_dynamic(blob)

    def test_rejects_unsupported_relocations(self):
        raw = self.slices['relas']
        for blob in (raw[:-1], changed(raw, 8, 5), changed(raw, 8, 6), changed(raw, 8, 8 + (1 << 32)),
                     changed(raw, 16, 0x300000), changed(raw, 3 * 24 + 8, 6 + (30 << 32)),
                     changed(raw, 9 * 24 + 16, 1)):
            with self.subTest(blob=meta.sha(blob)), self.assertRaises(ValueError):
                meta.check_relas(blob, self.tags, self.loads)

    def test_rejects_partial_overlaps_and_repeated_targets(self):
        raw = self.slices['relas']
        for addr in (meta.TEXT - 7, meta.END - 1, meta.DATA - 1, meta.DATA_END - 2):
            with self.subTest(addr=addr), self.assertRaisesRegex(ValueError, 'overlaps checker bytes'):
                meta.check_relas(changed(raw, 0, addr), self.tags, self.loads)
        for addr in (0x283FB8, 0x283FB1, 0x285287, 0x283FC0, 2**64 - 7):
            with self.subTest(addr=addr), self.assertRaises(ValueError):
                meta.check_relas(changed(raw, 0, addr), self.tags, self.loads)


@unittest.skipUnless(ELF, 'set X64_CHECKER_ELF to the validated binary')
class PinnedELF(unittest.TestCase):
    def test_exact_source_and_output(self):
        path = Path(ELF)
        raw = path.read_bytes()
        observed = literal_bytes()
        for name, offset, size in [('header', 0, 680), ('dynamic', 0x281FC0, 416), ('relas', 0x7C0, 840)]:
            self.assertEqual(raw[offset:offset + size], observed[name])
        report = meta.check(path)
        self.assertEqual(report['relocations_by_type'], {'6': 6, '7': 26, '8': 3})
        self.assertFalse(report['proof_acceptance'] or report['full_port_complete'])
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / meta.SOURCE.name
            self.assertEqual(meta.check(path, output), report)
            self.assertEqual(output.read_bytes(), meta.SOURCE.read_bytes())
            with self.assertRaises(FileExistsError):
                meta.check(path, output)

    def test_independent_hashes(self):
        raw = Path(ELF).read_bytes()
        for off, message in [(meta.TEXT_OFFSET, 'wrong checker text'), (meta.DATA, 'wrong checker rodata'),
                             (40, 'wrong header bytes'), (0x281FC8, 'wrong dynamic bytes'),
                             (0x7C0 + 16, 'wrong relas bytes')]:
            altered = changed(raw, off, raw[off] ^ 1, '<B')
            with self.subTest(offset=off):
                with self.assertRaisesRegex(ValueError, 'wrong checker ELF identity'):
                    meta.extract(altered)
                with patch.object(meta, 'ELF_SHA', meta.sha(altered)), self.assertRaisesRegex(ValueError, message):
                    meta.extract(altered)


if __name__ == '__main__':
    unittest.main()
