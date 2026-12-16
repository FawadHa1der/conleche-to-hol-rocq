"""Static mutation tests for the whole-file correspondence."""
from pathlib import Path
import os
from tempfile import TemporaryDirectory
import unittest

from inspect_x64_whole_guard import check, content


@unittest.skipUnless(os.getenv('X64_CHECKER_ELF') and os.getenv('X64_CHECKER_GROUPS'),
                     'requires the pinned ELF and grouped witnesses')
class WholeGuard(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.elf = Path(os.environ['X64_CHECKER_ELF'])
        cls.groups = Path(os.environ['X64_CHECKER_GROUPS'])
        cls.upstream = Path(os.environ.get('CON_AGUA', '/workspace/upstream-con-agua'))
        cls.module = Path(os.environ.get('X64_GUARD_MODULE', content.LITERALS.with_name('AguaLELFWholeImage.v')))

    def test_identity(self):
        result = check(self.elf, self.groups, self.upstream, self.module)
        self.assertEqual(result['elf_sha256'], result['rebuilt_sha256'])
        self.assertEqual(result['file_bytes'], 2711704)
        self.assertEqual(result['gap_bytes'], 731)
        self.assertEqual(result['relocation_stores'], 35)
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])

    def test_wrong_file(self):
        raw = bytearray(self.elf.read_bytes())
        with TemporaryDirectory() as temp:
            target = Path(temp) / 'changed.elf'
            for off in (0, 1984, 12400, 1494948, 1494953, 1494981, 1495711, 1495712,
                        1495730, 1496380, 2629073, 2629568, 2711703):
                with self.subTest(offset=off):
                    raw[off] ^= 1
                    target.write_bytes(raw)
                    raw[off] ^= 1
                    with self.assertRaisesRegex(ValueError, 'wrong checker ELF identity'):
                        check(target, self.groups, self.upstream, self.module)

    def test_wrong_definition(self):
        src = self.module.read_text(encoding='ascii')
        with TemporaryDirectory() as temp:
            target = Path(temp) / 'changed.v'
            for old in ('12400', '1441908', '1494981', '731', '1494948', '1494953', '1495712'):
                with self.subTest(token=old):
                    target.write_text(src.replace(old, str(int(old)+1)), encoding='ascii')
                    with self.assertRaisesRegex(ValueError, 'missing or ambiguous'):
                        check(self.elf, self.groups, self.upstream, target)


if __name__ == '__main__':
    unittest.main()
