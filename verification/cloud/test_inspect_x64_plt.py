"""Mutate the two PLT jumps, relocation records and dynamic imports after authentication."""
import os
from pathlib import Path
import unittest

import inspect_x64_plt as check


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the authenticated image')
class PLTTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = Path(os.environ['X64_CHECKER_ELF']).read_bytes()
        cls.loads = check.meta.check_header(check.meta.extract(cls.raw)['header'])
        root = Path(os.environ.get('X64_PLT_SOURCES',check.meta.SOURCE.parent))
        cls.image = (root/'X64PLTImage.v').read_text(encoding='ascii')
        cls.symbols = (root/'X64PLTSymbols.v').read_text(encoding='ascii')

    def inspect(self, raw=None, image=None, symbols=None):
        return check.inspect(raw or self.raw, self.loads, image or self.image, symbols or self.symbols)

    def mutate(self, pos, size):
        raw = bytearray(self.raw)
        for address in range(pos,pos+size):
            raw[address] ^= 1
            with self.subTest(address=address), self.assertRaises(ValueError):
                self.inspect(raw)
            raw[address] ^= 1

    def test_imports(self):
        result = self.inspect()
        self.assertEqual(result['linkage']['puts']['got'], 2642560)
        self.assertEqual(result['linkage']['printf']['got'], 2642472)
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])

    def test_jumps_and_relocations(self):
        for va, slot, row, ident, name in check.ENTRIES.values():
            self.mutate(va-4096,6)
            self.mutate(2200+24*row,24)
            self.mutate(744+24*ident,24)

    def test_versions_and_names(self):
        for pos,size in [(1498,2),(1522,2),(1524,32),(1822,7),(1921,5),(1926,10),(1936,12)]:
            self.mutate(pos,size)

    def test_source(self):
        for old,new in [('B 218','B 219'),('2629360','2629361'),('2642472 7 17','2642472 7 18')]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                self.inspect(image=self.image.replace(old,new))
        for old,new in [('B 186','B 187'),('B 117','B 118'),('1498 versionIndex','1499 versionIndex'),
                        ('1936 glibc225','1937 glibc225')]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                self.inspect(symbols=self.symbols.replace(old,new))


if __name__ == '__main__':
    unittest.main()
