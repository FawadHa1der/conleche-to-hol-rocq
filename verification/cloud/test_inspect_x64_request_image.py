"""Static reconstruction and negative cases for the request image."""
import json
import os
from pathlib import Path
import unittest

import inspect_x64_request_image as image


class Source(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pieces = Path(os.getenv('X64_REQUEST_PIECES', image.PIECES))
        cls.sparse = cls.pieces.with_name('X64ELFSparse.v').read_text()
        cls.linked = cls.pieces.with_name('AguaLELFRequestImage.v').read_text()

    def test_overlay(self):
        image.verify_overlay(self.sparse, self.linked)
        for old, new in (('12400', '12401'), ('putSlice a bs', 'putSlice a []'),
                         ('ByOffset.sort xs', 'xs'), ('1496380', '1496381')):
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, 'overlay shape'):
                image.verify_overlay(self.sparse.replace(old, new), self.linked)
        with self.assertRaisesRegex(ValueError, 'linked file'):
            image.verify_overlay(self.sparse, self.linked.replace('other checkerText', 'other []'))

    def test_piece_syntax(self):
        src = image.compact(self.pieces.read_text())
        for group, size in (('code', 7), ('import', 11), ('format', 7)):
            self.assertEqual(len(image.definitions(src, group)), size)
        for old, new, group in (('mainCall', 'mainCall ++ []', 'code'),
                                ('terminated acceptText', 'acceptText', 'format')):
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, 'unexpected piece'):
                image.definitions(src.replace(old, new), group)


@unittest.skipUnless(os.getenv('X64_CHECKER_ELF') and os.getenv('X64_CHECKER_GROUPS'),
                     'requires the pinned ELF and grouped witnesses')
class Artifact(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.elf = Path(os.environ['X64_CHECKER_ELF'])
        cls.groups = Path(os.environ['X64_CHECKER_GROUPS'])
        cls.upstream = Path(os.getenv('CON_AGUA', '/workspace/upstream-con-agua'))
        cls.pieces = Path(os.getenv('X64_REQUEST_PIECES', image.PIECES))
        cls.src = cls.pieces.read_text()
        cls.raw = cls.elf.read_bytes()
        cls.records = image.collect(cls.raw, cls.upstream, cls.src)
        c = image.content
        plan = json.loads(c.pinned(c.PLAN, c.PLAN_SHA))
        cls.fixed = dict(c.read_metadata(), text=c.read_text(cls.groups, plan))

    def test_image(self):
        result = image.check(self.elf, self.groups, self.upstream, self.pieces)
        self.assertEqual(result['rebuilt_sha256'], image.meta.ELF_SHA)
        self.assertEqual(result['sparse_pieces'], 345)
        self.assertEqual(result['sparse_bytes'], 10506)
        self.assertEqual(result['fixed_bytes'], 1134630)
        self.assertEqual(result['unchanged_background_bytes'], 1566568)
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])

    def test_every_piece(self):
        for i, (pos, name, data) in enumerate(self.records):
            records = self.records.copy()
            records[i] = pos, name, data[:-1] + bytes([data[-1] ^ 1])
            with self.subTest(piece=name), self.assertRaisesRegex(ValueError, 'byte mismatch'):
                image.rebuild(self.raw, records, self.fixed)

    def test_placement(self):
        for pos, reason in ((1494953, 'overlap'), (12400, 'reserved area'),
                            (1496380, 'reserved area'), (1984, 'reserved area')):
            records = self.records.copy()
            records[0] = pos, 'bad', self.raw[pos:pos+1]
            with self.subTest(pos=pos), self.assertRaisesRegex(ValueError, reason):
                image.rebuild(self.raw, records, self.fixed)
        with self.assertRaisesRegex(ValueError, 'piece count'):
            image.rebuild(self.raw, self.records[1:], self.fixed)

    def test_fixed_and_pins(self):
        for pos in (0, 1984, 12400, 1454307, 1496380, 2629073, 2629568):
            raw = bytearray(self.raw)
            raw[pos] ^= 1
            with self.subTest(pos=pos), self.assertRaises(ValueError):
                image.rebuild(bytes(raw), self.records, self.fixed)

    def test_group_order(self):
        c = image.content
        plan = json.loads(c.pinned(c.PLAN, c.PLAN_SHA))
        link = (self.groups / 'X64CheckerLink.v').read_text()
        with self.assertRaisesRegex(ValueError, 'checker group order'):
            image.verify_text_order(self.groups, plan, link.replace('blocks000', 'blocks001'))
        plan['modules'][0]['members'].reverse()
        with self.assertRaisesRegex(ValueError, 'block order'):
            image.verify_text_order(self.groups, plan, link)

    def test_wrong_row_and_offsets(self):
        for old, new in (('4 * Z.of_nat i', '8 * Z.of_nat i'), ('rowPieces 0', 'rowPieces 1'),
                         ('1494802', '1494803'), ('1152', '1153'), ('10639', '10640')):
            with self.subTest(old=old), self.assertRaises(ValueError):
                records = image.collect(self.raw, self.upstream, self.src.replace(old, new))
                image.rebuild(self.raw, records, self.fixed)


if __name__ == '__main__':
    unittest.main()
