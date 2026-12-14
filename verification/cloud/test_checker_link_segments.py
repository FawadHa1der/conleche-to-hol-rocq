"""Verify summary composition and the concrete address against pinned tables."""
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

import checker_link_segments as link


LAYOUT = Path(os.environ.get('X64_CHECKER_LAYOUT', link.DEFAULT_LAYOUT))


class Segments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = json.loads(link.read(link.GROUP_PLAN, link.GROUP_SHA))
        cls.records = cls.plan['modules']
        cls.leaves = json.loads(link.read(link.groups.CHUNK_PLAN, link.groups.CHUNK_PLAN_SHA))['modules']

    def test_reject_gap_reordering_and_truncation(self):
        group, leaves = self.records[-1], self.leaves[-3:]
        wrong = deepcopy(leaves)
        wrong[1]['start_address'] += 1
        for case in (wrong, leaves[1:], leaves[::-1]):
            with self.assertRaises(ValueError):
                link.segment(group, case)
        with self.assertRaises(ValueError):
            link.segment(dict(group, byte_count=0), leaves)

    def test_exact_leaf_order_and_span(self):
        rows = b''.join(link.segment(g, self.leaves[g['first']:g['last'] + 1])
                        for g in self.records).decode('ascii')
        leaves = re.findall(r'Lemma one(\d+) : Segment 1500476 (\d+) (\d+) '
                            r'\[X64CheckerBytes(\d+)\.linkedBlock\]', rows)
        self.assertEqual(len(leaves), 453)
        pos = 1500476
        for i, (tag, lo, hi, block) in enumerate(leaves):
            self.assertEqual(tag, f'{i:04d}')
            self.assertEqual(block, tag)
            self.assertEqual(int(lo), pos)
            pos += self.leaves[i]['byte_count']
            self.assertEqual(int(hi), pos)
        self.assertEqual(pos, 2633170)
        for suffix in ('labelOffsets', 'targetOffsets', 'linkedBlock'):
            names = re.findall(r'X64CheckerBytes(\d+)\.' + suffix, rows)
            self.assertEqual(sorted(map(int, names)), sorted(list(range(453)) * (2 if suffix == 'linkedBlock' else 3)))
        self.assertEqual([int(s) for s in re.findall(r'\.bytes_checked_(\d+)', rows)], list(range(453)))

    @unittest.skipUnless(LAYOUT.is_dir(), 'requires pinned layout tables')
    def test_full_generation(self):
        with tempfile.TemporaryDirectory() as temp:
            dest = Path(temp) / 'fresh'
            result = link.generate(dest, layout=LAYOUT)
            self.assertEqual(result, json.loads((dest / 'manifest.json').read_bytes()))
            self.assertEqual(len(result['modules']), 47)
            self.assertFalse(result['proof_acceptance'] or result['full_port_complete'])
            self.assertEqual(result['text_sha256'], link.sha((LAYOUT / 'text.bin').read_bytes()))
            for name, digest in result['modules'].items():
                self.assertEqual(link.sha((dest / name).read_bytes()), digest)
            whole = (dest / 'X64CheckerLink.v').read_text()
            for stem in ('blocks', 'group', 'defs', 'refs'):
                self.assertEqual([int(s) for s in re.findall(r'\b' + stem + r'(\d+)\b', whole)],
                                 list(range(46)))
            self.assertIn('"ca_start"%string = W 1675062.', whole)
            self.assertIn('map parsedChunk checkerBlocks = checkerChunks.', whole)
            self.assertIn('linked checkerDefinitions checkerReferences = true.', whole)
            with patch.object(link.groups, 'generate', return_value=self.plan):
                with self.assertRaises(FileExistsError):
                    link.generate(dest, layout=LAYOUT)
                with patch.object(link, 'ENTRY_OFFSET', 0), self.assertRaisesRegex(ValueError, 'ca_start'):
                    link.generate(layout=LAYOUT)


if __name__ == '__main__':
    unittest.main()
