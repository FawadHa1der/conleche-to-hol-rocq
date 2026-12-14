"""Check the grouped witness sources without invoking Rocq."""
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

import checker_byte_chunks as chunks
import checker_byte_groups as groups


LAYOUT = Path(os.environ.get('X64_CHECKER_LAYOUT', chunks.DEFAULT_LAYOUT))


class PinnedSource(unittest.TestCase):
    def test_reject_wrong_source(self):
        plan = json.loads(chunks.read(groups.CHUNK_PLAN, groups.CHUNK_PLAN_SHA))
        self.assertTrue(plan['with_proof'])
        record = plan['modules'][0]
        empty = chunks.Chunk(0, 500, 0, 0, (), (), ())
        with self.assertRaisesRegex(ValueError, 'changed standalone source'):
            groups.render(0, [empty] * 10, [record] * 10)


@unittest.skipUnless(LAYOUT.is_dir(), 'set X64_CHECKER_LAYOUT to the eight checked layout tables')
class Grouped(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = json.loads(chunks.read(groups.CHUNK_PLAN, groups.CHUNK_PLAN_SHA))
        cls.prepared = chunks.prepare(LAYOUT)

    def test_reject_missing_reordered_or_modified(self):
        members = self.prepared[1][-3:]
        records = self.plan['modules'][-3:]
        for changed in (members[:-1], members[::-1], members[:1] * 3):
            with self.assertRaises(ValueError):
                groups.render(45, changed, records)
        for key in ('sha256', 'artifact', 'file', 'number'):
            wrong = deepcopy(records)
            wrong[1][key] = self.plan['modules'][0][key]
            with self.subTest(key=key), self.assertRaises(ValueError):
                groups.render(45, members, wrong)
        with patch.object(chunks, 'render', return_value=b'changed source'):
            with self.assertRaises(ValueError):
                groups.render(45, members, records)

    def test_all_groups_reconstruct_original_sources(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(chunks, 'prepare', return_value=self.prepared):
            output = Path(tmp) / 'witnesses'
            result = groups.generate(output)
            self.assertEqual(result, json.loads((output / 'manifest.json').read_bytes()))
            self.assertEqual(result['chunk_manifest_sha256'], groups.CHUNK_PLAN_SHA)
            self.assertEqual(result['tables_sha256'], self.plan['tables_sha256'])
            self.assertFalse(result['proof_acceptance'] or result['full_port_complete'])
            self.assertEqual(len(list(output.glob('*.v'))), 46)
            self.assertEqual(len(result['modules']), 46)
            self.assertEqual(sum(r['byte_count'] for r in result['modules']), 1132694)
            self.assertEqual(sum(r['directives'] for r in result['modules']), 226191)
            count = 0
            for i, record in enumerate(result['modules']):
                path = output / f'X64CheckerGroup{i:03d}.v'
                self.assertEqual(record['file'], path.name)
                raw = path.read_bytes()
                self.assertEqual(record['sha256'], chunks.sha(raw))
                header, body = raw.decode('ascii').split('\n\n', 1)
                self.assertIn(f'X64Parse X64Artifact{i:03d}.', header)
                self.assertIn('From ConLeche Require Import X64LinkedBlocks.', header)
                self.assertNotIn('Require Import', body)
                original = header.replace('From ConLeche Require Import X64LinkedBlocks.\n', '') + '\n\n'
                internal = re.findall(r'^Module (\w+)\.\n(.*?)\nDefinition linkedBlock := '
                                      r'X64LinkedBlocks.Block (chunk\d+) targets rows\.\nEnd \1\.$',
                                      body, re.M | re.S)
                self.assertEqual(len(internal), 3 if i == 45 else 10)
                names = []
                for name, chunk_body, parsed in internal:
                    self.assertEqual(name, f'X64CheckerBytes{count:04d}')
                    self.assertEqual(parsed, f'chunk{count:04d}')
                    self.assertEqual(chunks.sha((original + chunk_body).encode('ascii')),
                                     self.plan['modules'][count]['sha256'])
                    names.append(name)
                    count += 1
                self.assertEqual(names, record['members'])
                self.assertTrue(body.endswith(f'Definition blocks{i:03d} : list X64LinkedBlocks.block := [\n  '
                                              + ';\n  '.join(n + '.linkedBlock' for n in names) + '\n].\n'))
            self.assertEqual(count, 453)
            with self.assertRaises(FileExistsError):
                groups.generate(output)


if __name__ == '__main__':
    unittest.main()
