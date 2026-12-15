"""Check transcription and the pinned reason codes without running any prover."""
from pathlib import Path
import re
import tempfile
import unittest

import checker_verdict_data as data


REPO = Path(__file__).resolve().parents[2]
SOURCE = REPO / 'rocq' / data.SOURCE
UPSTREAM = REPO.parent / 'upstream-con-agua'


class Transcription(unittest.TestCase):
    def test_stale_pin(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            stale = root / data.NAMES
            stale.parent.mkdir(parents=True)
            stale.write_bytes(b'')
            with self.assertRaisesRegex(ValueError, 'SHA256 mismatch'):
                data.generate(root)

    def test_bad_names(self):
        for value in ['[]', '["test"]', '[1]', '["a", "b"]']:
            with self.assertRaises(ValueError):
                data.names(f'def nvFns : List L.FnName := {value} end L.Checker')

    def test_name_syntax_and_duplicates(self):
        for name in ['f0', 'bad-name', 'f(*', 'a b', 'λ']:
            names = [f'"f{i}"' for i in range(1519)] + [f'"{name}"']
            text = 'def nvFns : List L.FnName := [' + ','.join(names) + '] end L.Checker'
            with self.assertRaisesRegex(ValueError, 'unexpected nvFns literal'):
                data.names(text)

    def test_reason_numbering(self):
        rows = [f'R_{i}\t{["other", "reject", "decline"][i % 3]}\tvalue' for i in range(1, 160)]
        expected = [i % 3 for i in range(160)]
        self.assertEqual(data.tags('\n# ignored\n' + '\n'.join(rows)), expected)
        for invalid in ['R_LAST\tunknown\tmessage', 'R_1\tother\ta', 'R_X\tdecline\t', '']:
            with self.assertRaises(ValueError):
                data.tags('\n'.join(rows[:-1] + [invalid]))


@unittest.skipUnless(UPSTREAM.is_dir(), 'needs the pinned con-agua sibling')
class NativeInputs(unittest.TestCase):
    def test_checked_in_file(self):
        self.assertEqual(SOURCE.read_bytes(), data.generate(UPSTREAM))

    def test_all_names_in_order(self):
        raw = (UPSTREAM / data.NAMES).read_text()
        names = re.findall(r'"(\w+)"', raw)
        self.assertEqual(len(names), 1520)
        self.assertEqual(re.findall(r'"(\w+)"', SOURCE.read_text()), names)

    def test_all_declared_reason_codes(self):
        table = (UPSTREAM / data.REASONS).read_text()
        identifiers = [line.split('\t')[0] for line in table.splitlines() if line.startswith('R_')]
        body = SOURCE.read_text().split('Definition reasonTags : list Z :=')[1]
        tags = list(map(int, re.findall(r'\d+', body)))
        self.assertEqual(len(tags), 160)
        self.assertEqual(tags[0], 0)
        lean = (UPSTREAM / 'ConAgua/Arena/Reasons.lean').read_text()
        declared = re.findall(r'^abbrev (R_\w+) : L.Word := (\d+)$', lean, re.M)
        self.assertEqual(len(declared), 159)
        self.assertEqual(declared, [(name, str(4*i + tags[i]))
                                    for i, name in enumerate(identifiers, 1)])


if __name__ == '__main__':
    unittest.main()
