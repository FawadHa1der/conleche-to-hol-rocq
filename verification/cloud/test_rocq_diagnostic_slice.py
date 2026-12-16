import io
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from rocq_dependencies import plan
from rocq_diagnostic_slice import diagnostic, main, select
from rocq_plan_delta import encode, unpack


class SliceTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        src = self.root / 'rocq'
        src.mkdir()
        for name, deps in [('Core', ''), ('Word', ''), ('Heavy', 'Core'),
                           ('Side', 'Word'), ('Data', 'Word'), ('Paths', 'Data'),
                           ('Link', 'Heavy Paths'), ('Return', 'Link Side')]:
            text = 'From ConLeche Require Import ' + deps + '.' if deps else 'Check Type.'
            (src / (name + '.v')).write_text(text)
        self.before = encode(plan(['Return'], self.root))
        (src / 'Word.v').write_text('Check Set.')
        self.after = encode(plan(['Return'], self.root))

    def test_transitive_both_ways_across_shared_dependency(self):
        full, small, later = diagnostic(self.before, ['Return'], ['Heavy'], root=self.root)
        self.assertEqual(small['targets'], ['Paths', 'Side'])
        self.assertEqual(small['order'], ['Word', 'Data', 'Paths', 'Side'])
        self.assertEqual(later, ['Link', 'Return'])
        self.assertEqual(encode(full), self.after)

    def test_multiple_deferrals(self):
        self.assertEqual(select(self.before, self.after, ['Core', 'Data']),
                         (['Side'], ['Data', 'Link', 'Paths', 'Return']))

    def test_addition_without_dependency_change(self):
        old = encode(plan(['Heavy'], self.root))
        self.assertEqual(select(old, self.after, ['Heavy']),
                         (['Paths', 'Side'], ['Link', 'Return']))

    def test_unsuitable_selection_rejected(self):
        for old, skip in [(self.after, ['Heavy']), (self.before, ['Unknown']),
                          (self.before, ['Word']), (self.before, [])]:
            with self.subTest(skip=skip), self.assertRaises(ValueError):
                select(old, self.after, skip)

    def test_reject_claimed_or_unordered(self):
        for change, error in [({'proof_acceptance': True}, ValueError),
                              ({'full_port_complete': True}, ValueError),
                              ({'order': json.loads(self.after)['order'][::-1]}, RuntimeError)]:
            with self.assertRaises(error):
                select(self.before, encode({**json.loads(self.after), **change}), ['Core'])

    def test_reject_changed_file_between_passes(self):
        new = plan(['Paths', 'Side'], self.root)
        new['modules']['Word']['sha256'] = '0' * 64
        with patch('rocq_diagnostic_slice.plan', side_effect=[json.loads(self.after), new]):
            with self.assertRaisesRegex(ValueError, 'sources changed'):
                diagnostic(self.before, ['Return'], ['Core'])

    def test_command_and_delta(self):
        old, out = self.root / 'old', self.root / 'delta'
        old.write_bytes(self.before)
        expected = plan(['Paths', 'Side'], self.root)
        with patch('sys.argv', ['slice', str(old), str(old), str(out), '--target', 'Return',
                                '--defer', 'Core']), patch('sys.stdout', new=io.StringIO()), \
                patch('rocq_diagnostic_slice.plan', side_effect=[json.loads(self.after), expected]):
            main()
        result, pins = unpack(self.before, json.loads(out.read_bytes()))
        self.assertEqual(json.loads(result), expected)
        self.assertEqual(set(json.loads(pins)), set(expected['order']))
