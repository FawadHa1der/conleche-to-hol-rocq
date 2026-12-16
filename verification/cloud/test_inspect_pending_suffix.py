import unittest

import inspect_pending_suffix as check


class Suffix(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source, cls.writes, cls.calls = check.inputs()

    def test_writers(self):
        result = check.inspect(self.source, self.writes, self.calls)
        self.assertEqual(result['functions'], 1819)
        self.assertEqual(result['calls_including_root']['par_compact'], 62)
        self.assertEqual({name: len(group) for name, group in result['erec_writers'].items()},
                         {'par_compact': 0, 'install_decl_step': 39, 'and_pin_ok': 11,
                          'check_decl': 25, 'check_value_group': 0})
        self.assertFalse(result['proof_acceptance'])

    def test_compact_calls(self):
        for bad in (self.calls['par_compact'] - {'fz_60'},
                    self.calls['par_compact'] | {'check_decl'}):
            with self.assertRaisesRegex(ValueError, 'compaction calls'):
                check.inspect(self.source, self.writes, {**self.calls, 'par_compact': bad})

    def test_extra_writes(self):
        for name, array in [('fz_0', 1), ('fz_30', 136), ('par_compact', 137),
                            ('check_value_group', 136)]:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'unexpected .* write'):
                check.inspect(self.source, {**self.writes, name: self.writes[name] | {array}}, self.calls)

    def test_claims(self):
        for text in ('fz_59', 'arrayProgramSafeb 136', 'arrayProgramSafeb 1 '):
            with self.subTest(text=text), self.assertRaises(ValueError):
                check.inspect(self.source.replace(text, 'gone'), self.writes, self.calls)
