"""No proof tools, build access, or execution. Check archived receipt and static trial."""
from pathlib import Path
import re
import unittest
import focus568 as f


class Focus(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data, cls.pins, cls.trial = f.prepare()
        payload = cls.data.decode()
        cls.proofs = payload[payload.index('let proof568_0'):]
        cls.events = []
        for line in cls.trial['expected_markers']:
            cls.events.append(line)
            if line.startswith('F568_TRY '):
                n = f.candidate.NAMES.index(line.split()[1])
                label = next(s for s in cls.trial['labels'] if s.startswith(f'{n}.'))
                cls.events.extend(['S568_BEGIN ' + label, 'S568_RETURN ' + label + ' 0'])

    def test_pins(self):
        self.assertEqual(f.digest(self.data), f.TRIAL)
        self.assertEqual(sum(self.trial['declaration_counts'].values()), 848)
        self.assertEqual(len(self.trial['labels']), 21)
        for k, v in self.pins.items():
            self.assertFalse(Path(k).is_relative_to(f.NATIVE) and not Path(k).is_relative_to(f.HERE.parent))
            self.assertEqual(f.sha(k), v)
        self.assertEqual(self.trial['candidate']['statements_changed'], 0)
        self.assertEqual(self.trial['registry_credit'], 0)
        self.assertIs(self.trial['proof_acceptance'], False)
        self.assertIs(self.trial['full_port_complete'], False)

    def test_archive_only(self):
        pins = self.pins.copy()
        self.assertEqual(f.toolchain(pins)['path'], '/usr/bin/env')
        self.assertEqual(len(pins) - len(self.pins), 1462)
        self.assertTrue(all(not Path(p).is_relative_to(f.NATIVE) or
                            Path(p).relative_to(f.NATIVE).parts[0] in
                            ('opam', 'hol-linux-core-build-v3', 'recovery') for p in pins))

    def test_original_propositions_and_no_stubs(self):
        plain = f.src.LITERAL.sub(' ', self.data.decode())
        self.assertNotRegex(plain, r'\b(?:new_axiom|new_constant|mk_thm|CHEAT_TAC|Obj|Marshal|admit)\b')
        self.assertEqual(plain.count('new_inductive_definition'), 1)
        self.assertEqual(self.proofs.count('prove ('), 5)
        _, matches, meta = f.source({})
        for m in matches:
            expected = chr(96) + m[2].decode() + chr(96)
            self.assertEqual(self.proofs.count(expected), 2)
        for label in self.trial['labels']:
            self.assertEqual(self.proofs.count('step568 "' + label + '"'), 1)
        for i in range(5):
            term = self.proofs.split('let proof568_')[i + 1]
            blank = f.src.LITERAL.sub('', term)
            for a, b in [('(', ')'), ('[', ']')]:
                self.assertEqual(blank.count(a), blank.count(b), i)

    def test_exact_markers(self):
        f.check_trace(self.events, self.trial)
        for bad in [self.events[:-1], self.events[1:], self.events[::-1],
                    ['F568_RELATION_OK'] + self.events,
                    [s for s in self.events if not s.startswith('S568_')],
                    [s for s in self.events if not s.startswith('S568_RETURN')]]:
            with self.assertRaises(ValueError):
                f.check_trace(bad, self.trial)

    def test_failures_rejected(self):
        for extra in ['F568_FAIL x', 'F568_BLOCKED y', 'S568_FAILED x', 'S568_BEGIN missing',
                      'S568_RETURN ' + self.trial['labels'][1] + ' 0']:
            with self.assertRaises(ValueError):
                f.check_trace(self.events + [extra], self.trial)
        with self.assertRaises(ValueError):
            f.instrument(3, 'ALL_TAC', [])


if __name__ == '__main__':
    unittest.main()
