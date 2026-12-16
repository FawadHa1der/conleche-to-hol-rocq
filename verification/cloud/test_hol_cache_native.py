"""Source-only stability tests for diagnose_hol_cache_native. Never calls HOL."""
from copy import deepcopy
import hashlib
import re
import unittest
from unittest.mock import patch

import diagnose_hol_cache_native as diag


class CacheNative(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows, cls.plan, cls.providers = diag.source_plan({})
        with patch.object(diag.arithmetic, 'run_trial', side_effect=AssertionError('execution forbidden')):
            cls.pins, cls.units, cls.trial = diag.prepare()
            _, cls.traced, cls.traced_trial = diag.prepare(trace=True)
        cls.originals = {unit: diag.provider(unit, cls.providers, {}) for unit in diag.TARGETS}

    def test_order_once(self):
        expected = ['hol_knot_arithmetic', 'beyond_prerequisites',
                    'hol_knot_sets', 'hol_knot_cache_arithmetic'] + [u.lower() for u in diag.TARGETS]
        self.assertEqual(list(self.units), expected)
        self.assertEqual(list(self.traced), expected)
        self.assertEqual(hashlib.sha256(self.units['hol_knot_sets']).hexdigest(), diag.sets.UNIT_SHA)
        self.assertEqual(self.units['hol_knot_sets'], self.traced['hol_knot_sets'])
        self.assertEqual(self.units['beyond_prerequisites'].count(b'let LEVEL_MAX_ZERO = prove'), 1)
        self.assertFalse(self.trial['proof_acceptance'])
        self.assertFalse(self.trial['full_port_complete'])
        self.assertFalse(self.trial['trial_sources'])

    def test_exact_statements_and_tactics(self):
        selected = [(r['unit'], r['local_name'], r['quotation']) for r in self.plan['expected_exact_exports']]
        self.assertEqual(len(selected), 23)
        for units in (self.units, self.traced):
            actual = []
            for unit, original in self.originals.items():
                text = units[unit.lower()].decode()
                original_quotes = diag.src.QUOTED.findall(original)
                self.assertEqual(diag.src.QUOTED.findall(text), original_quotes)
                self.assertEqual(diag.src.DATATYPE.findall(text), diag.src.DATATYPE.findall(original))
                actual.extend((unit, key, q) for key, kind, q in original_quotes if kind.startswith('prove'))
                # Every literal in the trace outside the extra closed checks was already in the source.
                plain = re.sub(r'^let \(\) = chained_check "[^"]+" \x60[^\x60]+\x60 \w+;;$', '', text,
                               flags=re.M)
                self.assertEqual(re.findall(r'\x60([^\x60]+)\x60', plain),
                                 re.findall(r'\x60([^\x60]+)\x60', original))
                if units is self.units:
                    body = original[original.index('let '):]
                    for _, start, end, _ in diag.split(body):
                        self.assertIn(body[start:end], text)
            self.assertEqual(actual, selected)
            self.assertEqual(units['beyond_prerequisites'].count(b'chained_check "'), 93)
            self.assertEqual(sum(u.count(b'chained_check "') for u in units.values()), 116)

    def test_markers_flushed_in_order(self):
        events = self.trial['events']
        self.assertEqual(events, self.traced_trial['events'])
        self.assertEqual(len(events), 482)
        self.assertEqual(len(set(events)), len(events))
        self.assertEqual(events.count('SET_SUPPORT'), 1)
        for units in (self.units, self.traced):
            text = b'\n'.join(units.values()).decode()
            self.assertEqual(re.findall(r'Printf.printf "\\nB113_TRY ([^\\]+)\\n%!"', text), events)
            self.assertEqual(text.count('B113_END'), 1)
            self.assertIn(r'Printf.printf "\nB113_END\n%!"', text)
            self.assertIn(r'Printf.printf "\nB113_OK %s\n%!" name', text)
        self.assertIn(b'lane_search "source_cached_instantiation_cache.ml:', self.traced[diag.TARGETS[0].lower()])
        self.assertNotIn(b'lane_search "', self.units[diag.TARGETS[0].lower()])

    def test_range_overlap(self):
        sections = deepcopy(diag.SECTIONS)
        sections.append({'Con_leche': [(385, 388)]})
        with self.assertRaisesRegex(ValueError, 'overlapping'):
            diag.prerequisites(self.providers, {}, sections)

    def test_range_truncated(self):
        sections = deepcopy(diag.SECTIONS)
        sections[-1]['Con_leche'] = [(385, 387)]
        with self.assertRaisesRegex(ValueError, 'truncated'):
            diag.prerequisites(self.providers, {}, sections)

    def test_range_whole_missing(self):
        sections = deepcopy(diag.SECTIONS)
        del sections[-1]['Con_leche']
        with self.assertRaisesRegex(ValueError, 'changed prerequisite ranges'):
            diag.prerequisites(self.providers, {}, sections)

    def test_range_reordered(self):
        sections = deepcopy(diag.SECTIONS)
        sections[-1]['Source_cached_calls'].reverse()
        with self.assertRaisesRegex(ValueError, 'changed prerequisite ranges'):
            diag.prerequisites(self.providers, {}, sections)

    def test_scope(self):
        prefix = [('Origin', 1, 'let THE_LEMMA = prove (\x60T\x60,ALL_TAC);;', set())]
        def probe(statement, opens=(), row=0):
            diag.check_names(prefix + [(diag.TARGETS[row], 5, statement, set(opens))],
                             'let ALL_TAC = 0;;', '', 'let SET_LEMMA = 0;;')
        probe('let FOO = THE_LEMMA;;', ['Origin'])
        probe('let FOO = SET_LEMMA;;')
        for statement in ('let FOO = THE_LEMMA;;', 'let FOO = LEVEL_MAX_ZERO;;',
                          'let FOO = source_missing_tac;;', 'let FOO = \x60source_missing\x60;;'):
            with self.assertRaisesRegex(ValueError, 'unbound'):
                probe(statement)
        with self.assertRaisesRegex(ValueError, 'unbound'):
            probe('let FOO = SET_LEMMA;;', row=1)
        with self.assertRaisesRegex(ValueError, 'overlapping'):
            probe('let THE_LEMMA = 0;;')

    def test_candidates(self):
        row, original = self.rows[110], self.originals[diag.TARGETS[0]]
        change = lambda new: diag.target_source(row, original, new)
        self.assertIn('THEN ALL_TAC THEN', change(original.replace('REPEAT GEN_TAC THEN',
                      'REPEAT GEN_TAC THEN ALL_TAC THEN', 1)))
        for old, new in [('32000000', '32000001'), ('d=e\x60', 'd=d\x60'),
                         ('REPEAT GEN_TAC THEN', 'CHEAT_TAC THEN'),
                         ('"SOURCE_INST_WALK_CUT",', '"DIFFERENT",')]:
            candidate = original.replace(old, new, 1)
            self.assertNotEqual(candidate, original)
            with self.assertRaises(ValueError):
                change(candidate)

    def test_separate_wildcards(self):
        units = dict(self.units)
        unit = 'source_cached_native_reduction'
        units[unit] += b'(* | _->F *)\nlet ignore = function Failure _->true | _->false;;\n'
        staged, edits = diag.separate_wildcards(units)
        self.assertEqual(len(edits), 4)
        self.assertEqual({k for k in units if staged[k] != units[k]}, set(diag.WILDCARD_SITES))
        for key in diag.WILDCARD_SITES:
            restored = staged[key].decode()
            for edit in (e for e in edits if e['unit'] == key):
                at = edit['offset']
                self.assertEqual(restored[at - 1:at + 3], '_ ->')
                restored = restored[:at] + restored[at + 1:]
            self.assertEqual(restored.encode(), units[key])
        self.assertTrue(staged[unit].endswith(b'Failure _->true | _->false;;\n'))

    def test_wildcard_drift(self):
        unit = 'source_cached_beta_peel'
        for pattern in (b'| _ ->mkAppN', b'| _->changed', b'| _->mkAppN | _->mkAppN'):
            with self.subTest(pattern=pattern), self.assertRaisesRegex(ValueError, 'wildcard'):
                diag.separate_wildcards({**self.units, unit: self.units[unit].replace(b'| _->mkAppN', pattern)})

    def test_failure_and_trace(self):
        events = ['First:1:LEMMA', 'Second:3:PROOF']
        lines = ['B113_TRY First:1:LEMMA', 'B113_OK First:1:LEMMA',
                 'B113_TRY Second:3:PROOF', 'SEARCH second.ml:5 MESON_TAC',
                 'SOLVED second.ml:5 MESON_TAC', 'B113_OK Second:3:PROOF', 'B113_END']
        diag.check_trace(lines, events)
        self.assertEqual(diag.failure_hint(lines[:4]), 'B113_TRY Second:3:PROOF | SEARCH second.ml:5 MESON_TAC')
        self.assertEqual(diag.failure_hint(lines[:5]), 'B113_TRY Second:3:PROOF')
        for broken in (lines[:-1], lines + ['B113_END'], lines[1:], lines[::-1], lines[:3] + lines[3:5] + lines[6:]):
            with self.assertRaises(ValueError):
                diag.check_trace(broken, events)


if __name__ == '__main__':
    unittest.main()
