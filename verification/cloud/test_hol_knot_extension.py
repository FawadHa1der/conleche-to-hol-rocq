"""Tests for the transition between two replay segments. No proof execution."""
import hashlib
import json
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import hol_knot_extension as ext
import hol_set_sources
from test_hol_knot_next_types import select


def registered(prior, units):
    for index, name in enumerate(units):
        yield 'NEXT_LOADING\t' + name
        if name == ext.AUDITOR:
            yield 'NEXT_COMPLETE'
        if name == ext.TERMINAL:
            yield 'NEXT_END'
        yield '\t'.join(['NEXT_UNITS', name] + sorted(prior + units[:index+1]))


class Extension(unittest.TestCase):
    def test_comparison_list_tactic_and_original_statements(self):
        plan = select(111, 115)
        for row in plan['ordered_sources']:
            src = row['source']
            path = ext.knot.sources.local(src['path'])
            original = path.read_bytes()
            staged = ext.stage_source(row)
            if row['order'] < 115:
                self.assertEqual(staged, original)
                self.assertNotIn('staged_sha256', src)
                continue
            self.assertEqual(row['unit'], 'Source_cached_comparison_lists')
            digest, revised, old = ext.STAGED_TACTICS[row['unit']]
            self.assertEqual(staged.count(revised), 1)
            self.assertEqual(staged.replace(revised, old), original)
            self.assertEqual(hashlib.sha256(original).hexdigest(), src['historical_sha256'])
            self.assertEqual(hashlib.sha256(staged).hexdigest(), digest)
            self.assertEqual(src['staged_sha256'], digest)
            self.assertNotIn(b'MEM_REVERSE', staged)
            self.assertEqual(ext.knot.sources.QUOTED.findall(original.decode()),
                             ext.knot.sources.QUOTED.findall(staged.decode()))

    def test_comparison_list_bad_tactics(self):
        row, = select(115, 115)['ordered_sources']
        name = row['unit']
        digest, new, old = ext.STAGED_TACTICS[name]
        for tactic, error in [((digest, new, old + b'x'), 'historical tactic'),
                              ((digest, b'ALL_TAC', old), 'ambiguous tactic inverse'),
                              ((digest, new + b' ', old), 'wrong staged source')]:
            with patch.dict(ext.STAGED_TACTICS, {name: tactic}):
                with self.assertRaisesRegex(ValueError, error):
                    ext.stage_source(row)

    def test_label_substitution_does_not_rename_theorems(self):
        plan = select(111, 166)
        src = ext.knot.render(plan, 'NEXT_')
        self.assertIn(b'NEXT_COMPLETE', src)
        self.assertNotIn(b'KNOT_COMPLETE', src)
        self.assertIn(b'KNOT_', src)
        for binding in plan['expected_exact_exports'] + plan['expected_exact_declaration_bindings']:
            self.assertIn(json.dumps(binding['name']).encode(), src)
            self.assertIn(json.dumps(binding['quotation']).encode(), src)

    def test_missing_support_or_wrong_order(self):
        for units in ([], [ext.knot.TERMINAL], [ext.knot.TERMINAL, ext.knot.ARITH_UNIT]):
            with self.assertRaisesRegex(ValueError, 'preceding knot'):
                ext.extension(units, {}, 166)

    def test_duplicate_input(self):
        with self.assertRaisesRegex(ValueError, 'conflicting'):
            ext.bind({str(ext.CACHE): '0'*64}, ext.PINS)

    @unittest.skipUnless(Path(json.loads(hol_set_sources.RECOVERY.read_bytes())['archive']).is_file(),
                         'requires the pinned HOL release archive')
    def test_set_audit_uses_hol_syntax(self):
        rows = json.loads(ext.knot.sources.PLAN.read_bytes())['ordered_units']
        names = {row['unit'] for row in rows[:110]}
        names.update(rows[110]['dependency_units'])
        prior = sorted(names) + [ext.knot.ARITH_UNIT, ext.knot.TERMINAL]
        _, _, units, opens = ext.extension(prior, {}, 111)
        template = dict(command=['ocamlc', '-c', 'a.ml', '-o', 'a.cmo'], seconds=90)
        hol = dict(command=['ocamlc', '-pp', 'pa_j', '-c', 'a.ml', '-o', 'a.cmo'], seconds=90)
        jobs = ext.s3.commands(Path('build'), [{}, template, {}, hol, {}, {}, {}], units, opens)
        for unit, job in zip(units, jobs[1:-3], strict=True):
            self.assertEqual(job['label'], 'compile_' + unit)
            self.assertEqual('-pp' in job['command'], unit != ext.TERMINAL)

    def test_range(self):
        for end in (110, 167):
            with self.assertRaisesRegex(ValueError, 'outside'):
                ext.extension([ext.knot.ARITH_UNIT, ext.knot.TERMINAL], {}, end)

    def test_continuation(self):
        units = ext.SUPPORT + ['Source_test', ext.AUDITOR, ext.TERMINAL]
        code = ext.continuation(units)
        self.assertIn(b'NEXT_LOADING', code)
        self.assertIn(b'if name = "Hol_knot_cache_arithmetic" then emit_state "AFTER_SETS";', code)
        self.assertEqual(code.count(b'emit_state "NEXT"'), 1)
        self.assertNotIn(b'@@', code)


class JoinedTrace(unittest.TestCase):
    """Use a real archived set trace inside a synthetic empty source extension.

    This checks framing, phases and deltas only. The test constructs neither
    a successful proof receipt nor an accepted predecessor.
    """
    @classmethod
    def setUpClass(cls):
        cls.limit = sys.getrecursionlimit()
        sys.setrecursionlimit(max(cls.limit, 10000))
        archive = ext.CLOUD / 'evidence/hol-set-audit-trials-v1/diagnostics.tar.gz'
        assert ext.sha(archive) == 'd7775c9930c829aae47c939e6ceaa04ec1a345e37695a7f42ef697110b63d99e'
        with tarfile.open(archive) as tar:
            member = ('hol-set-audit-diagnostics/tmpyf6enj7q/evidence/'
                      '20261214T203136-0c669e7af4694925ab792b150ff9d28e/command.log')
            trace = tar.extractfile(member).read().decode().splitlines()
        cls.raw = [row for row in trace if row.startswith('HSET_')]
        cls.prior = ['Lib']
        cls.units = ext.SUPPORT + ['Source_test', ext.AUDITOR, ext.TERMINAL]
        cls.plan = dict(first=111, last=111, expected_exact_exports=[],
                        expected_exact_declaration_bindings=[], expected_type_bindings=[],
                        expected_type_witnesses=[], finite_sets=hol_set_sources.prepare()[0])
        cls.support = list(registered(cls.prior, ext.SUPPORT))
        cls.support[5:5] = cls.raw
        cls.before, cls.after, _ = ext.sets.audit(cls.raw, cls.plan['finite_sets'])

    @classmethod
    def tearDownClass(cls):
        sys.setrecursionlimit(cls.limit)

    def state(self, name, new=True):
        phase = 'AFTER' if new else 'BEFORE'
        for row in self.raw:
            fields = row.split('\t')
            if fields[:2] == ['HSET_STATE', phase]:
                yield '\t'.join(['CLOUD_STAGE2_STATE_' + fields[2], name] + fields[3:])
            if fields[:2] == ['HSET_STATE_END', phase]:
                yield '\t'.join(['CLOUD_STAGE2_STATE_END', name] + fields[2:])

    def test_join(self):
        rows = ['CLOUD_REMAINING100_PASS fixture', 'KNOT_BEGIN', *self.state('KNOT', False)]
        tail = ['NEXT_BEGIN', *self.support, *self.state('AFTER_SETS'),
                *registered(self.prior + ext.SUPPORT, self.units[4:]), *self.state('NEXT')]
        with tempfile.TemporaryDirectory() as d:
            prior, actual = Path(d) / 'prior', Path(d) / 'current'
            prior.write_text('\n'.join(rows) + '\n')
            with prior.open('rb') as f:
                prefix = ext.s2.prefix_digest(f)

            def audit(lines):
                actual.write_text('\n'.join(lines) + '\n')
                return ext.audit_run(actual, prior, self.prior, [], self.units, prefix, self.plan)

            result = audit(rows + tail)
            self.assertEqual(result['registrations']['new_constants'], 0)
            self.assertEqual(result['finite_sets']['new_definitions'], 27)
            self.assertFalse(result['proof_acceptance'] or result['full_port_complete'])
            for changed in (rows + tail[:-1], rows + tail + ['NEXT_END'],
                            rows + ['NEXT_BEGIN'] + tail, rows + ['KNOT_END'] + tail):
                with self.assertRaises(ValueError):
                    audit(changed)

    def test_registry_and_position(self):
        check = ext.audit_support
        for changed in (self.support[1:], self.support + ['HSET_END'],
                        self.raw + list(registered(self.prior, ext.SUPPORT)),
                        self.support[:-2] + self.support[-2:][::-1]):
            with self.assertRaises(ValueError):
                check(changed, self.prior, self.before, self.after, self.plan['finite_sets'])

    def test_adjacent_snapshots(self):
        for before, after in [(self.before, self.before), (self.after, self.after)]:
            with self.assertRaisesRegex(ValueError, 'bootstrap disagree'):
                ext.audit_support(self.support, self.prior, before, after, self.plan['finite_sets'])

    def test_split_and_wrong_tag(self):
        records = list(self.state('AFTER_SETS'))
        with self.assertRaisesRegex(ValueError, 'snapshot'):
            ext.phase(records[:1] + ['NEXT_LOADING'] + records[1:], 'AFTER_SETS')
        with self.assertRaisesRegex(ValueError, 'unexpected final state'):
            ext.phase(records, 'NEXT')


if __name__ == '__main__':
    unittest.main()
