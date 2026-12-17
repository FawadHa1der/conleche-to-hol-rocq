"""Lightweight offline controls and synthetic review failures. No proof process."""
from collections import deque
import copy
import io
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import Mock, patch

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import review as r
import hol_knot_irun as driver
from test_hol_knot_inductive import fixture, trace

c = r.controls


def batch(last):
    prior = c.preview_prefix(last)
    plan, files, units, opens, control = c.recipe(prior, last)
    return prior, plan, files, units, opens, control


def steps():
    prior, plan, _, units, _, _ = batch(568)
    old, new, proofs, _ = fixture(plan)
    rows = trace(plan, units, prior, proofs)
    report = driver.irun.audit_records(old, new, plan, rows, prior, units)
    audit = json.loads(c.encoded(driver.combined(report, plan)))
    checked = dict(type_witnesses=0, relation_witnesses=3, inductive_relations=[c.HEAD],
                   new_constants=1, new_definitions=1, new_types={}, exports=5, declarations=0, renamings=0)
    return old, new, plan, audit, checked, prior, units, rows


def formulas(rows):
    return deque(x for x in rows if x[0] in ('IRUN_REGISTER', 'IRUN_EXPORT', 'IRUN_HEAD',
                                               'IRUN_RULES', 'IRUN_WITNESS'))


class Source(unittest.TestCase):
    def test_recipes_and_selection(self):
        with patch.object(r, 'predecessor', side_effect=AssertionError):
            for last in (568, 573, 677, 697, 715):
                preview = c.source_fixture(last)
                for k, v in driver.static_preview(last).items():
                    self.assertEqual(preview[k], v, (last, k))
                self.assertEqual(preview['sources'], last-567)
                self.assertEqual(preview['expected_abbreviation_snapshots'], last-564)
                self.assertFalse(preview['component_replay_accepted'] or preview['proof_acceptance']
                                 or preview['full_port_complete'] or preview['predecessor_checked'])
        self.assertEqual((preview['plan_inputs'], preview['expected_commands']), (353, 139))
        self.assertEqual(preview['bodies'], dict(new_definition=44, new_recursive_definition=3))
        self.assertEqual(preview['expected_new_definitions'], 48)
        for outside in (567, 716, True, 715.0):
            with self.assertRaises(ValueError):
                c.source_fixture(outside)

    def test_driver_and_hash_policy(self):
        self.assertEqual(r.checker_pins(), c.digest(r.DRIVER.read_bytes()))
        self.assertEqual(driver.RESULT567, r.RESULT567)
        self.assertEqual(driver.REV567, r.REV567)
        prev = r.prior_checker()
        self.assertEqual(prev.DRIVERS['linux_job_parallel.py'], r.PARALLEL_SHA)
        self.assertNotEqual(prev.ext.s2.RUNNER_SHA, r.PARALLEL_SHA)
        with self.assertRaises(ValueError):
            r.original_driver('a'*64, None)
        with patch.object(r, 'DRIVER_TEMPLATE', '0'*64), self.assertRaises(ValueError):
            r.checker_pins()
        with patch.object(r, 'REV567', None), self.assertRaisesRegex(ValueError, 'unverified'):
            r.predecessor(prev)

    def test_reject_edits(self):
        prior, plan, files, units, opens, control = batch(573)
        name = c.UNIT.lower()+'.ml'
        with self.assertRaises(ValueError):
            c.source_review(plan, {**files, name: files[name]+b' '})
        with self.assertRaises(ValueError):
            c.relation_source(files[name].decode().replace('mid out fuel', 'mid fuel out'), plan)
        bad = copy.deepcopy(plan)
        bad['expected_inductive_bindings'][0]['witnesses'].reverse()
        with self.assertRaisesRegex(ValueError, 'witnesses'):
            c.source_review(bad, files)
        bad = copy.deepcopy(plan)
        bad['expected_exact_exports'][0]['quotation'] += ' '
        with self.assertRaisesRegex(ValueError, 'quotation'):
            c.source_review(bad, files)
        with self.assertRaises(ValueError):
            c.recipe(prior[:-1], 573)
        with self.assertRaises(ValueError):
            c.continuation(units[::-1])

    def test_full_schedule(self):
        old = Path("/synthetic/previous")
        build = Path('/synthetic/hol-rows-568-715-v1')
        def template(unit, parser):
            pp = ['-pp', 'parser'] if parser else []
            return dict(label='compile_'+unit, seconds=90, command=['ocamlc', '-I', str(old), *pp, '-c',
                        unit.lower()+'.ml', '-o', unit.lower()+'.cmo'],
                        outputs=[str(old/(unit.lower()+e)) for e in ('.cmo', '.cmi')])
        def fixed(label):
            return dict(label=label, command=[label], outputs=[], seconds=2400 if label=='ocamlrun' else 90)
        original = [fixed('boot'), template(driver.lfp.AUDITOR, True), template(driver.lfp.TERMINAL, False),
                    fixed('link'), fixed('ocamlobjinfo'), fixed('ocamlrun')]
        prior, plan, files, units, opens, control = batch(715)
        actual = driver.schedule(build, driver.pins.relocate(original, old, build), units, opens)
        with patch.object(r, "PRIOR", old):
            independent = r.schedule(dict(commands=original), units, opens, build)
        self.assertEqual(len(independent), 139)
        self.assertEqual(independent, [(a['label'], a['command'], set(a['outputs'])) for a in actual])
        self.assertEqual(c.after_counts(plan), (3, 2606, 34, 83, 2766))


class Relation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = steps()

    def test_typed_delta_and_witnesses(self):
        old, new, plan, audit, checked, prior, units, rows = self.data
        result = c.mathematical_review(old, new, plan, audit, checked, formulas(rows))
        self.assertEqual(result['inductive_relations'], [c.HEAD])
        self.assertEqual(result['relation_witnesses'], 3)
        self.assertEqual(list(result['relation_witness_sha256']), c.WITNESSES)
        self.assertNotEqual(list(audit['auxiliary_witnesses']), c.WITNESSES)
        self.assertEqual(checked['new_constants'], 1)
        self.assertEqual(audit['ordinary_registrations']['new_constants'], 0)

    def test_wrong_rules_and_coverage(self):
        old, new, plan, audit, checked, _, _, rows = self.data
        valid = list(formulas(rows))
        for i in range(len(valid)):
            with self.subTest(deleted=i), self.assertRaises(ValueError):
                c.mathematical_review(old, new, plan, audit, checked, deque(valid[:i]+valid[i+1:]))
        for i, row in enumerate(valid):
            if row[0] not in ('IRUN_WITNESS', 'IRUN_EXPORT', 'IRUN_RULES'):
                continue
            for k in (2, 3):
                bad = copy.deepcopy(valid)
                bad[i][k] = '1'
                with self.subTest(index=i, field=k), self.assertRaises(ValueError):
                    c.mathematical_review(old, new, plan, audit, checked, deque(bad))
        bad = copy.deepcopy(valid)
        bad[-1][-1] = bad[0][-1] = bad[-2][-1]
        with self.assertRaisesRegex(ValueError, 'inductive witness'):
            c.mathematical_review(old, new, plan, audit, checked, deque(bad))
        bad = copy.deepcopy(valid)
        bad[0][-1] = bad[0][-2]
        with self.assertRaisesRegex(ValueError, 'registry triple'):
            c.mathematical_review(old, new, plan, audit, checked, deque(bad))
        bad = copy.deepcopy(valid)
        bad[-5][-1] = bad[-4][-1]
        with self.assertRaises(ValueError):
            c.mathematical_review(old, new, plan, audit, checked, deque(bad))

    def test_changed_state_or_summary(self):
        old, new, plan, audit, checked, _, _, rows = self.data
        def reject(state=new, report=audit, summary=checked):
            with self.assertRaises(ValueError):
                c.mathematical_review(old, state, plan, report, summary, formulas(rows))
        bad = copy.deepcopy(new)
        eq = bad['terms']['DEFINITION'][0]['alpha']
        bad['terms']['DEFINITION'][0]['alpha'] = (eq[0], eq[1], eq[1][2])
        reject(bad)
        for key in ('AXIOM', 'REWRITE'):
            bad = copy.deepcopy(new)
            bad['terms'][key].append({})
            reject(bad)
        bad = copy.deepcopy(new)
        bad['constant_rows'][:2] = reversed(bad['constant_rows'][:2])
        reject(bad)
        bad = copy.deepcopy(audit)
        bad['combined_registrations']['relations'] = []
        reject(report=bad)
        reject(summary={**checked, 'relation_witnesses': 0})
        reject(summary={**checked, 'new_constants': 0})
        reject(summary={**checked, 'new_definitions': 0})

    def test_protocol_and_inductive_position(self):
        old, new, plan, audit, checked, prior, units, rows = self.data
        def log(lines):
            buf = ('\n'.join(lines)+'\n').encode()
            f = Mock()
            f.open.side_effect = lambda mode: io.BytesIO(buf)
            return f
        first = ['CLOUD_REMAINING100_PASS sample', 'NAT_BEGIN', 'NAT_MULTI_PARSE\tU\tfixture',
                 'LFP_BEGIN', 'LFP_COMPLETE', 'CLOUD_STAGE2_STATE_END\tLFP\t3\t2558\t34\t83\t2718']
        last = 'CLOUD_STAGE2_STATE_END\tIRUN\t3\t2559\t34\t83\t2719'
        def check(trace, previous=first):
            def compare(rows, before):
                self.assertEqual(rows, [['NAT_MULTI_PARSE', 'U', 'fixture']])
                self.assertIs(before, old)
            callback = Mock(side_effect=compare)
            after = previous+['IRUN_BEGIN']+['\t'.join(x) for x in trace]+[last]
            with patch.object(c, 'final_state', side_effect=[old, new]):
                result = c.raw_review(log(first), log(after), prior, units, audit, plan, callback)
            callback.assert_called_once()
            return result
        self.assertEqual(check(rows), (old, new, formulas(rows)))
        with self.assertRaisesRegex(ValueError, 'predecessor protocol'):
            check(rows, [s.replace('fixture', 'altered') for s in first])
        for key in ('IRUN_LOADING', 'IRUN_REGISTER', 'IRUN_COMPLETE', 'IRUN_END',
                    'HABS_ROW', 'HABS_END', 'IRUN_UNITS'):
            i = next(i for i, row in enumerate(rows) if row[0] == key)
            with self.subTest(key=key), self.assertRaises(ValueError):
                check(rows[:i]+rows[i+1:])
        for bad in (['Exception: failure'], ['Fatal error: x'], ['bad\x00line'],
                    ['CLOUD_STAGE2_STATE_TERM\tIRUN\tX', 'unexpected']):
            with self.assertRaises(ValueError):
                list(c.protocol(log(bad)))


class Inventory(unittest.TestCase):
    def test_only_two_digest_substitutions(self):
        original = r.DRIVER.read_text()
        result, review = 'a'*64, 'b'*64
        # Test both before and after the live pins are installed.
        for name, value in [('RESULT567', r.RESULT567), ('REV567', r.REV567)]:
            original = original.replace(f'{name} = {value!r}', f'{name} = None')
        data = original.replace('RESULT567 = None', f'RESULT567 = {result!r}')
        data = data.replace('REV567 = None', f'REV567 = {review!r}').encode()
        fake = Mock()
        fake.resolve.return_value = fake
        with patch.object(r, 'DRIVER', fake):
            fake.read_bytes.return_value = data
            self.assertEqual(r.original_driver(result, review), c.digest(data))
            with self.assertRaises(ValueError):
                r.original_driver(review, result)
            fake.read_bytes.return_value = data + b' '
            with self.assertRaisesRegex(ValueError, 'driver change'):
                r.original_driver(result, review)

    def test_exact_inherited_objects_and_control_inventory(self):
        prev = r.prior_checker()
        prior = Path('/synthetic/lfp')
        build = Path('/synthetic/irun')
        log = prior/'evidence'/'runtime'/'command.log'
        loaded = ['Fixture'+str(i) for i in range(591)]
        old = {str(prior/'old.ml'): 'source', str(prior/'knot-plan.json'): 'discard',
               str(prior/r.ext.BOOT): 'replace', str(prior/'boot.cmi'): 'excluded',
               '/synthetic/external': 'keep'}
        for u in loaded:
            for suffix in ('.cmo', '.cmi'):
                name = u.lower()+suffix
                old[str(prior/name)] = name
        origin = dict(inputs=old, loaded_units=loaded, audit_sha256='verified audit')
        plan = dict(inputs={'/synthetic/extra': 'new source'})
        files = {r.ext.BOOT: b'new entrypoint', 'knot-plan.json': b'new plan'}
        # Only the fixture evidence paths change. All existing driver SHA checks stay on.
        class Evidence:
            def __init__(self, name):
                self.name = name
            def __truediv__(self, name):
                return Evidence(name)
            def __str__(self):
                return '/synthetic/evidence/' + self.name
            def resolve(self, strict):
                return self
            def exists(self):
                return False

        with patch.object(r, 'PRIOR', prior), patch.object(r, 'FOLDER', Evidence('root')), \
             patch.object(r, 'OLD', Evidence('component-review.json')), patch.object(prev, 'sha', return_value='pin'):
            result = r.inventory(prev, origin, log, 'verified log', build, plan, files, c.digest(r.DRIVER.read_bytes()))
            self.assertEqual(result[str(build/'old.ml')], 'source')
            self.assertEqual(result[str(build/r.ext.BOOT)], c.digest(files[r.ext.BOOT]))
            self.assertNotIn(str(prior/'old.ml'), result)
            self.assertNotIn(str(prior/'boot.cmi'), result)
            self.assertNotIn(str(build/'boot.cmi'), result)
            self.assertEqual(result['/synthetic/external'], 'keep')
            self.assertEqual(result['/synthetic/extra'], 'new source')
            self.assertEqual(result[str(log)], 'verified log')
            for i, u in enumerate(loaded):
                for suffix in ('.cmo', '.cmi'):
                    key = u.lower()+suffix
                    self.assertEqual(result[str(build/key)], key)
                    self.assertEqual(str(prior/key) in result, i >= 377)
            for path, h in driver.CHECKERS.items():
                self.assertEqual(result[str(path)], h)
            old[str(r.CLOUD/'linux_job_parallel.py')] = 'invalid'
            with self.assertRaisesRegex(ValueError, 'input conflict'):
                r.inventory(prev, origin, log, 'verified log', build, plan, files, 'driver')


if __name__ == '__main__':
    unittest.main()
