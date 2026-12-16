"""Source-only checks for rows 138–156 and the two retained HOL diagnostics."""
import copy
import hashlib
import json
from pathlib import Path
import tarfile
import unittest
from unittest import mock

import hol_knot_extension as ext
import hol_knot_sources as sources
import hol_walk_field_tactics as tactics
from test_hol_knot_next_types import select


EVIDENCE = ext.CLOUD / 'evidence'
WALK = EVIDENCE / 'hol-walk-focus-v1'
FIELDS = EVIDENCE / 'hol-fields-focus-v1'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def bodies(data):
    """Separate tactic bodies from byte-exact source, including local helpers."""
    fixed, result, start = [], {}, 0
    for match in sources.QUOTED.finditer(data.decode('ascii')):
        if match[2].startswith('prove'):
            begin = match.end() + 1
            end = data.index(b';;', begin)
            if match[1] in result or data[begin-1:begin] != b',' or data[end-1:end] != b')':
                raise ValueError('unexpected proof boundary ' + match[1])
            fixed.append(data[start:begin])
            result[match[1]] = data[begin:end]
            start = end
    fixed.append(data[start:])
    return fixed, result


class WalkField(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = select(138, 156)
        cls.rows = {r['order']: r for r in cls.plan['ordered_sources']}
        cls.original = {r['unit']: sources.local(r['source']['path']).read_bytes()
                        for r in cls.rows.values()}
        cls.before = {r['unit']: ext.stage_source(r) for r in cls.rows.values()}
        cls.files = {unit.lower() + '.ml': data for unit, data in cls.before.items()}
        ext.wildcards.stage(cls.plan, cls.files)

    def test_reversible_proof_bodies(self):
        self.assertEqual(len(self.plan['expected_exact_exports']), 98)
        self.assertEqual(len(self.plan['expected_exact_declaration_bindings']), 46)
        self.assertEqual(len(self.plan['expected_type_bindings']), 2)
        self.assertEqual(set(tactics.TACTICS), set(self.original) - {'Source_axiom_readings'})
        self.assertEqual(sum(len(v[1]) for v in tactics.TACTICS.values()), 75)
        path = Path(tactics.__file__).resolve()
        self.assertEqual(digest(path.read_bytes()), ext.PINS[path])
        for unit, original in self.original.items():
            with self.subTest(unit=unit):
                staged = self.before[unit]
                if unit == 'Source_axiom_readings':
                    self.assertEqual(staged, original)
                    continue
                pin, edits = tactics.TACTICS[unit]
                self.assertEqual(digest(staged), pin)
                fixed, old = bodies(original)
                revised_fixed, new = bodies(staged)
                self.assertEqual(revised_fixed, fixed)
                self.assertEqual(list(new), list(old))
                self.assertEqual(edits, [(new[k], v) for k, v in old.items() if new[k] != v])
                for revised, archived in reversed(edits):
                    self.assertEqual(staged.count(revised), 1)
                    staged = staged.replace(revised, archived)
                self.assertEqual(staged, original)

    def test_separate_lexer_pass(self):
        for order, row in self.rows.items():
            unit, src = row['unit'], row['source']
            before, staged = self.before[unit], self.files[unit.lower() + '.ml']
            if order == 147:
                self.assertEqual(src['tactic_sha256'], digest(before))
                self.assertEqual(src['staged_sha256'], digest(staged))
                self.assertEqual(before.count(b'.~'), 1)
                self.assertEqual(before.replace(b'.~', b'. ~'), staged)
                self.assertEqual(ext.wildcards.restore_dot(staged, src['dot_insertion']), before)
            else:
                self.assertEqual(staged, before)
        changed = [b for key in ('expected_exact_exports', 'expected_exact_declaration_bindings')
                   for b in self.plan[key] if 'historical_quotation' in b]
        self.assertEqual([b['name'] for b in changed], [ext.wildcards.DOT_NEGATIONS[147]])
        self.assertEqual(changed[0]['quotation'], changed[0]['historical_quotation'].replace('.~', '. ~'))

    def open_checked(self, path):
        pin = path.with_suffix('.gz.sha256').read_text().split()[0]
        self.assertEqual(digest(path.read_bytes()), pin)
        archive = tarfile.open(path, 'r:gz')
        self.addCleanup(archive.close)
        return archive

    def check_trial(self, folder, label, root, selected, count):
        review = json.loads((folder / f'review-{label}.json').read_bytes())['trials'][label]
        self.assertEqual((review['status'], review['completed'], review['last']),
                         ('command_passed_not_proof_accepted', count, 'B113_END'))
        self.assertEqual(review['blocked'] + review['failed'], [])
        self.assertEqual(review['proven'], [f'{i}_{j}' for i, j in selected])
        archive = self.open_checked(folder / f'trial-{label}.tar.gz')
        trial = json.load(archive.extractfile(f"{root}/{review['build']}/trial.json"))
        self.assertIs(trial['proof_acceptance'], False)
        self.assertIs(trial['full_port_complete'], False)
        names = {i: [b['name'] for b in self.plan['expected_exact_exports']
                     if b['unit'] == self.rows[i]['unit']] for i, _ in selected}
        self.assertEqual(trial['targets'], [names[i][j-1] for i, j in selected])
        units = {self.rows[i]['unit'] for i, _ in selected}
        self.assertEqual(set(trial['inputs']), units)
        self.assertEqual(set(trial['candidate_inputs']), units)
        for unit in units:
            key = unit.lower() + '.ml'
            original = self.original[unit]
            if unit == self.rows[147]['unit']:
                original = original.replace(b'.~', b'. ~')
            self.assertEqual(digest(original), trial['inputs'][unit])
            copies = [m for m in archive.getmembers() if m.isfile()
                      and Path(m.name).name == key and not m.name.startswith(root + '/')]
            self.assertEqual(len(copies), 1)
            data = archive.extractfile(copies[0]).read()
            self.assertEqual(digest(data), trial['candidate_inputs'][unit])
            self.assertEqual(data, self.files[key])

    def test_walk_b(self):
        selected = [(i, j) for i, n in enumerate((8, 4, 4, 2, 5, 8, 6), 138)
                    for j in range(1, n + 1)]
        self.check_trial(WALK, 'walk-b', 'hol-later-after-eq', selected, 519)

    def test_fields_c(self):
        selected = [(146, 1), (147, 1), (147, 2), (147, 6), (148, 1),
                    (149, 1), (149, 2), (149, 3), (149, 4),
                    (152, 1), (152, 2), (152, 3), (152, 5), (152, 7)]
        self.check_trial(FIELDS, 'fields-c', 'hol-fields-next', selected, 608)

    def test_unselected_drafts(self):
        # These six files have no selected proof in either diagnostic.
        archive = self.open_checked(FIELDS / 'drafts.tar.gz')
        for i in (145, 150, 151, 153, 155, 156):
            key = self.rows[i]['unit'].lower() + '.ml'
            root = 'hol-walk-145' if i < 151 else 'hol-guard-151'
            self.assertEqual(self.files[key], archive.extractfile(root + '/' + key).read())

    def test_reject_early_lexer_edit(self):
        row = copy.deepcopy(self.rows[147])
        unit = row['unit']
        before = self.before[unit]
        bad = before.replace(b'.~', b'. ~')
        edits = tactics.TACTICS[unit][1] + [(b'. ~', b'.~')]
        with mock.patch.dict(ext.STAGED_TACTICS, {unit: (digest(bad), edits)}):
            with self.assertRaisesRegex(ValueError, 'tactic changed a quoted statement'):
                ext.stage_source(row)


if __name__ == '__main__':
    unittest.main()
