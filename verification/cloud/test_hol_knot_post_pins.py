"""Source planning and synthetic protocol tests. No HOL execution."""
import copy
import hashlib
import json
from pathlib import Path
import unittest
from unittest.mock import patch

import hol_knot_post_pins as post
from test_hol_knot_abbrevs import records, state


def prior():
    rows = json.loads(post.pins.sources.PLAN.read_bytes())['ordered_units']
    needed = {u for r in rows[197:567] for u in r['dependency_units']}
    earlier = {r['unit'] for r in rows[:197]} | (needed - {r['unit'] for r in rows})
    return sorted(earlier) + [post.pins.AUDITOR, post.pins.TERMINAL]


class Selection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.prior = prior()
        cls.inputs = {}
        cls.plan, cls.files, cls.units, cls.opens = post.extension(cls.prior, cls.inputs)

    def test_original_sources_and_four_singletons(self):
        plan, files = self.plan, self.files
        self.assertEqual((plan['first'], plan['last']), (198,286))
        self.assertEqual((len(files),len(self.opens),len(self.units)),(91,89,91))
        self.assertEqual(len(plan['expected_exact_exports']), 321)
        self.assertEqual(len(plan['expected_exact_declaration_bindings']),29)
        self.assertEqual(plan['expected_abbreviations'],[])
        self.assertEqual(plan['expected_type_bindings'],[])
        self.assertFalse(plan['proof_acceptance'] or plan['full_port_complete'])
        self.assertEqual(self.units[-2:],[post.AUDITOR,post.TERMINAL])
        auditor = files[post.AUDITOR.lower()+'.ml']
        for row in plan['ordered_sources']:
            src = row['source']
            data = files[row['unit'].lower()+'.ml']
            self.assertEqual(hashlib.sha256(data).hexdigest(), src['sha256'])
            self.assertEqual(self.inputs[str(post.pins.sources.local(src['path']))], src['sha256'])
        positions = []
        for unit, name in post.pins.sources.DIRECT.items():
            pair = f'[("{unit}.{name}", {unit}.{name})]'.encode()
            self.assertEqual(auditor.count(pair),1)
            positions.append(auditor.index(pair))
        self.assertEqual(positions,sorted(positions))
        for row in plan['expected_exact_exports']+plan['expected_exact_declaration_bindings']:
            self.assertIn(json.dumps(row['quotation']).encode(),auditor)
        self.assertNotIn(b'PINS_PIN_PARSE',auditor)
        self.assertIn(b'print_endline "POST_COMPLETE"',auditor)
        self.assertEqual(files[post.TERMINAL.lower()+'.ml'], b'let () = print_endline "POST_END"\n')
        self.assertEqual(hashlib.sha256(auditor).hexdigest(),
                         '9c237b100e39a5996787022908c69964dba53a33820e4f1f8058a706aeea8182')

    def test_checked_bootstrap(self):
        control = post.continuation(self.units)
        self.assertEqual(hashlib.sha256(control).hexdigest(),
                         'c7c7f4b3920ddbaaa23647dc09e0bb90fece96eeaa67f51233a39d27b8106aea')
        for needed in (b'POST_BEGIN',b'HABS_ROW',b'check_state ()',b'POST_UNITS',b'emit_state "POST"'):
            self.assertIn(needed,control)
        self.assertNotIn(b'@@',control)
        with self.assertRaises(ValueError):
            post.continuation(self.units[:-1])

    def test_neighbors_and_largest_selection(self):
        for last,count,exports,declarations in ((198,1,10,0),(567,370,1425,162)):
            plan, _, units, _ = post.extension(self.prior,{},last)
            self.assertEqual(len(units),count+2)
            self.assertEqual(len(plan['expected_exact_exports']),exports)
            self.assertEqual(len(plan['expected_exact_declaration_bindings']),declarations)
        for last in (197,568):
            with self.assertRaises(ValueError):
                post.extension(self.prior,{},last)

    def test_bad_origin_or_pin(self):
        with self.assertRaises(ValueError):
            post.extension(self.prior[:-1],{})
        with self.assertRaises(ValueError):
            post.extension(self.prior,{str(Path(post.__file__).resolve()): '0'*64})
        with self.assertRaises(ValueError):
            post.audit_records({}, {}, self.plan, [], self.prior, self.units[::-1])


class Protocol(unittest.TestCase):
    before = ('KNOT_COMPLETE\nNEXT_BEGIN\nHSET_END\nNEXT_END\nPINS_BEGIN\nHABS_END\tBEFORE\t2\n'
              'PINS_LOADING\tA\nPINS_END\nCLOUD_STAGE2_STATE_END\tPINS\t0\t0\t0\t0\t0\n')
    after = (before + 'POST_BEGIN\nHABS_END\tBEFORE\t3\nPOST_LOADING\tB\nPOST_UNITS\tB\tA\tB\n'
             'CLOUD_STAGE2_STATE_END\tPOST\t0\t0\t0\t0\t0\n')

    def test_previous_protocol_and_chatter(self):
        replay = self.after.replace('PINS_LOADING','Different tactic timing\nPINS_LOADING')
        with patch.object(post.knot,'final_state',side_effect=lambda _, name:name):
            old,new,rows = post.records(self.before,replay)
        self.assertEqual((old,new),('PINS','POST'))
        self.assertEqual(rows,[['HABS_END','BEFORE','3'],['POST_LOADING','B'],['POST_UNITS','B','A','B']])

    def test_tampering_and_truncation(self):
        for a,b in (('NEXT_END','NEXT_BAD'),('HABS_END','HABS_ERROR'),('PINS_END','PINS_CHANGED'),
                    ('POST_BEGIN','POST_BEGIN\nPOST_BEGIN'),('POST_BEGIN',''),
                    ('POST_BEGIN','trailing noise\nPOST_BEGIN'),('POST_LOADING','Fatal error: x'),
                    ('POST_LOADING','Exception: x'),('POST_LOADING','POST_LOADING\x00'),
                    ('POST_LOADING','POST_LOADING\v'),('POST_LOADING','POST_LOADING\r')):
            with self.subTest(change=b),patch.object(post.knot,'final_state',return_value={}):
                with self.assertRaises(ValueError):
                    post.records(self.before,self.after.replace(a,b))
        for bad in (self.after[:-1],self.after+'extra\n',self.after+'POST_END\n'):
            with self.subTest(end=bad[-12:]),patch.object(post.knot,'final_state',return_value={}):
                with self.assertRaises(ValueError):
                    post.records(self.before,bad)

    def test_complete_synthetic_delta_and_rejections(self):
        prior = [post.pins.AUDITOR,post.pins.TERMINAL]
        units = ['B',post.AUDITOR,post.TERMINAL]
        plan = dict(first=198,last=198,ordered_sources=[dict(order=198,unit='B')],
                    expected_abbreviations=[],expected_exact_exports=[],expected_exact_declaration_bindings=[],
                    expected_type_bindings=[],expected_type_witnesses=[])
        model = state()
        model.update(terms={'AXIOM':[],'DEFINITION':[],'REWRITE':[]},type_rows=[],constant_rows=[])
        abbreviations = dict(post.pins.abbrevs.PRIOR)
        abbreviations[post.pins.abbrevs.PIN] = post.pins.abbrevs.PIN_TYPE
        rows = []
        for record in records(units,abbreviations):
            row = [record[0].replace('NEXT_',post.TAG),*record[1:]]
            if row[0]=='POST_LOADING' and row[1] in units[-2:]:
                rows.extend([row, ['POST_COMPLETE' if row[1]==post.AUDITOR else 'POST_END']])
            elif row[0]=='POST_UNITS':
                rows.append(row+sorted(prior+units[:units.index(row[1])+1]))
            else:
                rows.append(row)
        def check(events):
            return post.audit_records(model,model,plan,events,prior,units)
        report = check(rows)
        self.assertEqual(report['abbreviations']['snapshots'],4)
        self.assertEqual(report['abbreviations']['added'],[])
        self.assertEqual(report['registrations']['new_constants'],0)
        self.assertFalse(report['proof_acceptance'] or report['full_port_complete'])
        for kind in ('HABS_ROW','HABS_END','POST_LOADING','POST_COMPLETE','POST_END','POST_UNITS'):
            bad = copy.deepcopy(rows)
            bad.pop(next(i for i,row in enumerate(bad) if row[0]==kind))
            with self.subTest(kind=kind),self.assertRaises(ValueError):
                check(bad)
        with self.assertRaises(ValueError):
            check(rows + [['POST_END']])


if __name__ == '__main__':
    unittest.main()
