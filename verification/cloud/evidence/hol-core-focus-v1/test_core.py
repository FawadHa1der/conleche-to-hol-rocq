"""Static checks only. The proof runner is unavailable in this suite."""
import copy
import re
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import diagnose_core as d

class Core(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source=d.prepare_common()

    def test_scopes(self):
        counts={'selected':(1,175,575),'123':(3,183,585),'124-head':(3,77,527),
                'iota':(8,221,676),'125':(9,93,466),'through-beta':(17,223,690),'all':(24,224,701)}
        self.assertEqual(set(counts),set(d.CASES))
        for case,expected in counts.items():
            with self.subTest(case=case):
                pins,units,t=d.assemble(case,self.source,True,None,True)
                self.assertEqual((len(t['targets']),t['prerequisite_proofs'],len(t['events'])),expected)
                self.assertEqual(t['prerequisite_sha256'],d.PINS[case])
                self.assertEqual(len(set(t['events'])),len(t['events']))
                self.assertEqual(sum(v.count(b'chained_check "') for v in units.values()),sum(expected[:2]))
                self.assertEqual(sum(v.count(b'B113_END') for v in units.values()),1)
                self.assertFalse(t['proof_acceptance'] or t['full_port_complete'])
                keys=['%d_%d'%(i,j) for i,ns in d.CASES[case].items() for j in ns]
                self.assertEqual([n for u,n in t['diagnostic_slots'].values()],keys)

    def test_independent(self):
        p,a,plain=d.assemble('all',self.source,True,None,False)
        q,b,guarded=d.assemble('all',self.source,True,None,True)
        self.assertEqual(plain['events'],guarded['events'])
        for unit,content in a.items():
            self.assertEqual(re.findall(rb'\x60[^\x60]+\x60',content),re.findall(rb'\x60[^\x60]+\x60',b[unit]))
        self.assertEqual(sum(v.count(b'B113_FAIL') for v in b.values()),24)
        self.assertEqual(sum(v.count(b'B113_BLOCKED') for v in b.values()),17)
        last=b[d.UNITS[126].lower()]
        self.assertIn(b'failwith "incomplete core diagnosis"',last)
        self.assertIn(b'Source_cached_iota_run.core_result_124_5',last)
        self.assertIn(b'Source_beta_chained_normalization.core_result_125_8',last)
        self.assertIn(b'open Hol_knot_arithmetic;;',b[d.UNITS[124].lower()])
        plan=self.source[2]
        targets=[e['name'] for e in plan['expected_exact_exports'] if e['unit'] in {d.UNITS[n] for n in d.ALL}]
        self.assertEqual(guarded['targets'],targets)

    def test_failed_trace_rejected(self):
        _,_,t=d.assemble('all',self.source,True,None,True)
        lines=[f'B113_{op} {tag}' for tag in t['events'] for op in ('TRY','OK')]+['B113_END']
        d.diag.check_trace(lines,t['events'])
        for token in ('B113_BLOCKED','B113_FAIL'):
            damaged=lines.copy()
            damaged[-2]=damaged[-2].replace('B113_OK',token)
            with self.assertRaisesRegex(ValueError,'unexpected diagnostic event'):
                d.diag.check_trace(damaged,t['events'])
        with self.assertRaisesRegex(ValueError,'missing or surplus'):
            d.diag.check_trace(lines[:-1],t['events'])

    def test_changed_dependencies(self):
        with patch.dict(d.PINS,{'all':'0'*64}),self.assertRaisesRegex(ValueError,'changed selection'):
            d.assemble('all',self.source)
        with patch.dict(d.EDGES,{123:((),(),*d.EDGES[123][2:])}):
            for mode in (False,True):
                with self.assertRaisesRegex(ValueError,'changed dependency list'):
                    d.assemble('all',self.source,True,None,mode)
        with patch.object(d,'ADDED_DIGEST','0'*64),self.assertRaisesRegex(ValueError,'changed const_value'):
            d.assemble('all',self.source)

    def test_visible_opens(self):
        source=list(self.source)
        rows=source[0].copy()
        row=rows[122]=copy.deepcopy(rows[122])
        row['dependencies']['current_source_open_order'].remove(d.UNITS[122])
        source[0]=rows
        with self.assertRaisesRegex(ValueError,'missing source opens'):
            d.assemble('123',source)

    def test_claim_or_type_change_rejected(self):
        for i,old,new in [(123,'!mode env fe r d c','!env mode fe r d c'),
                          (112,'SourceCachedWhnfDone kexpr','SourceCachedWhnfDone bool')]:
            row=self.source[0][i-1]
            name=d.UNITS[i].lower()+'.ml'
            original=self.source[3][name].decode()
            self.assertIn(old,original)
            edited=original.replace(old,new,1)
            with self.assertRaisesRegex(ValueError,'different non-tactic bytes'):
                d.bindings(row,edited,self.source[2],original)

    def test_tactic_candidate(self):
        name=d.UNITS[123].lower()+'.ml'
        original=self.source[3][name].decode()
        point='REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_IOTA_SELECTED;'
        self.assertEqual(original.count(point),1)
        with tempfile.TemporaryDirectory(dir=d.DIR) as tmp:
            folder=Path(tmp)
            path=folder/name
            path.write_text(original.replace(point,'ALL_TAC THEN '+point))
            pins,_,trial=d.assemble('all',self.source,True,folder,True)
            self.assertEqual(trial['replacements'],['SOURCE_CACHED_IOTA_SELECTED_SIMULATION'])
            self.assertEqual(pins[str(path)],d.sha(path))
            self.assertEqual(trial['prerequisite_sha256'],d.PINS['all'])
            path.write_text(original.replace(point,'MADE_UP_TAC THEN '+point))
            with self.assertRaisesRegex(ValueError,'unbound names'):
                d.assemble('all',self.source,True,folder,True)
            path.write_text(original.replace(point,'MP_TAC SOURCE_CORE_APPLICATION_JOIN THEN '+point))
            with self.assertRaisesRegex(ValueError,'changed dependency'):
                d.assemble('all',self.source,True,folder,True)

if __name__=='__main__':
    with patch.object(d.arithmetic,'run_trial',side_effect=AssertionError('proof execution disabled')):
        unittest.main()
