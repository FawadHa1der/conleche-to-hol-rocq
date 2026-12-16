"""Source-only regression and workload checks. No archive, executable or checked build reads."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from static_names import names, source_only, app, src, diag

# These values exclude the three unchanged support files. The full preflight binds
# all three separately through the normal arithmetic and set preparation path.
EXPECTED = {
    'fast': (498, 30, 10, 262762, '0b44d220f855b722b4c9049b43bec26e14729836d0285650bd7add967046614e'),
    'prop': (587, 119, 12, 348922, 'fef7f9916668d757f6f2e9ee8704f725d23e9125f149425d6a60c23b4e13f125'),
    'eager': (491, 23, 1, 251267, 'c9f9fef2e9f1a36b48cd291966f3850063583034609a68b693d5595e5c19b5fe'),
    'early': (554, 86, 4, 301301, '1341b63c0a6b9d745c53a465891a067160d36df085e710a542c63a4e80d569be'),
    'sweep': (595, 127, 15, 354896, 'd87cf895fb7d859ccb3d0b47d1d9156540b5e946701fbd2a7893f8196549623f'),
    'stuck': (630, 162, 2, 401502, 'ad1b3ac9c60cce851b486bb6bff996feb34d08d25c4a433840b7b9fc38b0f7fb'),
    'body': (714, 246, 15, 557990, '98ddad97260b585f1f90b55e6c1fa9ba07a8bada1c5bdb1655f29594131d5e8f'),
    'all': (716, 248, 17, 560407, '2c36fedf37abdf89e3d57151588ab9fbddfd378571dd82dfb22b85a4f856d56e')
}

class Batch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.s=source_only()
        cls.plan=cls.s[2]
        cls.targets=[r for r in cls.plan['expected_exact_exports'] if r['unit'] in {app.UNITS[i] for i in app.EDGES}]

    def render(self, case, candidates=()):
        pins=self.s[4].copy()
        pre,post,trial,opens=app.select(case,self.s,pins,candidates)
        self.assertEqual(names(pre+post),{})
        all_names=[k for u,n,t in pre+post for k in src.ml_names(src.LITERAL.sub(' ',t))]
        self.assertEqual(len(set(all_names)),len(all_names))
        _,modules,trial=app.render_units(self.plan,pre,post,trial,opens,None,None,None,pins)
        self.assertEqual([k for k,v in modules.items() if v is None],
                         ['hol_knot_arithmetic','hol_knot_sets','hol_knot_cache_arithmetic'])
        files=[(k,b) for k,b in modules.items() if b is not None]
        self.assertEqual(len(trial['events']),len(set(trial['events'])))
        self.assertEqual(trial['events'].count('SET_SUPPORT'),1)
        self.assertFalse(trial['proof_acceptance'] or trial['full_port_complete'])
        self.assertTrue(trial['trace'] and trial['independent'])
        text=b'\n'.join(b for _,b in files).decode()
        self.assertEqual(text.count('B113_END'),1)
        self.assertEqual(text.count('failwith "incomplete core diagnosis"'),1)
        self.assertEqual(trial['targets'],[r['name'] for r in self.targets if r['name'] in trial['targets']])
        self.assertEqual(len(trial['targets']),len(trial['diagnostic_slots']))
        for u,n,t in pre+post:
            q=src.QUOTED.match(t)
            if not q or not app.is_proof(t): continue
            tag=f'{u}:{n}:{q[1]}'
            self.assertIn(tag,trial['events'])
            self.assertEqual(text.count(f'chained_check "{tag}" `{q[3]}` {q[1]}'),1)
            if q[1] in trial['diagnostic_slots']:
                owner,num=trial['diagnostic_slots'][q[1]]
                self.assertEqual(owner,u)
                self.assertEqual(text.count('let core_result_'+num+' ='),1)
                self.assertEqual(text.count('B113_FAIL '+tag+' '),1)
                row,index=map(int,num.split('_'))
                self.assertEqual(text.count('B113_BLOCKED '+tag),int(bool(app.EDGES[row][index-1])))
        for r in self.targets:
            if r['name'] in trial['targets']:
                self.assertIn('`'+r['quotation']+'` '+r['local_name'],text)
        self.assertEqual(text.count('chained_check "'),trial['prerequisite_proofs']+len(trial['targets']))
        return trial,files

    def test_coverage_and_cost(self):
        self.assertEqual(set(EXPECTED),set(app.CASES))
        observed={}
        for case,expected in EXPECTED.items():
            trial,files=self.render(case)
            observed[case]=set(trial['targets'])
            digest=app.digest(app.json.dumps([(u,app.digest(data)) for u,data in files],separators=(',',':')).encode())
            self.assertEqual((len(trial['events']),trial['prerequisite_proofs']+len(trial['targets']),
                len(trial['targets']),sum(len(data) for _,data in files),digest),expected)
        self.assertEqual(observed['all'],set(r['name'] for r in self.targets[:17] if r!=self.targets[16]) |
                         {self.targets[17]['name']})
        self.assertEqual(len(observed['all']),17)
        self.assertEqual(observed['body']|observed['sweep'],observed['all'])
        self.assertEqual(observed['prop']|observed['early']|observed['stuck']|observed['body'],observed['all'])

    def test_candidates(self):
        with tempfile.TemporaryDirectory(dir=app.DIR) as d, tempfile.TemporaryDirectory(dir=app.DIR) as e:
            a,b=Path(d),Path(e)
            for directory,i in ((a,134),(b,137)):
                file=app.UNITS[i].lower()+'.ml'
                original=self.s[3][file]
                (directory/file).write_bytes(original.replace(b'INDUCT_TAC THEN',b'INDUCT_TAC  THEN',1))
            trial,_=self.render('all',(a,b))
            self.assertEqual(trial['replacements'],['SOURCE_INDEXED_UNWRAP_ID_EQ','SOURCE_KNOT_EAGER_DEFEQ_IDENTITY'])
            self.assertEqual(trial['prerequisite_sha256'],app.PINS['all'])
            with self.assertRaisesRegex(ValueError,'conflicting candidates'):
                app.select('all',self.s,self.s[4].copy(),(a,a))
            with self.assertRaisesRegex(ValueError,'unused candidate folder'):
                app.select('early',self.s,self.s[4].copy(),(a,))
            (b/file).write_bytes(original)
            with self.assertRaisesRegex(ValueError,'no changed candidate proof retained'):
                app.select('all',self.s,self.s[4].copy(),(a,b))

    def test_missing_failed_duplicated_blocked_trace(self):
        events=['alpha','beta']
        expected=['B113_TRY alpha','B113_OK alpha','B113_TRY beta','B113_OK beta','B113_END']
        diag.check_trace(expected,events)
        for bad in (expected[:-1],expected+['B113_END'],expected[:3]+['B113_FAIL beta error','B113_END'],
                    expected[:2]+['B113_BLOCKED beta','B113_END'],expected[2:4]+expected[:2]+expected[-1:]):
            with self.assertRaises(ValueError):diag.check_trace(bad,events)

    def test_no_trace_or_guard_bypass(self):
        for options in ({'independent':False},{'trace':False}):
            with self.assertRaises(ValueError):app.assemble('all',None,**options)

    def test_mutations(self):
        file=app.UNITS[134].lower()+'.ml'
        original=self.s[3][file]
        for old,new in [(b'open Con_leche;;',b'open Source_io;;'),
                        (b'!fuel fe env e.',b'!fuel fe env e changed.'),
                        (b'source_indexedUnwrapIdDefs fe 0 e = e',b'source_indexedUnwrapIdDefs fe 0 e = e2'),
                        (b'REPEAT GEN_TAC THEN',b'CHEAT_TAC THEN'),
                        (b'SOURCE_PEEL_PIS_W;SOURCE_INDEXED_UNWRAP_ID_EQ',b'SOURCE_PEEL_PIS_W;SOURCE_INDEXED_TYPE_SORT_EQ')]:
            self.assertIn(old,original)
            changed=original.replace(old,new,1)
            with tempfile.TemporaryDirectory(dir=app.DIR) as d:
                path=Path(d)/file
                path.write_bytes(changed)
                with self.assertRaises(ValueError):app.select('all',self.s,self.s[4].copy(),(Path(d),))
        with patch.dict(self.s[3],{file:original+b' '}):
            with self.assertRaisesRegex(ValueError,'wrong staged source'):app.select('all',self.s,self.s[4].copy())
        with patch.dict(app.PINS,{'all':'0'*64}):
            with self.assertRaisesRegex(ValueError,'changed selection'):app.select('all',self.s,self.s[4].copy())

if __name__=='__main__':
    unittest.main()
