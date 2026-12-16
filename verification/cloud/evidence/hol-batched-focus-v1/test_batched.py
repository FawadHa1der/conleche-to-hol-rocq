"""Source-only regression and workload checks. No archive, executable or checked build reads."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from static_names import names, source_only, app, src, diag

# These values exclude the three unchanged support files. The full preflight binds
# all three separately through the normal arithmetic and set preparation path.
EXPECTED = {
    'all': (687,231,40,513919,'c617c5c77e64a75b1211281df99026edb0eb473ca6b5eb85723e386d5f1466e1'),
    'sweep': (580,124,13,331255,'ab109ae3fffe9a85561d52cbf00fb33d4842ec31ce9f4e7b39a5071f853bdb9d'),
    'independent': (615,159,19,389910,'f84ceaa0b4ebd8243e372d2870537f26d4361e4c75456ddab997a43cbcc25153'),
    'next': (635,179,32,424048,'52338bff7ce49e62f46bdd897cf521d3941ba86ddc5d1250978f08b0efd7c0f3'),
    'eta': (572,116,4,318727,'1f0677ce93c11bff800661a3197e4d64b0c1a9422591fe34f66c4040d81f51ef'),
    'aux': (609,153,13,376250,'dd1507f2ecd80d4a0321421b2da463274cc72b3df6482864902ef813d8f48a26'),
    'delta': (656,200,26,459803,'2469404052214251c32ff8a9541a961a7db37c3d9a35db3f930910f79558a04b'),
    'struct': (589,133,9,356295,'78f972f48e47034d32d73a57891337d5428e7a28616bd1fe899eee5b74635186'),
    'equality': (593,137,14,350787,'8d2b7ce63cece4fa2f05cfe59c11fe3f9a53ab8312399e7f5ad28bfc4d1a8e55')
}

class Batch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.s=source_only()
        cls.plan=cls.s[2]
        cls.targets=[r for r in cls.plan['expected_exact_exports'] if r['unit'] in {app.UNITS[i] for i in app.EDGES}]
        cls.equality=app.DIR.parent/'hol-fast-after-127/equality-c'
        cls.struct=app.DIR.parent/'hol-beyond-110/structural133/candidate'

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
        self.assertEqual(observed['all'],set(r['name'] for r in self.targets))
        self.assertEqual(len(observed['all']),40)
        groups=('equality','delta','eta','struct')
        self.assertEqual(set.union(*(observed[g] for g in groups)),observed['all'])
        self.assertEqual(observed['equality']|observed['delta']|observed['aux'],observed['all'])
        self.assertEqual(observed['equality']|observed['delta']|observed['independent'],observed['all'])
        for i in (0,1,3):
            print(('events','proof initializers','targets','rendered bytes')[i],sum(EXPECTED[g][i] for g in groups),'->',EXPECTED['all'][i])

    def test_combined_exact_candidates(self):
        trial,_=self.render('all',(self.equality,self.struct))
        self.assertEqual(trial['candidate_inputs'],{
            app.UNITS[128]:'f20103e93d08955f27a8aee598c7b866d729c95ac2810045582dd316312b0d43',
            app.UNITS[129]:'c84ddc545728920426f7f3c33ec934cfe6824ca141c37e1e41be32f331572ee1',
            app.UNITS[133]:'95acbf780a84b4c85ab5ff50de64ae3a6b389bd752cfba0c43c743003f52aa6b'})
        self.assertEqual(len(trial['replacements']),11)
        self.assertEqual(trial['prerequisite_sha256'],app.PINS['all'])
        self.assertEqual(len(trial['events']),687)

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
        file=app.UNITS[130].lower()+'.ml'
        original=self.s[3][file]
        for old,new in [(b'open Con_leche;;',b'open Source_io;;'),
                        (b'!fe env.',b'!fe env changed.'),
                        (b'source_indexedHeadHint fe e=',b'source_indexedHeadHint fe e2='),
                        (b'REPEAT GEN_TAC THEN',b'CHEAT_TAC THEN'),
                        (b'SOURCE_CACHED_QUICK_SIMULATION',b'SOURCE_CACHED_BOOL_TRUE_SIMULATION')]:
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

    def test_ambiguous_or_unused_candidate_folder(self):
        with self.assertRaisesRegex(ValueError,'conflicting candidates'):
            app.select('all',self.s,self.s[4].copy(),(self.equality,self.equality))
        with self.assertRaisesRegex(ValueError,'unused candidate folder'):
            app.select('eta',self.s,self.s[4].copy(),(self.struct,))

if __name__=='__main__':
    unittest.main()
