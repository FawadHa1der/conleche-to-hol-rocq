"""Source-only checks. No HOL, compiler, jobs, or proof execution."""
import re
import unittest
from unittest.mock import patch

import diagnose_batch as b

CANDIDATE=b.H/'after116'/'major119'/'through-six'


class TestBatch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pins,cls.helper,_=b.arithmetic.prepare(b.diag.ROOT,False)
        cls.core=b.src.read(b.diag.ROOT/'hol-linux-core-build-v3/hol_fast_inlined.ml',
                            b.diag.CORE_SHA,cls.pins).decode()
        cls.source=b.base.inputs(cls.pins)

    def full(self,candidate=None,trace=True):
        return b.assemble(self.source,self.pins.copy(),self.core,self.helper,trace,candidate)

    def major(self,candidate=None,trace=True):
        return b.major.assemble('119',self.source,self.pins.copy(),self.core,self.helper,trace,candidate)

    def test_fused(self):
        units,trial=self.full()
        wanted=[r['unit']+'.'+r['local_name'] for r in self.source[2]['expected_exact_exports']
                if r['local_name']!=b.EXCLUDE]
        self.assertEqual(wanted,trial['targets'])
        self.assertEqual(len(wanted),68)
        self.assertEqual(trial['omitted'],['Source_cached_whnf_loop.'+b.EXCLUDE])
        self.assertEqual(trial['prerequisite_proofs'],132)
        self.assertEqual(len(units),13)
        self.assertEqual(len(trial['events']),633)
        self.assertEqual(len(set(trial['events'])),633)
        self.assertEqual(sum(body.count(b'chained_check "') for body in units.values()),200)
        self.assertEqual(sum(body.count(b'B113_END') for body in units.values()),1)
        self.assertFalse(trial['proof_acceptance'] or trial['full_port_complete'])
        self.assertEqual(list(units)[4:],[row['unit'].lower() for row in self.source[2]['ordered_sources']])

    def test_candidate(self):
        clean,first=self.full(trace=False)
        variant,second=self.full(CANDIDATE,False)
        self.assertEqual(first['targets'],second['targets'])
        self.assertEqual(second['replacements'],['Source_cached_major_rescue'])
        self.assertEqual([k for k in clean if clean[k]!=variant[k]],['source_cached_major_rescue'])
        self.assertEqual(first['prerequisite_sha256'],second['prerequisite_sha256'])
        self.assertEqual(b.src.QUOTED.findall(clean['source_cached_major_rescue'].decode()),
                         b.src.QUOTED.findall(variant['source_cached_major_rescue'].decode()))

    def test_changed_statement_rejected(self):
        rows,providers,plan,files=self.source
        one=plan['expected_exact_exports'][0]
        altered={**plan,'expected_exact_exports':[dict(one,quotation='T'),*plan['expected_exact_exports'][1:]]}
        with self.assertRaisesRegex(ValueError,'changed exact statement'):
            b.selection((rows,providers,altered,files),None,{})

    def test_changed_dependencies_rejected(self):
        with patch.object(b,'PIN','0'*64),self.assertRaisesRegex(ValueError,'changed prerequisite selection'):
            self.full()
        units,trial=self.major(CANDIDATE)
        with patch.object(b,'EDGES',(*b.EDGES[:-1],())),self.assertRaisesRegex(ValueError,'changed direct dependencies'):
            b.independent(units,trial)

    def test_independent(self):
        for trace,variant in ((False,None),(True,CANDIDATE)):
            units,trial=self.major(variant,trace)
            original=units['after_targets']
            b.independent(units,trial)
            changed=units['after_targets']
            self.assertEqual(re.findall(rb'\x60[^\x60]+\x60',original),re.findall(rb'\x60[^\x60]+\x60',changed))
            self.assertEqual(changed.count(b'B113_FAIL '),9)
            self.assertEqual(changed.count(b'B113_BLOCKED '),5)
            self.assertEqual(changed.count(b'with Failure message ->'),9)
            self.assertEqual(changed.count(b'chained_check "'),original.count(b'chained_check "'))
            self.assertIn(b'failwith "incomplete row 119 diagnosis"',changed)
            self.assertEqual(trial['direct_dependencies'],list(b.EDGES))
            self.assertFalse(trial['proof_acceptance'] or trial['full_port_complete'])

    def test_failure_cannot_pass(self):
        units,trial=self.major(CANDIDATE)
        b.independent(units,trial)
        expected=[f'B113_{k} {v}' for v in trial['events'] for k in ('TRY','OK')]+['B113_END']
        b.diag.check_trace(expected,trial['events'])
        expected[-2]=expected[-2].replace('B113_OK','B113_FAIL')
        with self.assertRaisesRegex(ValueError,'unexpected diagnostic event'):
            b.diag.check_trace(expected,trial['events'])


if __name__=='__main__':
    with patch.object(b.arithmetic,'run_trial',side_effect=AssertionError('proof run disabled')):
        unittest.main()
