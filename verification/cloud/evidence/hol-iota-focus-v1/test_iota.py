"""Source-only regression tests with the execution function disabled."""
import copy
import re
import unittest
from unittest.mock import patch

import diagnose_iota as d


class Iota(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source=d.prepare_common()
        cls.candidate=d.DIR/'candidates'

    def test_scopes(self):
        counts={'120-head':(5,85,459),'120':(9,112,490),'121':(9,109,485),
                '122-head':(3,80,476),'both':(18,121,514),'all':(24,150,567)}
        self.assertEqual(set(counts),set(d.CASES))
        for case,expected in counts.items():
            with self.subTest(case=case):
                pins,units,t=d.assemble(case,self.source,True,None,True)
                self.assertEqual((len(t['targets']),t['prerequisite_proofs'],len(t['events'])),expected)
                self.assertEqual(len(set(t['events'])),len(t['events']))
                self.assertEqual(sum(v.count(b'chained_check "') for v in units.values()),sum(expected[:2]))
                self.assertEqual(sum(v.count(b'B113_END') for v in units.values()),1)
                self.assertFalse(t['proof_acceptance'] or t['full_port_complete'])

    def test_independent(self):
        p,a,plain=d.assemble('all',self.source,True,self.candidate,False)
        q,b,guarded=d.assemble('all',self.source,True,self.candidate,True)
        self.assertEqual(plain['events'],guarded['events'])
        for unit,content in a.items():
            self.assertEqual(re.findall(rb'\x60[^\x60]+\x60',content),re.findall(rb'\x60[^\x60]+\x60',b[unit]))
        self.assertEqual(sum(v.count(b'B113_FAIL') for v in b.values()),24)
        self.assertEqual(sum(v.count(b'B113_BLOCKED') for v in b.values()),16)
        fire=b[d.UNITS[122].lower()]
        self.assertIn(b'failwith "incomplete iota diagnosis"',fire)
        self.assertIn(b'Source_cached_iota_certificates.iota_result_120_9',fire)
        self.assertIn(b'Source_cached_iota_inputs.iota_result_121_9',fire)

    def test_failed_trace_rejected(self):
        _,_,t=d.assemble('all',self.source,True,None,True)
        lines=[f'B113_{op} {tag}' for tag in t['events'] for op in ('TRY','OK')]+['B113_END']
        d.diag.check_trace(lines,t['events'])
        for token in ('B113_BLOCKED','B113_FAIL'):
            damaged=lines.copy()
            damaged[-2]=damaged[-2].replace('B113_OK',token)
            with self.assertRaisesRegex(ValueError,'unexpected diagnostic event'):
                d.diag.check_trace(damaged,t['events'])

    def test_unchanged_dependencies(self):
        p,orig,t=d.assemble('all',self.source)
        _,new,t2=d.assemble('all',self.source,False,self.candidate)
        self.assertEqual(t['prerequisite_sha256'],t2['prerequisite_sha256'])
        self.assertEqual(t2['replacements'],['SOURCE_IOTA_CERTS_TRUE_JOIN','SOURCE_IOTA_CERTS_FALSE_JOIN','SOURCE_CACHED_PIN_ARGS_EXACT'])
        self.assertEqual(t['targets'],t2['targets'])
        for u in orig:
            self.assertEqual(d.src.QUOTED.findall(orig[u].decode()),d.src.QUOTED.findall(new[u].decode()))
        with patch.dict(d.PINS,{'all':'0'*64}),self.assertRaisesRegex(ValueError,'changed selection'):
            d.assemble('all',self.source)
        with patch.dict(d.EDGES,{120:((),(),*d.EDGES[120][2:])}),self.assertRaisesRegex(ValueError,'changed dependency list'):
            d.assemble('all',self.source,True,None,True)

    def test_visible_opens(self):
        source=list(self.source)
        rows=source[0].copy()
        row=rows[119]=copy.deepcopy(rows[119])
        row['dependencies']['current_source_open_order'].remove(d.UNITS[111])
        source[0]=rows
        with self.assertRaisesRegex(ValueError,'missing source opens'):
            d.assemble('120',source)

    def test_reject_claim_change(self):
        row=self.source[0][119]
        name=d.UNITS[120].lower()+'.ml'
        original=self.source[3][name].decode()
        edited=original.replace('source_cachedIotaCerts []','source_cachedIotaCerts [arg]',1)
        with self.assertRaisesRegex(ValueError,'different non-tactic bytes'):
            d.bindings(row,edited,self.source[2],original)


if __name__=='__main__':
    with patch.object(d.arithmetic,'run_trial',side_effect=AssertionError('proof execution disabled')):
        unittest.main()
