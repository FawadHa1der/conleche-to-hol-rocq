#!/usr/bin/env python3
"""Pure synthetic tests: no command launches, fixture extraction or proof lock."""
import sys
sys.dont_write_bytecode = True
import copy
import importlib.util
import json
from pathlib import Path
import unittest

PATH = Path(__file__).with_name('native_followon_protocol_v1.py')
spec = importlib.util.spec_from_file_location('native_protocol', PATH)
p = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p)
CAT = p.read_pinned_catalogue()

def outcome(code=0, timeout=300, text='accept\n'):
    return {'termination': 'exited', 'return_code': code, 'signal': None, 'timer_fired': False,
            'stdout': text, 'stderr': '', 'elapsed_seconds': 1.0, 'timeout_seconds': timeout}

def timeout(seconds):
    return {'termination': 'fixture_timeout', 'return_code': -9, 'signal': 9, 'timer_fired': True,
            'stdout': '', 'stderr': '', 'elapsed_seconds': float(seconds), 'timeout_seconds': seconds}

def expected_rows():
    result = []
    for row in CAT['expected_fixture_rows']:
        fid, expected = row['fixture_id'], row['expected_exit']
        result.append({'fixture_id': fid, 'entry': 'checker', 'cache_hit': False,
                       'raw': outcome(0 if expected == 0 else 1, p.expected_timeout(fid, expected))})
    return result

def reference_rows():
    return [{'fixture_id': row['fixture_id'], 'entry': entry, 'role': role, 'pin_variants': 3,
             'cache_hit': False, 'no_prelude': (entry == 'check_np') if role == 'reference' else None,
             'raw': outcome(0, 120 if role == 'reference' else 60,
                            'verdict 0 accepted 1 declarations\n' if role == 'reference' else 'accept\n')}
            for row in CAT['logical_streams'] for entry in ('check', 'check_np') for role in ('native', 'reference')]

class ContractTests(unittest.TestCase):
    def test_catalogue_counts_and_unlabelled(self):
        physical, logical, expected = p.validate_catalogue(CAT)
        self.assertEqual((len(physical), len(logical), len(expected)), (810,681,634))
        self.assertEqual(len(set(logical)-set(expected)),47)

    def test_duplicate_catalogue_rejected(self):
        value = copy.deepcopy(CAT)
        value['logical_streams'].append(value['logical_streams'][0])
        with self.assertRaises(ValueError): p.validate_catalogue(value)

    def test_path_escape_rejected(self):
        for name in ('/tmp/a','../a','a/../b','a//b','a/./b','a\\b','.','a\x00b'):
            with self.subTest(name=name), self.assertRaises(ValueError): p.relative_path(name)

    def test_special_expectation_ids_cannot_move(self):
        with self.assertRaises(ValueError): p.expected_timeout('e2e/other.ndjson',124)
        with self.assertRaises(ValueError): p.expected_timeout(p.ABNORMAL,3)

    def test_physical_sources_cannot_be_relabelled_support(self):
        value=copy.deepcopy(CAT)
        for row in value['physical_entries']:row['kind']='excluded_or_support'
        with self.assertRaises(ValueError):p.validate_catalogue(value)

    def test_exact_accept_vs_nonaccept(self):
        self.assertEqual(p.classify_expected('e2e/a.ndjson',0,outcome(0))['classification'],'agree_accept')
        self.assertEqual(p.classify_expected('e2e/a.ndjson',0,outcome(2))['classification'],'INCOMPLETE')
        self.assertEqual(p.classify_expected('e2e/a.ndjson',1,outcome(0))['classification'],'UNSOUND')
        self.assertEqual(p.classify_expected('e2e/a.ndjson',1,outcome(3))['classification'],'agree_nonaccept')

    def test_forged_classification_not_copied(self):
        raw = outcome(0)
        raw.update(classification='agree_nonaccept', proof_acceptance=True, full_port_complete=True)
        result = p.classify_expected('e2e/a.ndjson',1,raw)
        self.assertEqual(result['classification'],'UNSOUND')
        self.assertIs(result['proof_acceptance'],False)
        self.assertIs(result['full_port_complete'],False)

    def test_abnormal134_never_expected_native_crash(self):
        self.assertEqual(p.classify_expected(p.ABNORMAL,134,outcome(134,900))['classification'],'CRASH')
        self.assertEqual(p.classify_expected(p.ABNORMAL,134,outcome(1,900))['classification'],'agree_nonaccept')
        self.assertEqual(p.classify_expected(p.ABNORMAL,134,timeout(900))['classification'],'TIMEOUT')

    def test_only_expected124_allows_documented_timer(self):
        result = p.classify_expected(sorted(p.LOOPS)[0],124,timeout(10))
        self.assertEqual(result['classification'],'expected_timeout_observed')
        self.assertIs(result['ordinary_verdict_agreement'],False)
        self.assertIs(result['documented_timeout_observation'],True)
        self.assertEqual(p.classify_expected('e2e/a.ndjson',1,timeout(300))['classification'],'TIMEOUT')

    def test_real_signal_is_crash(self):
        raw = outcome(-9)
        raw.update(termination='signal',signal=9)
        self.assertEqual(p.classify_expected('e2e/a.ndjson',1,raw)['classification'],'CRASH')

    def test_primitive_and_consistency_checks(self):
        for changes in ({'return_code':False}, {'timer_fired':0}, {'elapsed_seconds':float('nan')},
                        {'signal':9}, {'termination':'resource_stopped'}, {'timeout_seconds':0}):
            raw = outcome();raw.update(changes)
            with self.subTest(changes=changes),self.assertRaises(ValueError):p.validate_outcome(raw)
        raw=timeout(10);raw['elapsed_seconds']=9.9
        with self.assertRaises(ValueError):p.validate_outcome(raw)

    def test_reference_print_exit_binding(self):
        self.assertEqual(p.reference_verdict(outcome(2,120,'verdict 2 declined (line 9)\n')),
                         {'verdict':'decline','stage':'line','ordinary_verdict':True})
        for code,text in ((0,'verdict 1 rejected\n'),(0,'verdict 0 x\nverdict 0 x\n'),(1,'verdict 99 bad\n'),(0,'accept\n'),(134,'verdict 1 rejected\n'),
                          (0,'verdict 0 accepted\nverdict\t1 contradiction\n'),(0,' verdict 0 accepted\n'),(0,'verdict 0 accepted\n verdict 1 contradiction\n')):
            with self.subTest(code=code,text=text),self.assertRaises(ValueError):p.reference_verdict(outcome(code,120,text))

    def test_complete_expected_dataset_has_no_actual_acceptance(self):
        result=p.check_expected_rows(CAT,expected_rows())
        self.assertEqual(result['raw_count'],634)
        self.assertEqual(result['unexpected_result_count'],0)
        self.assertEqual(result['ordinary_verdict_agreement_count'],634)
        self.assertIs(result['actual_evidence_authenticated'],False)
        self.assertIs(result['ready'],False)

    def test_empty_partial_duplicate_extra_expected_results_rejected(self):
        rows=expected_rows()
        for bad in ([],rows[:-1],rows+[rows[0]],rows+[{'fixture_id':'fake'}]):
            with self.subTest(length=len(bad)),self.assertRaises(ValueError):p.check_expected_rows(CAT,bad)

    def test_cache_and_wrong_entry_rejected(self):
        for key,value in (('cache_hit',True),('entry','check_np')):
            rows=expected_rows();rows[0][key]=value
            with self.assertRaises(ValueError):p.check_expected_rows(CAT,rows)

    def test_complete_broader_coverage_has_no_semantic_claim(self):
        result=p.check_reference_coverage(CAT,reference_rows())
        self.assertEqual((result['raw_outcomes'],result['entry_rows'],len(result['unlabelled_fixture_ids'])),(2724,1362,47))
        self.assertIs(result['semantic_result_classification_performed'],False)
        self.assertIs(result['actual_evidence_authenticated'],False)

    def test_reference_coverage_modes_counts_pins_rejected(self):
        for mutation in ('missing','duplicate','no_prelude','pins','cache','timeout'):
            rows=reference_rows()
            if mutation=='missing':rows.pop()
            elif mutation=='duplicate':rows.append(rows[0])
            elif mutation=='no_prelude':rows[1]['no_prelude']=True
            elif mutation=='pins':rows[1]['pin_variants']=True
            elif mutation=='cache':rows[0]['cache_hit']=True
            else:rows[0]['raw']['timeout_seconds']=0.001
            with self.subTest(mutation=mutation),self.assertRaises(ValueError):p.check_reference_coverage(CAT,rows)

    def test_fixed_samples_exclude_large_and_record_all_ids(self):
        order=CAT['broader_upstream_fixture_order']
        sizes={fid:100 if i%2 else 20001 for i,fid in enumerate(order)}
        for count in (12,24):
            result=p.sample_ids(CAT,sizes,count)
            self.assertEqual(len(result['selected']),count)
            self.assertEqual(len(result['excluded']),681-count)
            self.assertTrue(all(sizes[fid]<=20000 for fid in result['selected']))

    def test_samples_missing_sizes_or_shrunk_set_rejected(self):
        sizes={fid:20001 for fid in CAT['broader_upstream_fixture_order']}
        with self.assertRaises(ValueError):p.sample_ids(CAT,sizes,24)
        sizes.pop(next(iter(sizes)))
        with self.assertRaises(ValueError):p.sample_ids(CAT,sizes,12)

    def test_missing_conagua_gate_before_any_work(self):
        audit=Path(__file__).parent/'evidence/native-conleche-actual-review-v2/actual-audit.json'
        anchors={'conleche':{'raw':audit.read_bytes(),'sha256':p.CONLECHE_AUDIT_SHA}}
        with self.assertRaisesRegex(ValueError,'both completed audit anchors required'):p.check_prerequisite_summaries(anchors)

    def test_source_review_not_actual_audit(self):
        audit=Path(__file__).parent/'evidence/native-conleche-actual-review-v2/actual-audit.json'
        raw=json.dumps({'schema':'native_conagua_source_review','ready':False}).encode()
        anchors={'conleche':{'raw':audit.read_bytes(),'sha256':p.CONLECHE_AUDIT_SHA},'conagua':{'raw':raw,'sha256':p.sha_bytes(raw)}}
        with self.assertRaisesRegex(ValueError,'wrong actual audit schema'):p.check_prerequisite_summaries(anchors)

    def test_strict_json_and_no_runtime_imports(self):
        for text in ('{"x":1,"x":2}','{"x":NaN}','{"x":1e999}'):
            with self.subTest(text=text),self.assertRaises(ValueError):p.strict_json(text)
        self.assertIs(sys.dont_write_bytecode,True)
        text=PATH.read_text()
        self.assertNotIn('import subprocess',text)
        self.assertNotIn('import fcntl',text)

if __name__ == '__main__':
    unittest.main()
