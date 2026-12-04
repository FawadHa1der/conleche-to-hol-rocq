#!/usr/bin/env python3
"""Pure synthetic observations only; no child commands, locks, or fixture reads."""
import sys
sys.dont_write_bytecode = True
import copy
import importlib.util
from pathlib import Path
import unittest

PATH = Path(__file__).with_name('native_followon_classifier_v1.py')
spec = importlib.util.spec_from_file_location('native_classifier', PATH)
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
CAT = c.p.read_pinned_catalogue()


def raw(text='accept\n', code=0, role='native'):
    return {'termination': 'exited', 'return_code': code, 'signal': None, 'timer_fired': False,
            'stdout': text, 'stderr': '', 'elapsed_seconds': 1.0,
            'timeout_seconds': 60 if role == 'native' else 120}


def ref(code=0, stage='decl'):
    detail = 'accepted 1 declarations' if code == 0 else ('bad (line 9)' if stage == 'line' else (
        'bad (declaration x)' if stage == 'decl' else 'bad'))
    return raw(f'verdict {code} {detail}\n', code, 'reference')


def signalled(role='native', *, timer=False):
    value = raw('', -9, role)
    value.update(termination='fixture_timeout' if timer else 'signal', signal=9, timer_fired=timer,
                 elapsed_seconds=value['timeout_seconds'] if timer else 1.0)
    return value


def rows():
    return [{'fixture_id': fid, 'entry': entry, 'role': role, 'pin_variants': 3,
             'cache_hit': False, 'no_prelude': (entry == 'check_np') if role == 'reference' else None,
             'raw': raw() if role == 'native' else ref()}
            for fid in CAT['broader_upstream_fixture_order']
            for entry in ('check', 'check_np') for role in ('native', 'reference')]


class ClassifierTests(unittest.TestCase):
    def test_native_exact_print_exit_table(self):
        cases = [('accept',0,'accept'), ('ok 1',3,'reject-front'), ('ok 0',3,'ok-other 0'),
                 ('ok 18446744073709551615',3,'ok-other 18446744073709551615'),
                 ('exhausted',3,'exhausted'), ('rejected',1,'reject-abort'),
                 ('rejected: bad',1,'reject-abort'), ('declined',2,'decline-abort'),
                 ('declined: not implemented',2,'decline-abort'), ('error',3,'error'),
                 ('error: unknown reason',3,'error')]
        for text, code, expected in cases:
            for ending in ('', '\n'):
                with self.subTest(text=text, ending=ending):
                    value = c.native_outcome(raw(text + ending, code))
                    self.assertEqual(value['outcome'], expected)
                    self.assertIs(value['printed_exit_consistent'], True)

    def test_every_native_print_wrong_ordinary_exit_fails(self):
        for text, correct in [('accept',0),('ok 1',3),('rejected',1),('declined',2),('error',3),('exhausted',3)]:
            for wrong in set(range(4)) - {correct}:
                with self.subTest(text=text, wrong=wrong):
                    result = c.classify_pair(raw(text, wrong), ref(1))
                    self.assertEqual(result['classification'], 'l-print-exit-contradiction')
                    self.assertIs(result['diagnostic_pass'], False)

    def test_front_reject_exit_three_is_not_exit_one(self):
        self.assertEqual(c.classify_pair(raw('ok 1',3), ref(3,'line'))['classification'], 'agree-reject')
        self.assertIs(c.classify_pair(raw('ok 1',1), ref(3,'line'))['comparison_failed'], True)

    def test_exact_ordinary_upstream_stage_kind_matrix(self):
        native = [('accept',0),('ok 1',3),('rejected',1),('declined',2),('error',3)]
        for stage in ('line','decl',''):
            front = 'agree-reject' if stage == 'line' else 'agree-reject, stage differs'
            abort = 'agree-reject, stage differs' if stage == 'line' else 'agree-reject'
            matrix = [
                ['agree-accept','DISAGREE-accept','DISAGREE-accept','DISAGREE-accept'],
                ['DISAGREE-reject',front,front,front],
                ['DISAGREE-reject',abort,'DISAGREE-kind',abort],
                ['l-decline','DISAGREE-kind','agree-decline','agree-decline'],
                ['l-error','agree-reject (L aborts)','agree-reject (L aborts)','agree-reject (L aborts)']]
            for (text,code), expected_row in zip(native,matrix):
                for refcode, expected in enumerate(expected_row):
                    with self.subTest(text=text, ref=refcode, stage=stage):
                        result=c.classify_pair(raw(text,code),ref(refcode,stage))
                        self.assertEqual(result['classification'],expected)
                        self.assertEqual(result['diagnostic_pass'],expected in c.DIAGNOSTIC_PASSING)
                        self.assertEqual(result['stage_differs'],'stage differs' in expected)

    def test_kind_disagreement_does_not_pass(self):
        result=c.classify_pair(raw('rejected',1),ref(2))
        self.assertIs(result['reject_decline_kind_conflict'],True)
        self.assertIs(result['diagnostic_pass'],False)
        self.assertIs(result['exact_kind_match'],False)

    def test_generic_error_keeps_weak_upstream_scope(self):
        result=c.classify_pair(raw('error: capacity',3),ref(1))
        self.assertEqual(result['classification'],'agree-reject (L aborts)')
        self.assertIs(result['native_error_claims_nothing'],True)
        self.assertIs(result['nonaccept_only_agreement'],True)
        self.assertIs(result['exact_kind_match'],False)

    def test_equal_timeouts_fail(self):
        result=c.classify_pair(signalled(timer=True),signalled('reference',timer=True))
        self.assertEqual(result['classification'],'both-timeout')
        self.assertEqual(len(result['failures']),2)
        self.assertIs(result['diagnostic_pass'],False)

    def test_equal_memouts_fail_even_when_text_looks_successful(self):
        result=c.classify_pair(raw(),ref(),native_resource_stop='memout',reference_resource_stop='memout')
        self.assertEqual(result['classification'],'both-memout')
        self.assertEqual(len(result['failures']),2)
        self.assertIs(result['diagnostic_pass'],False)

    def test_each_outer_stop_blocks_a_successful_child(self):
        for stop in c.RESOURCE_STOPS:
            with self.subTest(stop=stop):
                result=c.classify_pair(raw(),ref(),reference_resource_stop=stop)
                self.assertEqual(result['classification'],'ref-'+stop)
                self.assertIs(result['diagnostic_pass'],False)

    def test_unknown_outer_stop_cannot_disappear(self):
        for stop in ('timeout',False,[],{},0):
            with self.subTest(stop=stop):
                self.assertEqual(c.classify_pair(raw(),ref(),native_resource_stop=stop)['classification'],
                                 'l-malformed-outcome')

    def test_one_sided_failures_keep_both_failure_records(self):
        result=c.classify_pair(signalled(),signalled('reference',timer=True))
        self.assertEqual(result['classification'],'l-crash')
        self.assertEqual([r['outcome'] for r in result['failures']],['crash','timeout'])

    def test_signals_and_shell_like_codes_are_crashes(self):
        for observation in [signalled(),raw('accept',134),raw('accept',137),raw('accept',255)]:
            with self.subTest(observation=observation):
                self.assertEqual(c.classify_pair(observation,ref())['classification'],'l-crash')
        self.assertEqual(c.classify_pair(raw(),raw('verdict 0 accepted 1 declarations',134,'reference'))['classification'],
                         'ref-crash')

    def test_missing_stubs_exhaustion_and_other_words_fail(self):
        for text in ('missing 1','missing bad','stub 3','stubs unavailable','exhausted','ok 2'):
            with self.subTest(text=text):
                result=c.classify_pair(raw(text,3),ref(3))
                self.assertIs(result['diagnostic_pass'],False)
                self.assertTrue(result['failures'])

    def test_native_unknown_or_impossible_prints_fail(self):
        for text in ('',' accept','accept ','accept\naccept\n','accept\nnoise','noise\naccept',
                     'accept\r\n','ok -1','ok 01','ok +1','ok 18446744073709551616',
                     'ok '+str(c.ACCEPT_WORD),'ok '+'9'*5000,'reject','verdict 0 accepted 1 declarations',
                     'error\x00: bad','rejected\tbad','accept\n\n'):
            with self.subTest(text=text[:80]):
                self.assertIs(c.classify_pair(raw(text,3),ref(3))['diagnostic_pass'],False)

    def test_reference_code_and_print_must_match(self):
        for code in range(4):
            for wrong in set(range(4))-{code}:
                value=ref(code);value['return_code']=wrong
                self.assertEqual(c.reference_outcome(value)['outcome'],'print-exit-contradiction')

    def test_reference_unknown_duplicate_and_malformed_lines_fail(self):
        for text in ('', 'verdict 0 accepted 1 declarations\nverdict 1 bad',
                     'verdict 0 accepted 1 declarations\n verdict\t1 bad',
                     'noise\nverdict 0 accepted 1 declarations','verdict 0 accepted 1 declarations\nnoise',
                     'verdict\t0 accepted 1 declarations',' verdict 0 accepted 1 declarations',
                     'verdict 4 bad','verdict 0 nonsense','verdict 0 accepted 01 declarations'):
            with self.subTest(text=text):
                result=c.classify_pair(raw(),raw(text,0,'reference'))
                self.assertEqual(result['classification'],'ref-unknown-print')
                self.assertIs(result['diagnostic_pass'],False)

    def test_reference_stage_priority_matches_upstream(self):
        result=c.reference_outcome(raw('verdict 1 bad (declaration x) (line 9)',1,'reference'))
        self.assertEqual(result['stage'],'line')

    def test_raw_shape_and_profile_failures_are_structured(self):
        changes=[{'return_code':False},{'timer_fired':0},{'signal':9},{'termination':'memout'},
                 {'elapsed_seconds':float('nan')},{'elapsed_seconds':10**1000},
                 {'timeout_seconds':120},{'stdout':b'accept'}]
        for change in changes:
            value=raw();value.update(change)
            with self.subTest(change=list(change)):
                self.assertEqual(c.classify_pair(value,ref())['classification'],'l-malformed-outcome')
        for value in (None,[],{},'accept'):
            self.assertEqual(c.classify_pair(value,ref())['classification'],'l-malformed-outcome')

    def test_premature_timeout_is_not_a_valid_timer_observation(self):
        value=signalled(timer=True);value['elapsed_seconds']=59.99
        self.assertEqual(c.classify_pair(value,ref())['classification'],'l-malformed-outcome')

    def test_forged_raw_flags_are_never_copied(self):
        value=raw('declined',2)
        value.update(classification='agree-accept',diagnostic_pass=True,proof_acceptance=True,
                     actual_evidence_authenticated=True,full_port_complete=True,resource_stop='memout')
        result=c.classify_pair(value,ref())
        self.assertEqual(result['classification'],'l-decline')
        for field in c._scope():self.assertIs(result[field],False)
        self.assertIs(result['diagnostic_pass'],False)

    def test_expected134_is_only_a_label(self):
        ordinary=c.classify_pair(raw(),ref(),expected_exit=134)
        self.assertEqual(ordinary['classification'],'agree-accept')
        self.assertIs(ordinary['expected_134_diagnostic_only'],True)
        failed=c.classify_pair(raw('accept',134),ref(3),expected_exit=134)
        self.assertEqual(failed['classification'],'l-crash')
        timeout=c.classify_pair(signalled(timer=True),signalled('reference',timer=True),expected_exit=124)
        self.assertEqual(timeout['classification'],'both-timeout')
        with self.assertRaises(ValueError):c.classify_pair(raw(),ref(),expected_exit=True)

    def test_complete_counts_and_scope_are_diagnostics_only(self):
        result=c.classify_comparison_rows(CAT,rows())
        self.assertEqual((result['fixture_ids'],result['entry_rows'],result['raw_outcomes']),(681,1362,2724))
        self.assertEqual(len(result['unlabelled_fixture_ids']),47)
        self.assertEqual(result['classification_counts'],{'agree-accept':1362})
        self.assertEqual(sum(r['expected_134_diagnostic_only'] for r in result['rows']),2)
        self.assertEqual(sum(r['shipped_expected_exit_diagnostic_only'] is None for r in result['rows']),94)
        for field in c._scope():self.assertIs(result[field],False)
        self.assertIs(result['runtime_or_actual_audit_implemented'],False)

    def test_coverage_duplicate_missing_and_unexpected_keys_fail(self):
        allrows=rows()
        for value in (allrows[:-1],allrows+[copy.deepcopy(allrows[0])]):
            with self.assertRaises(ValueError):c.classify_comparison_rows(CAT,value)
        value=rows();value[0]['fixture_id']='e2e/unknown.ndjson'
        with self.assertRaises(ValueError):c.classify_comparison_rows(CAT,value)
        value=rows();value[0]['entry']=[]
        with self.assertRaises(ValueError):c.classify_comparison_rows(CAT,value)

    def test_wrong_modes_pins_caches_fail(self):
        for key,bad,index in [('pin_variants',True,0),('pin_variants',1,0),('cache_hit',True,0),
                              ('cache_hit',0,0),('no_prelude',False,0),('no_prelude',True,1),
                              ('no_prelude',False,3)]:
            value=rows();value[index][key]=bad
            with self.subTest(key=key,bad=bad,index=index),self.assertRaises(ValueError):
                c.classify_comparison_rows(CAT,value)

    def test_complete_coverage_preserves_failed_rows_and_ignores_forged_row_flags(self):
        value=rows();value[0]['raw']=raw('ok 1',1)
        value[0].update(diagnostic_pass=True,classification='agree-accept',proof_acceptance=True)
        value[3]['raw']=ref();value[3]['resource_stop']='memout'
        result=c.classify_comparison_rows(CAT,value)
        self.assertEqual(result['diagnostic_failed_rows'],2)
        self.assertEqual(result['rows'][0]['classification'],'l-print-exit-contradiction')
        self.assertEqual(result['rows'][1]['classification'],'ref-memout')
        self.assertIs(result['proof_acceptance'],False)


if __name__ == '__main__':
    unittest.main(verbosity=2)
