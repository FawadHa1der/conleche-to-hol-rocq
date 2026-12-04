"""Independent fake-only attacks against the frozen HOL100 candidate."""
import copy
import hashlib
import inspect
import json
import os
from pathlib import Path
import shutil
import sys
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
DEST = CLOUD / 'evidence/hol-remaining100-independent-source-v1'
sys.path.insert(0, str(CLOUD))


def guard(event, args):
    if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.posix_spawn'):
        raise RuntimeError('actual process forbidden')
    if event == 'open' and isinstance(args[0], (str, bytes, os.PathLike)):
        p = os.fsdecode(args[0])
        if '/workspace/.proof-native' in p:
            raise RuntimeError('actual proof/native/toolchain paths forbidden')


sys.addaudithook(guard)
import test_hol_remaining100_v1 as fixtures
import hol_remaining100_contract_v1 as c
import hol_remaining100_evidence_v1 as e
import hol_remaining100_snapshot_v1 as sm
import review_hol_remaining100_v1 as auditor

COUNTEREXAMPLES = []
OUTCOMES = []


class ReceiptAttacks(fixtures.ReceiptTests):
    # Only independent methods from this class are selected below.
    def rejected(self, label, mutate):
        a, entry, receipt = self.fixture()
        request = json.loads((a / 'request.json').read_text())
        mutate(a, entry, receipt, request)
        try:
            snap = sm.Snapshot()
            e.verify_command(snap, entry)
            snap.finish()
        except (ValueError, TypeError, KeyError, FileNotFoundError) as error:
            OUTCOMES.append({'attack': label, 'rejected': True, 'exception': type(error).__name__, 'message': str(error)})
            return
        target = DEST / 'counterexamples' / label
        shutil.copytree(self.root, target)
        (target / 'entry.json').write_text(json.dumps(entry, indent=2, sort_keys=True) + '\n')
        COUNTEREXAMPLES.append({'attack': label, 'accepted_by_real_receipt_verifier_and_finish': True,
                               'fixture': str(target.relative_to(ROOT)), 'scope': 'Fictional files only; no execution or proof evidence.'})
        OUTCOMES.append({'attack': label, 'rejected': False})
        self.fail('malformed raw runner evidence accepted: ' + label)

    @staticmethod
    def persist(a, entry, receipt, request):
        fixtures.js(a / 'request.json', request)
        receipt['evidence_files']['request.json'] = fixtures.sha(a / 'request.json')
        fixtures.js(a / 'receipt.json', receipt)
        entry['receipt_sha256'] = fixtures.sha(a / 'receipt.json')

    def test_exit_bool(self):
        def change(a, en, r, q):
            r['exit_code'] = False
            self.persist(a, en, r, q)
        self.rejected('exit_code_boolean_false', change)

    def test_exit_float(self):
        def change(a, en, r, q):
            r['exit_code'] = 0.0
            self.persist(a, en, r, q)
        self.rejected('exit_code_float_zero', change)

    def test_schema_bool(self):
        def change(a, en, r, q):
            r['schema'] = q['schema'] = True
            self.persist(a, en, r, q)
        self.rejected('schema_boolean_true', change)

    def test_schema_float(self):
        def change(a, en, r, q):
            r['schema'] = q['schema'] = 1.0
            self.persist(a, en, r, q)
        self.rejected('schema_float_one', change)

    def test_duplicate_request_key(self):
        def change(a, en, r, q):
            (a / 'request.json').write_text('{"schema":999,' + json.dumps(q)[1:])
            r['evidence_files']['request.json'] = fixtures.sha(a / 'request.json')
            fixtures.js(a / 'receipt.json', r)
            en['receipt_sha256'] = fixtures.sha(a / 'receipt.json')
        self.rejected('duplicate_request_schema', change)

    def test_duplicate_receipt_key(self):
        def change(a, en, r, q):
            (a / 'receipt.json').write_text('{"exit_code":37,' + json.dumps(r)[1:])
            en['receipt_sha256'] = fixtures.sha(a / 'receipt.json')
        self.rejected('duplicate_receipt_exit', change)

    def test_resource_bool(self):
        def change(a, en, r, q):
            r['children_peak_rss_kib'] = True
            self.persist(a, en, r, q)
        self.rejected('resource_child_peak_bool', change)

    def test_scope_numeric_false(self):
        def change(a, en, r, q):
            r['proof_acceptance'] = q['proof_acceptance'] = 0
            self.persist(a, en, r, q)
        self.rejected('proof_acceptance_integer_zero', change)

    def test_recipe_changed_argv(self):
        a, entry, receipt = self.fixture()
        row = {'label': entry['label'], 'command': receipt['command'] + ['-unsafe'],
               'underlying_executable': str(self.root / 'exe'), 'outputs': receipt['expected_outputs'], 'seconds': 90}
        with self.assertRaises(ValueError):
            e.verify_command(sm.Snapshot(), entry, row, receipt['inputs'], self.root)
        OUTCOMES.append({'attack': 'changed_exact_recipe_argv', 'rejected': True})

    def test_receipt_unrelated_input(self):
        a, entry, receipt = self.fixture()
        with self.assertRaises(ValueError):
            e.verify_command(sm.Snapshot(), entry, growing={})
        OUTCOMES.append({'attack': 'unrelated_growing_input_map', 'rejected': True})


class TerminalAttacks(fixtures.Isolated):
    def test_late_unknown_prefix_after_identity_callback(self):
        prefix = self.root / 'prefix'; prefix.mkdir(); (prefix / 'known.cmi').write_text('known')
        snapshot = sm.Snapshot(); snapshot.tree(prefix)
        original = sm.identity; fired = False
        def late(path):
            nonlocal fired
            if not fired and inspect.currentframe().f_back.f_code.co_name == 'finish':
                fired = True; (prefix / 'unknown.cmi').write_text('late')
            return original(path)
        with patch.object(sm, 'identity', new=late):
            with self.assertRaises(ValueError): snapshot.finish()
        self.assertTrue(fired)
        OUTCOMES.append({'attack': 'unknown_prefix_file_at_final_identity_pass', 'rejected': True})

    def test_late_alias_after_identity_callback(self):
        prefix = self.root / 'prefix'; prefix.mkdir()
        a = prefix / 'a'; b = prefix / 'b'; a.write_text('same'); b.write_text('same')
        link = prefix / 'alias'; link.symlink_to(a)
        snapshot = sm.Snapshot(); snapshot.tree(prefix)
        original = sm.identity; fired = False
        def late(path):
            nonlocal fired
            if not fired and inspect.currentframe().f_back.f_code.co_name == 'finish':
                fired = True; link.unlink(); link.symlink_to(b)
            return original(path)
        with patch.object(sm, 'identity', new=late):
            with self.assertRaises(ValueError): snapshot.finish()
        self.assertTrue(fired)
        OUTCOMES.append({'attack': 'retargeted_alias_at_final_identity_pass', 'rejected': True})

    def test_late_content_after_identity_callback(self):
        prefix = self.root / 'prefix'; prefix.mkdir(); source = prefix / 'source.ml'; source.write_text('before')
        snapshot = sm.Snapshot(); snapshot.tree(prefix)
        original = sm.identity; fired = False
        def late(path):
            nonlocal fired
            if not fired and inspect.currentframe().f_back.f_code.co_name == 'finish':
                fired = True; source.write_text('after')
            return original(path)
        with patch.object(sm, 'identity', new=late):
            with self.assertRaises(ValueError): snapshot.finish()
        self.assertTrue(fired)
        OUTCOMES.append({'attack': 'changed_content_at_final_identity_pass', 'rejected': True})

    def test_dangling_alias_refused_without_byte_open(self):
        p = self.root / 'alias'; p.symlink_to(self.root / 'missing')
        with patch('os.open', side_effect=AssertionError('nonregular byte open')):
            with self.assertRaises(FileNotFoundError): sm.Snapshot().file(p)
        OUTCOMES.append({'attack': 'dangling_alias_prebyte', 'rejected': True})


class StateAttacks(fixtures.Isolated):
    def test_prior_raw_line_changed(self):
        p = self.root / 'log'; p.write_text('CLOUD_OLD_DIFFERENT\n' + fixtures.fixture_log())
        with self.assertRaises(ValueError): c.audit_log(sm.Snapshot(), p, fixtures.EXPECTED, fixtures.PRIOR, 'a'*64)
        OUTCOMES.append({'attack': 'changed_prior_raw_audit_digest', 'rejected': True})

    def test_new_definition_misreports_delta(self):
        p = self.root / 'log'; p.write_text(fixtures.fixture_log().replace('new_definitions=0', 'new_definitions=1'))
        with self.assertRaises(ValueError): c.audit_log(sm.Snapshot(), p, fixtures.EXPECTED, fixtures.PRIOR, 'a'*64)
        OUTCOMES.append({'attack': 'wrong_new_definition_delta', 'rejected': True})

    def test_constant_instance_changed(self):
        schema = ('con', 'fun', (('var', 'a'), ('var', 'a')))
        actual = ('con', 'fun', (('con', 'bool', ()), ('con', 'ind', ())))
        with self.assertRaises(ValueError): c.Decoder.instance(schema, actual)
        OUTCOMES.append({'attack': 'inconsistent_polymorphic_constant_instance', 'rejected': True})

    def test_registry_duplicate(self):
        text = fixtures.fixture_log().replace('CLOUD_REMAINING100_CONSTANT\t0',
            'CLOUD_REMAINING100_TYPE\t2\t'+fixtures.hx('bool')+'\t0\nCLOUD_REMAINING100_CONSTANT\t0')
        p = self.root / 'log'; p.write_text(text)
        with self.assertRaises(ValueError): c.audit_log(sm.Snapshot(), p, fixtures.EXPECTED, fixtures.PRIOR, 'a'*64)
        OUTCOMES.append({'attack': 'duplicate_type_registry_name', 'rejected': True})


def main():
    DEST.mkdir(exist_ok=False)
    (DEST / 'counterexamples').mkdir()
    delivery = json.loads((CLOUD / 'evidence/hol-remaining100-source-v1/delivery.json').read_text())
    pinned = {**delivery['source_pins'], **delivery['evidence_pins']}
    digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    for path, h in pinned.items():
        if digest(ROOT/path) != h: raise RuntimeError('candidate changed before tests')
    suite = unittest.TestSuite()
    suite.addTests(unittest.defaultTestLoader.loadTestsFromModule(fixtures))
    for cls in (ReceiptAttacks, TerminalAttacks, StateAttacks):
        for name in cls.__dict__:
            if name.startswith('test_'): suite.addTest(cls(name))
    with patch('fcntl.flock', side_effect=RuntimeError('proof lock forbidden')):
        with (DEST / 'tests.log').open('x') as log:
            result = unittest.TextTestRunner(stream=log, verbosity=2).run(suite)
    for path, h in pinned.items():
        if digest(ROOT/path) != h: raise RuntimeError('candidate changed after tests')
    report = {'schema': 'hol_remaining100_independent_adversarial_tests_v1', 'tests': result.testsRun,
        'failures': len(result.failures), 'errors': len(result.errors), 'counterexamples': COUNTEREXAMPLES,
        'independent_attack_outcomes': OUTCOMES, 'candidate_source_and_evidence_unchanged': True,
        'actual_proof_native_prefix_paths_forbidden': True, 'process_and_lock_calls_forbidden': True,
        'proof_acceptance': False, 'full_port_complete': False}
    (DEST / 'tests.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'tests': result.testsRun, 'failures': len(result.failures), 'errors': len(result.errors),
                      'counterexamples': [x['attack'] for x in COUNTEREXAMPLES]}, indent=2))


if __name__ == '__main__': main()
