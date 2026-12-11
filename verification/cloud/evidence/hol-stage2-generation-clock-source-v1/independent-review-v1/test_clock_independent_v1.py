"""Independent pure source review; no clock producer or OS observation runs."""
import ast
import hashlib
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).absolute().parent.parent
SOURCE = ROOT / 'generation_clock_v1.py'
EXPECTED = '3039762193e6f1a2f6835d84dbd9f1da9d9ec27b9e4b6b2cab891e2c857a35ef'
RAW = SOURCE.read_bytes()
assert hashlib.sha256(RAW).hexdigest() == EXPECTED
TREE = ast.parse(RAW)
NAMES = {'require', 'sha', 'digest', 'canonical', 'strict_json', 'fields',
         'finite_time', 'identity_fields', 'ClockLedger'}
nodes = [n for n in TREE.body if isinstance(n, (ast.Import, ast.ImportFrom, ast.Assign))
         or isinstance(n, (ast.ClassDef, ast.FunctionDef)) and n.name in NAMES]
NS = {'__name__': '_independent_clock_pure_source'}
exec(compile(ast.Module(body=nodes, type_ignores=[]), str(SOURCE), 'exec'), NS)
BOOT = '99999999-1111-2222-3333-444444444444'
IDENTITY = {'pid': 31, 'start_ticks': 37, 'executable_sha256': 'a' * 64}


def receipt(elapsed=0.5):
    return {'status': 'command_passed_not_proof_accepted', 'exit_code': 0,
            'failure': None, 'elapsed_seconds': elapsed, 'runner_sha256': NS['RUNNER_SHA'],
            'proof_acceptance': False, 'full_port_complete': False}


def ledger(): return NS['ClockLedger'](100, BOOT, IDENTITY, 'b' * 64)


class IndependentClockTests(unittest.TestCase):
    def test_no_operational_definitions_loaded(self):
        self.assertFalse({'produce', '_identity', '_read_file', '_load_runner'} & set(NS))

    def test_each_raw_receipt_is_hashed_without_normalization(self):
        value = ledger(); raw = json.dumps(receipt(), indent=2).encode() + b'\n'
        value.begin(0, 101, BOOT, IDENTITY); value.finish(0, 102, BOOT, IDENTITY, raw)
        self.assertEqual(value.jobs[0]['receipt_sha256'], hashlib.sha256(raw).hexdigest())
        self.assertNotEqual(value.jobs[0]['receipt_sha256'], hashlib.sha256(NS['canonical'](receipt())).hexdigest())

    def test_receipt_negative_and_boolean_duration(self):
        for elapsed in (-1, True):
            value = ledger(); value.begin(0, 101, BOOT, IDENTITY)
            with self.subTest(elapsed=elapsed), self.assertRaises(ValueError):
                value.finish(0, 102, BOOT, IDENTITY, NS['canonical'](receipt(elapsed)))
            self.assertTrue(value.failed)

    def test_no_second_job_during_pending_first(self):
        value = ledger(); value.begin(0, 101, BOOT, IDENTITY)
        with self.assertRaises(ValueError): value.begin(1, 102, BOOT, IDENTITY)
        self.assertEqual(value.jobs, [])

    def test_final_identity_rechecked_after_all_jobs(self):
        value = ledger()
        for index in range(39):
            value.begin(index, 101 + index * 2, BOOT, IDENTITY)
            value.finish(index, 102 + index * 2, BOOT, IDENTITY, NS['canonical'](receipt()))
        with self.assertRaises(ValueError):
            value.complete(180, BOOT, {**IDENTITY, 'start_ticks': 38})

    def test_last_interval_and_finalization_both_obey7200(self):
        value = ledger()
        for index in range(39):
            value.begin(index, 101 + index * 2, BOOT, IDENTITY)
            value.finish(index, 102 + index * 2, BOOT, IDENTITY, NS['canonical'](receipt()))
        with self.assertRaises(ValueError): value.complete(7300.01, BOOT, IDENTITY)

    def test_complete_clock_has_exact_binder_keys_and_no_acceptance(self):
        value = ledger()
        for index in range(39):
            value.begin(index, 101 + index * 2, BOOT, IDENTITY)
            value.finish(index, 102 + index * 2, BOOT, IDENTITY, NS['canonical'](receipt()))
        result = value.complete(180, BOOT, IDENTITY)
        self.assertEqual(set(result), {'schema', 'clock', 'generation_started_monotonic',
            'boot_id', 'producer_identity', 'source_review_sha256', 'jobs'})
        self.assertEqual(len(result['jobs']), 39)

    def test_runner_call_is_single_and_serial_in_job_loop(self):
        producer = next(n for n in TREE.body if isinstance(n, ast.FunctionDef) and n.name == 'produce')
        calls = [n for n in ast.walk(producer) if isinstance(n, ast.Call)
                 and ast.unparse(n.func) == 'runner.run']
        self.assertEqual(len(calls), 1)
        loops = [n for n in ast.walk(producer) if isinstance(n, ast.For)
                 and ast.unparse(n.iter) == "enumerate(plan['jobs'])"]
        self.assertEqual(len(loops), 1)
        self.assertIn(calls[0], list(ast.walk(loops[0])))
        self.assertFalse(any(isinstance(n, (ast.AsyncFor, ast.AsyncFunctionDef)) for n in ast.walk(producer)))

    def test_catalogs_are_created_only_in_job38_and39_branches(self):
        producer = next(n for n in TREE.body if isinstance(n, ast.FunctionDef) and n.name == 'produce')
        late = [n for n in ast.walk(producer) if isinstance(n, ast.If)
                and ast.unparse(n.test) in ('index == 37', 'index == 38')]
        self.assertEqual(len(late), 2)
        texts = {ast.unparse(n.test): ast.unparse(n) for n in late}
        self.assertIn("_exclusive(plan['metadata_catalog'], raw)", texts['index == 37'])
        self.assertIn("_exclusive(plan['observer_catalog'], raw)", texts['index == 38'])
        self.assertIn('set(growing)', texts['index == 38'])

    def test_original_runner_hash_and_immutable_binder_are_fixed(self):
        self.assertEqual(NS['RUNNER_SHA'], 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6')
        self.assertEqual(NS['BINDER_SHA'], 'cbc7ef95bd771b174517d5e3567f16745d09ffbfc9711991dc2d4bf95a1c5131')

    def test_source_rechecks_initial_source_and_external_plan(self):
        producer = next(n for n in TREE.body if isinstance(n, ast.FunctionDef) and n.name == 'produce')
        body = ast.unparse(producer)
        self.assertIn("_pin_file(plan['source']['path'], plan['source']['sha256'])", body)
        self.assertIn('_raw_file(plan_path) == raw_plan', body)
        self.assertIn("plan_path not in plan['initial_inputs']", body)


if __name__ == '__main__': unittest.main()
