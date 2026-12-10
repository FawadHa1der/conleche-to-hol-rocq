"""Independent fictional regressions against exclusive reviewed source copies.

No real /proc, process, resource, installed provider, compiler or artifact input
is used. Required rejection tests intentionally fail on defects in the original
candidate; every original candidate byte and the initial result are retained.
"""
import ast
import copy
import hashlib
import io
import json
from pathlib import Path
import unittest


HERE = Path(__file__).resolve().parent


def pure_source(name, injected=None, removed_import=None):
    version = 'v5' if name in ('hol_stage2_linux_supervisor_v1.py', 'hol_stage2_linux_runtime_contract_v1.py') else 'v1'
    path = HERE / ('reviewed-' + version + '-' + name)
    tree = ast.parse(path.read_text())
    body = []
    for statement in tree.body:
        if isinstance(statement, ast.ImportFrom):
            assert statement.module == removed_import
            continue
        if isinstance(statement, ast.Import):
            assert {alias.name for alias in statement.names} <= {'hashlib', 'json', 're', 'copy', 'math'}
        else:
            assert isinstance(statement, (ast.Expr, ast.Assign, ast.FunctionDef, ast.ClassDef))
        body.append(statement)
    namespace = {'__name__': '__independent_pure_source__', **(injected or {})}
    exec(compile(ast.Module(body=body, type_ignores=[]), str(path), 'exec'), namespace)
    return namespace


SUP = pure_source('hol_stage2_linux_supervisor_v1.py')
AUDIT = pure_source('hol_stage2_linux_audit_v1.py')
GATE = pure_source('hol_stage2_linux_runtime_contract_v1.py',
                   {key: AUDIT[key] for key in ('audit_log', 'validate_full_state', 'require', 'natural', 'contract_from_bytes')},
                   'hol_stage2_linux_audit_v1')
RAW_CONTRACT = (HERE / 'reviewed-v1-exact-audit-contract.json').read_bytes()
DATA = AUDIT['contract_from_bytes'](RAW_CONTRACT)
fixture_tree = ast.parse((HERE / 'reviewed-v1-test_stage2_audit_source.py').read_text())
fixture_names = {'atom', 'ty', 'const', 'variable', 'apply', 'abstract', 'forall', 'hx', 'state', 'fixture'}
fixture_values = {'BOOL', 'FUN', 'TVAR', 'FORALL_SCHEMA', 'FORALL_BOOL'}
selected = [node for node in fixture_tree.body
            if isinstance(node, ast.FunctionDef) and node.name in fixture_names
            or isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id in fixture_values for t in node.targets)]
FIXTURE = {'DATA': DATA}
exec(compile(ast.Module(body=selected, type_ignores=[]), '<selected-pure-fixture-definitions>', 'exec'), FIXTURE)

GIB = 2 ** 30
NONCE = 'a' * 64
REQUEST = 'b' * 64
DIGEST = 'c' * 64
EXE = {'path': '/fictional/ocamlrun', 'dev': 1, 'ino': 2, 'size': 3,
       'mtime_ns': 4, 'ctime_ns': 5, 'sha256': 'd' * 64}


def memory(available=16 * GIB, oom=0):
    return {'host_total_bytes': 32 * GIB, 'host_available_bytes': available,
            'scope': 'visible cgroup v2 ancestors; host ancestors outside namespace are unobservable',
            'cgroups': [{'path': '/fictional', 'usage_bytes': 0,
                        'limits_bytes': {'memory.max': 32 * GIB, 'memory.high': None},
                        'events': {'oom': oom, 'oom_kill': 0}}],
            'effective_headroom_bytes': available}


def process(pid, ppid, state='S', group=None, status=0, rss=1024):
    return {'pid': pid, 'ppid': ppid, 'state': state, 'pgrp': pid if group is None else group,
            'session': pid if group is None else group, 'start_ticks': pid * 10,
            'rss_bytes': rss, 'wait_status': status}


BASE = process(200, 100)
PROOF = process(300, 200)
TERM = process(400, 300)


def machine(generation=0):
    return SUP['Supervisor'](100, 200, EXE, NONCE, REQUEST, generation, memory(), 20 * GIB)


def observe(model, rows, elapsed=None, mem=None):
    if elapsed is None:
        elapsed = model.elapsed + .05
    return model.observe(copy.deepcopy(rows), {row['pid']: copy.deepcopy(EXE) for row in rows},
                         memory() if mem is None else mem, 20 * GIB, elapsed)


def ack(model, role):
    labels = {'baseline': 'baseline', 'proof': 'admission', 'terminal': 'terminal-ready'}
    identity = model.roles[role]
    return model.acknowledge(role, [labels[role], str(identity['pid']), str(identity['ppid']), NONCE, REQUEST], DIGEST, model.elapsed)


def ready_proof():
    model = machine()
    observe(model, [BASE])
    ack(model, 'baseline')
    observe(model, [BASE, PROOF])
    ack(model, 'proof')
    return model


def ready_terminal():
    model = ready_proof()
    model.audited(DIGEST, ['postaudit-ready', '300', '200', NONCE, REQUEST], model.elapsed)
    observe(model, [BASE, PROOF, TERM])
    ack(model, 'terminal')
    return model


def terminal_zombie():
    model = ready_terminal()
    observe(model, [BASE, PROOF, process(400, 300, 'Z')])
    model.zombie('terminal')
    return model


def collected():
    model = terminal_zombie()
    observe(model, [BASE, PROOF])
    model.reaped_child('terminal', ['400', 'exit=0', NONCE, REQUEST], [BASE, PROOF])
    observe(model, [BASE, process(300, 200, 'Z')])
    model.zombie('proof')
    observe(model, [BASE])
    model.reaped_child('proof', ['300', 'exit=0', NONCE, REQUEST], [BASE])
    observe(model, [process(200, 100, 'Z')])
    model.zombie('baseline')
    model.baseline_wait(200, 0)
    return model


def state_log(phase, state):
    lines = []
    for kind in ('TERM', 'TYPE', 'CONSTANT'):
        for row in state[kind]:
            lines.append('\t'.join(['CLOUD_STAGE2_STATE_' + kind, phase, *row]))
    counts = [sum(row[0] == kind for row in state['TERM']) for kind in ('AXIOM', 'DEFINITION', 'REWRITE')]
    counts += [len(state['TYPE']), len(state['CONSTANT'])]
    lines.append('\t'.join(['CLOUD_STAGE2_STATE_END', phase, *map(str, counts)]))
    return '\n'.join(lines) + '\n'


def gate_fixture():
    audit, before, after = FIXTURE['fixture']()
    log = state_log('BASELINE', before) + audit + state_log('POSTAUDIT', after) + state_log('TERMINAL', after)
    return log, audit, before, after


def terminal_gate(log, before, after, load_units=None):
    loads = DATA['exact_load_order'] if load_units is None else load_units
    baseline_units = ['FictionalBaselineProvider']
    registry = '\n'.join(sorted(baseline_units + loads)) + '\n'
    return GATE['terminal_gate'](log, RAW_CONTRACT, before, after, registry, baseline_units, loads)


class SupervisorFictionalChecks(unittest.TestCase):
    @staticmethod
    def failure_waits_for_pending():
        return [{'pid': pid, 'start_ticks': pid * 10, 'wait_status': 15 if pid != 400 else 0,
                 'observation': 'host_wait' if pid != 400 else 'host_held_zombie_then_absent',
                 'reaped': True} for pid in (200, 300, 400)]

    def test_failure_only_absence_preserves_observed_status_without_parent_report(self):
        model = terminal_zombie()
        model.failed('failure before parent report', [BASE, PROOF])
        result = model.finish([], memory(), 20 * GIB, model.elapsed + .05, self.failure_waits_for_pending())
        self.assertEqual(result['status'], 'failed_collected')
        self.assertNotIn('terminal', result['reaped'])
        self.assertEqual(result['events'][-1]['failure_waits'][-1]['observation'], 'host_held_zombie_then_absent')
        self.assertFalse(result['proof_acceptance'])

    def test_failure_absence_kind_cannot_finish_success(self):
        model = terminal_zombie()
        with self.assertRaises(ValueError):
            model.finish([], memory(), 20 * GIB, model.elapsed + .05, self.failure_waits_for_pending())

    def test_failure_absence_requires_original_observed_zombie_and_reap_ack(self):
        for held_without_ack in (False, True):
            model = ready_terminal()
            if held_without_ack:
                observe(model, [BASE, PROOF, process(400, 300, 'Z')])
            model.failed('fictional missing authorization', [BASE, PROOF])
            with self.subTest(held_without_ack=held_without_ack):
                with self.assertRaises(ValueError):
                    model.finish([], memory(), 20 * GIB, model.elapsed + .05, self.failure_waits_for_pending())

    def test_failure_absence_cannot_change_the_observed_os_status(self):
        model = terminal_zombie()
        model.failed('fictional failure', [BASE, PROOF])
        waits = self.failure_waits_for_pending()
        waits[-1]['wait_status'] = 256
        with self.assertRaises(ValueError):
            model.finish([], memory(), 20 * GIB, model.elapsed + .05, waits)

    def test_failure_terminal_collection_can_record_changed_oom_counters(self):
        model = terminal_zombie()
        model.failed('observed OOM failure', [BASE, PROOF])
        result = model.finish([], memory(oom=1), 20 * GIB, model.elapsed + .05, self.failure_waits_for_pending())
        self.assertEqual(result['status'], 'failed_collected')
        self.assertEqual(result['final_memory']['cgroups'][0]['events']['oom'], 1)

    def test_success_terminal_collection_still_rejects_changed_oom_counters(self):
        model = collected()
        with self.assertRaises(ValueError):
            model.finish([], memory(oom=1), 20 * GIB, model.elapsed + .05)

    def test_unrelated_kernel_zero_group_session_start_is_not_admitted(self):
        model = machine()
        kernel = {**process(2, 0), 'pgrp': 0, 'session': 0, 'start_ticks': 0}
        observe(model, [BASE, kernel])
        self.assertEqual(model.known, {200: 2000})
        self.assertEqual(set(model.last_table), {200})

    def test_zero_start_ticks_cannot_be_admitted(self):
        model = machine()
        with self.assertRaises(ValueError):
            observe(model, [{**BASE, 'start_ticks': 0}])

    def test_valid_fictional_success_stays_unaccepted(self):
        model = collected()
        result = model.finish([], memory(), 20 * GIB, model.elapsed + .05)
        self.assertEqual(result['status'], 'runtime_collected_not_proof_accepted')
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])
        self.assertEqual(set(result['reaped']), {'baseline', 'proof', 'terminal'})

    def test_own_session_before_ack_is_required(self):
        model = machine()
        observe(model, [BASE])
        ack(model, 'baseline')
        observe(model, [BASE, process(300, 200, group=200)])
        with self.assertRaises(ValueError):
            ack(model, 'proof')

    def test_second_setsid_or_return_to_parent_group_rejects(self):
        model = ready_proof()
        with self.assertRaises(ValueError):
            observe(model, [BASE, process(300, 200, group=200)])
        self.assertIsNotNone(model.failure)

    def test_unknown_child_and_unknown_group_member_reject(self):
        for unknown in (process(500, 300), process(500, 999, group=300)):
            model = ready_proof()
            with self.subTest(unknown=unknown):
                with self.assertRaises(ValueError):
                    observe(model, [BASE, PROOF, unknown])

    def test_owned_union_rss_includes_three_distinct_groups(self):
        model = ready_proof()
        model.audited(DIGEST, ['postaudit-ready', '300', '200', NONCE, REQUEST], model.elapsed)
        rows = [process(200, 100, rss=400 * 2 ** 20), process(300, 200, rss=400 * 2 ** 20), process(400, 300, rss=400 * 2 ** 20)]
        with self.assertRaises(ValueError):
            observe(model, rows)

    def test_prefork_group_overlap_counted_once(self):
        model = machine()
        observe(model, [BASE])
        ack(model, 'baseline')
        sample = observe(model, [BASE, process(300, 200, group=200)])
        self.assertEqual(sample['owned_union_rss_bytes'], 2048)
        self.assertEqual(sample['per_group_rss_bytes'], {'200': 2048})

    def test_unknown_extra_pending_child_rejects(self):
        model = machine()
        observe(model, [BASE])
        ack(model, 'baseline')
        with self.assertRaises(ValueError):
            observe(model, [BASE, PROOF, process(500, 200)])

    def test_pid_reuse_and_premature_disappearance_reject(self):
        for rows in ([BASE], [BASE, {**PROOF, 'start_ticks': 3001}]):
            model = ready_proof()
            with self.subTest(rows=rows):
                with self.assertRaises(ValueError):
                    observe(model, rows)

    def test_generation_budget_and_live_memory_guard(self):
        model = machine(generation=7199)
        with self.assertRaises(ValueError):
            observe(model, [BASE], elapsed=2)
        model = machine()
        with self.assertRaises(ValueError):
            observe(model, [BASE], mem=memory(6 * GIB))

    def test_nonzero_nested_os_status_rejects(self):
        model = ready_terminal()
        observe(model, [BASE, PROOF, process(400, 300, 'Z', status=256)])
        with self.assertRaises(ValueError):
            model.zombie('terminal')

    def test_reject_failed_collection_without_observed_or_reaped_statuses(self):
        model = ready_proof()
        model.failed('fictional failure', [BASE, PROOF])
        with self.assertRaises(ValueError):
            model.finish([], memory(), 20 * GIB, model.elapsed + .05)

    def test_reject_failed_collection_when_launched_baseline_never_observed(self):
        model = machine()
        model.failed('before first sample', [])
        with self.assertRaises(ValueError):
            model.finish([], memory(), 20 * GIB, .05)

    def test_reject_final_success_below_memory_reserve(self):
        model = collected()
        with self.assertRaises(ValueError):
            model.finish([], memory(1), 20 * GIB, model.elapsed + .05)

    def test_final_event_uses_terminal_observation_time(self):
        model = collected()
        final_time = model.elapsed + .05
        result = model.finish([], memory(), 20 * GIB, final_time)
        self.assertEqual(result['events'][-1]['elapsed_seconds'], final_time)

    def test_reject_unknown_child_in_nested_reap_table(self):
        model = terminal_zombie()
        with self.assertRaises(ValueError):
            model.reaped_child('terminal', ['400', 'exit=0', NONCE, REQUEST], [BASE, PROOF, process(500, 300)])

    def test_reject_wrong_parent_session_in_nested_reap_table(self):
        model = terminal_zombie()
        with self.assertRaises(ValueError):
            model.reaped_child('terminal', ['400', 'exit=0', NONCE, REQUEST], [BASE, process(300, 200, group=999)])

    def test_reject_retry_after_bad_ack_instead_of_latching_failure(self):
        model = machine()
        observe(model, [BASE])
        with self.assertRaises(ValueError):
            model.acknowledge('baseline', ['wrong'], DIGEST, model.elapsed)
        self.assertIsNotNone(model.failure)
        with self.assertRaises(ValueError):
            ack(model, 'baseline')

    def test_reject_retry_after_bad_audit_instead_of_latching_failure(self):
        model = ready_proof()
        with self.assertRaises(ValueError):
            model.audited(DIGEST, ['wrong'], model.elapsed)
        self.assertIsNotNone(model.failure)

    def test_reject_sampling_gap_longer_than_declared_period(self):
        model = machine()
        observe(model, [BASE], elapsed=.05)
        with self.assertRaises(ValueError):
            observe(model, [BASE], elapsed=100)

    def test_reject_stale_sample_at_ack(self):
        model = machine()
        observe(model, [BASE])
        with self.assertRaises(ValueError):
            model.acknowledge('baseline', ['baseline', '200', '100', NONCE, REQUEST], DIGEST, model.elapsed + .101)
        self.assertIsNotNone(model.failure)

    def test_reject_ack_after_generation_deadline(self):
        model = machine(generation=7199.95)
        observe(model, [BASE], elapsed=.01)
        with self.assertRaises(ValueError):
            model.acknowledge('baseline', ['baseline', '200', '100', NONCE, REQUEST], DIGEST, .1)
        self.assertIsNotNone(model.failure)

    def test_failure_collection_requires_complete_exact_status_coverage(self):
        model = ready_proof()
        model.failed('fictional failure', [BASE, PROOF])
        waits = [{'pid': 200, 'start_ticks': 2000, 'wait_status': 15, 'observation': 'host_wait', 'reaped': True}]
        with self.assertRaises(ValueError):
            model.finish([], memory(), 20 * GIB, model.elapsed + .05, waits)

    def test_reject_nonterminal_failure_wait_status(self):
        for status in (0x137f, 0xffff):
            model = ready_proof()
            model.failed('fictional failure', [BASE, PROOF])
            waits = [{'pid': pid, 'start_ticks': pid * 10, 'wait_status': status,
                      'observation': 'host_wait', 'reaped': True} for pid in (200, 300)]
            with self.subTest(status=status):
                with self.assertRaises(ValueError):
                    model.finish([], memory(), 20 * GIB, model.elapsed + .05, waits)

    def test_final_headroom_contributes_to_reported_minimum(self):
        model = collected()
        result = model.finish([], memory(8 * GIB), 20 * GIB, model.elapsed + .05)
        self.assertEqual(result['minimum_headroom_bytes'], 8 * GIB)


class RawGateFictionalChecks(unittest.TestCase):
    def setUp(self):
        self.log, self.audit, self.before, self.after = gate_fixture()

    def test_valid_raw_gate_is_consistency_only(self):
        result = terminal_gate(self.log, self.before, self.after)
        self.assertFalse(result['audit']['accepted'])
        self.assertEqual(len(result['units']), 36)

    def test_reject_states_emitted_before_exact_audit(self):
        changed = state_log('BASELINE', self.before) + state_log('POSTAUDIT', self.after) + state_log('TERMINAL', self.after) + self.audit
        with self.assertRaises(ValueError):
            terminal_gate(changed, self.before, self.after)

    def test_reject_changed_embedded_baseline(self):
        changed_before = copy.deepcopy(self.before)
        next(row for row in changed_before['TERM'] if row[0] == 'DEFINITION')[-1] = FIXTURE['hx'](FIXTURE['const']('F'))
        changed = state_log('BASELINE', changed_before) + self.audit + state_log('POSTAUDIT', self.after)
        with self.assertRaises(ValueError):
            GATE['postaudit_gate'](changed, RAW_CONTRACT, self.before)

    def test_reject_changed_embedded_postaudit(self):
        changed_after = copy.deepcopy(self.after)
        next(row for row in changed_after['TERM'] if row[0] == 'DEFINITION')[-1] = FIXTURE['hx'](FIXTURE['const']('F'))
        changed = state_log('BASELINE', self.before) + self.audit + state_log('POSTAUDIT', changed_after) + state_log('TERMINAL', self.after)
        with self.assertRaises(ValueError):
            terminal_gate(changed, self.before, self.after)

    def test_reject_invented_or_reordered_35_load_units(self):
        for names in (['Invented%02d' % i for i in range(35)], list(reversed(DATA['exact_load_order']))):
            with self.subTest(names=names[:2]):
                with self.assertRaises(ValueError):
                    terminal_gate(self.log, self.before, self.after, names)

    def test_reject_unterminated_unknown_protocol_after_complete_state(self):
        for fragment in ('[DYNAMIC RESTORE STAGE2 UNKNOWN] payload', 'CLOUD_STAGE2_STATE_UNKNOWN\tTERMINAL\tx'):
            with self.subTest(fragment=fragment):
                with self.assertRaises(ValueError):
                    terminal_gate(self.log + fragment, self.before, self.after)

    def test_reject_complete_unknown_protocol_after_complete_state(self):
        with self.assertRaises(ValueError):
            terminal_gate(self.log + '[DYNAMIC RESTORE STAGE2 UNKNOWN] payload\n', self.before, self.after)

    def test_reject_phase_count_and_exact_registry_drift(self):
        with self.assertRaises(ValueError):
            terminal_gate(self.log.replace('CLOUD_STAGE2_STATE_END\tBASELINE\t3\t2',
                                          'CLOUD_STAGE2_STATE_END\tBASELINE\t3\t3'), self.before, self.after)
        with self.assertRaises(ValueError):
            GATE['registry']('Unexpected\n', ['Expected'])

    def test_reject_non_lf_registry_row_separators(self):
        for separator in ('\v', '\f', '\x85', '\u2028', '\u2029'):
            with self.subTest(separator=repr(separator)):
                with self.assertRaises(ValueError):
                    GATE['registry']('A' + separator + 'B\n', ['A', 'B'])

    def test_reject_non_lf_state_row_separators(self):
        for separator in ('\v', '\f', '\x85', '\u2028', '\u2029'):
            before = state_log('BASELINE', self.before).rstrip('\n').replace('\n', separator) + '\n'
            changed = before + self.audit + state_log('POSTAUDIT', self.after) + state_log('TERMINAL', self.after)
            with self.subTest(separator=repr(separator)):
                with self.assertRaises(ValueError):
                    terminal_gate(changed, self.before, self.after)


if __name__ == '__main__':
    buffer = io.StringIO()
    suite = unittest.defaultTestLoader.loadTestsFromModule(__import__(__name__))
    result = unittest.TextTestRunner(stream=buffer, verbosity=2).run(suite)
    summary = {'schema': 'independent_supervisor_fictional_source_review_v5',
               'scope': 'pure fictional source tests; no observed runtime, process, provider, resource or proof evidence',
               'tests_run': result.testsRun, 'failures': [{'test': str(test), 'traceback': trace} for test, trace in result.failures],
               'errors': [{'test': str(test), 'traceback': trace} for test, trace in result.errors],
               'successful': result.wasSuccessful(), 'proof_acceptance': False,
               'source_pins': [json.loads((HERE / name).read_text()) for name in ('reviewed-source-pins-v1.json', 'reviewed-source-pins-v2.json', 'reviewed-source-pins-v3.json', 'reviewed-final-source-pins-v4.json', 'reviewed-final-source-pins-v5.json')],
               'test_source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    with (HERE / 'independent-fictional-results-v5.json').open('x') as stream:
        json.dump(summary, stream, indent=2); stream.write('\n')
    with (HERE / 'independent-fictional-output-v5.txt').open('x') as stream:
        stream.write(buffer.getvalue())
    print(buffer.getvalue())
    raise SystemExit(0 if result.wasSuccessful() else 1)
