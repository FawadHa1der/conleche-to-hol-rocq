"""AST-only adapter review with fictional callbacks; adapter never imported.

Only selected function definitions/statements are evaluated. Every OS, process,
file-write, clock and stream callback reachable from them is a local fiction.
No operational module import or execution occurs.
"""
import ast
import copy
import io
import json
from pathlib import Path
from types import SimpleNamespace
import unittest

HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'reviewed-adapter-v3-hol_stage2_linux_runtime_v1.py'
TREE = ast.parse(SOURCE.read_text())
SUPERVISE = next(node for node in TREE.body if isinstance(node, ast.FunctionDef) and node.name == '_supervise_bound')
pure_path = HERE / 'test_independent_supervisor_v5.py'
pure_tree = ast.parse(pure_path.read_text())
pure_tree.body = [node for node in pure_tree.body if not isinstance(node, ast.If)]
PURE = {'__name__': '__fictional_adapter_dependencies__', '__file__': str(pure_path)}
exec(compile(pure_tree, str(pure_path), 'exec'), PURE)


class RemoveNonlocal(ast.NodeTransformer):
    def visit_Nonlocal(self, node):
        return None


def extract(name, environment, nested=True):
    body = SUPERVISE.body if nested else TREE.body
    node = copy.deepcopy(next(row for row in body if isinstance(row, ast.FunctionDef) and row.name == name))
    node = RemoveNonlocal().visit(node)
    module = ast.fix_missing_locations(ast.Module(body=[node], type_ignores=[]))
    namespace = {'__name__': '__fictional_extracted_definition__', **environment}
    exec(compile(module, str(SOURCE), 'exec'), namespace)
    if name == 'cleanup':
        helper = copy.deepcopy(next(row for row in SUPERVISE.body if isinstance(row, ast.FunctionDef) and row.name == 'harvest_pending'))
        helper = RemoveNonlocal().visit(helper)
        exec(compile(ast.fix_missing_locations(ast.Module(body=[helper], type_ignores=[])), str(SOURCE), 'exec'), namespace)
    return namespace[name], namespace


class FictionalPath:
    def __init__(self, value='/fictional/evidence'):
        self.value = value

    def __truediv__(self, other):
        return FictionalPath(self.value + '/' + other)

    def exists(self):
        return True

    def iterdir(self):
        return []


class AdapterSourceFictions(unittest.TestCase):
    def test_public_activation_refuses_without_any_dependency(self):
        activate, _ = extract('activate', {}, nested=False)
        with self.assertRaises(ValueError):
            activate()

    def test_reject_publish_after_observed_monitor_fault(self):
        writes = []
        publish, _ = extract('publish', {
            'faults': ['fictional executable identity mismatch'],
            'require': PURE['SUP']['require'],
            'engine': SimpleNamespace(failure=None),
            'events': lambda: None, 'run': FictionalPath('/fictional/run'),
            '_exclusive': lambda path, data: writes.append((path.value, data)),
            'durable': lambda *args: None, 'journal': None, 'elapsed': lambda: .05,
        })
        with self.assertRaises(ValueError):
            publish({'path': 'admission-ack.txt', 'lines': ['fictional'], 'sequence': 1})
        self.assertEqual(writes, [])

    def test_reject_receipt_write_into_preexisting_unowned_directory(self):
        candidates = [node for node in ast.walk(SUPERVISE)
                      if isinstance(node, ast.If) and isinstance(node.test, ast.Name) and node.test.id == 'evidence_owned']
        self.assertEqual(len(candidates), 1)
        writes = []
        environment = {'evidence': FictionalPath(), 'evidence_owned': False, 'evidence_created': False,
                       'expected_binding_sha': 'b' * 64, 'final': {},
                       '_json': lambda path, data: writes.append(path.value), '_directory_sync': lambda path: None}
        exec(compile(ast.Module(body=[candidates[0]], type_ignores=[]), str(SOURCE), 'exec'), environment)
        self.assertEqual(writes, [], 'refused stale directory must remain untouched')

    def test_new_adopted_wait_identity_is_bound_before_reap(self):
        model = PURE['ready_proof']()
        model.failed('fictional failure', [PURE['BASE'], PURE['PROOF']])
        unknown = PURE['process'](500, 100, 'Z')
        replies = iter([SimpleNamespace(si_pid=500), None])
        ownership_at_wait = []

        def waitpid(pid, options):
            ownership_at_wait.append((pid, 5000) in model.termination_only)
            return pid, 0

        fake_os = SimpleNamespace(P_ALL=0, WEXITED=1, WNOHANG=2, WNOWAIT=4,
                                  waitid=lambda *args: next(replies), waitpid=waitpid,
                                  waitstatus_to_exitcode=lambda status: status >> 8,
                                  getpid=lambda: 100)
        function, environment = extract('collect_direct_waits', {
            'os': fake_os, '_one': lambda pid: copy.deepcopy(unknown),
            'engine': model, 'require': PURE['SUP']['require'],
            'terminal_status': PURE['SUP']['terminal_status'], 'waits': {},
            'cleanup_record': lambda value: None, 'proc': SimpleNamespace(pid=200, returncode=None),
        })
        function()
        self.assertEqual(ownership_at_wait, [True], 'actual newly adopted zombie must be owned before its identity disappears')
        self.assertIn((500, 5000), model.termination_only)

    def test_cleanup_recovers_already_reaped_pending_nested_status(self):
        model = PURE['terminal_zombie']()
        live = {row['pid']: copy.deepcopy(row) for row in (PURE['BASE'], PURE['PROOF'])}
        waits = {}
        signalled = []

        def signal(pid, start, number):
            row = live.pop(pid, None)
            if row is not None:
                signalled.append(row)
            return row is not None

        def collect():
            for row in signalled:
                waits[(row['pid'], row['start_ticks'])] = {'pid': row['pid'], 'start_ticks': row['start_ticks'],
                    'wait_status': 15, 'observation': 'host_wait', 'reaped': True}
            signalled.clear()

        clock = iter(range(100))
        fake_time = SimpleNamespace(monotonic=lambda: next(clock), sleep=lambda seconds: None)
        function, environment = extract('cleanup', {
            'engine': model, 'stopped': SimpleNamespace(set=lambda: None), 'monitor': None,
            '_table': lambda: copy.deepcopy(list(live.values())), 'waits': waits,
            'signal': SimpleNamespace(SIGTERM=15, SIGKILL=9), 'time': fake_time,
            'table_rows': PURE['SUP']['table_rows'], 'owned': PURE['SUP']['owned'],
            'require': PURE['SUP']['require'],
            '_pidfd_signal': signal, 'collect_direct_waits': collect, 'os': SimpleNamespace(getpid=lambda: 100),
            'job': SimpleNamespace(memory_sample=PURE['memory']), 'disk': lambda: 20 * 2 ** 30,
            'elapsed': lambda: model.elapsed + .01,
            'cleanup_events': lambda: None, 'cleanup_record': lambda value: None,
            'cleanup_io_errors': [], 'cleanup_verified': False,
            'binding': {'nonce': PURE['NONCE'], 'request_digest': PURE['REQUEST']},
            'run': FictionalPath('/fictional/run'),
            '_lines': lambda directory, name: ['400', 'exit=0', PURE['NONCE'], PURE['REQUEST']],
        })
        try:
            result = function('fictional failure after terminal parent reap before main consumption')
        except ValueError as exc:
            self.fail('held zero-status zombie plus exact pending parent report must be collected: ' + str(exc))
        self.assertEqual(result['status'], 'failed_collected')

    def test_monitor_fault_latches_under_mutex(self):
        locked = []
        observed = []

        class Mutex:
            def __enter__(self):
                locked.append(True)

            def __exit__(self, *args):
                locked.pop()

        def reject(message):
            observed.append(bool(locked))
            raise ValueError(message)

        def bad_table():
            raise ValueError('fictional incomplete process snapshot')

        function, environment = extract('sample_loop', {
            'stopped': SimpleNamespace(is_set=lambda: False), 'mutex': Mutex(),
            '_table': bad_table, 'faults': [], 'engine': SimpleNamespace(reject=reject),
        })
        function()
        self.assertEqual(observed, [True])
        self.assertTrue(environment['faults'])

    def test_cleanup_record_io_failure_is_captured(self):
        errors = []

        def broken_journal(*args):
            raise OSError('fictional evidence fsync failure')

        function, _ = extract('cleanup_record', {'durable': broken_journal, 'journal': None, 'cleanup_io_errors': errors})
        function({'host_action': 'fictional_terminal_wait'})
        self.assertEqual(errors, ['OSError: fictional evidence fsync failure'])

    def test_launch_window_defers_signal_until_child_handle_available(self):
        function, environment = extract('fault', {'faults': [], 'launching': True})
        function(15, None)
        self.assertEqual(environment['faults'], ['received signal 15'])

    def test_repeated_signal_cannot_unwind_cleanup_retry_before_verified(self):
        outer = next(node for node in SUPERVISE.body if isinstance(node, ast.Try) and node.finalbody)
        prefix = []
        for node in outer.finalbody:
            prefix.append(node)
            if isinstance(node, ast.While):
                break
        self.assertIsInstance(prefix[-1], ast.While)
        calls = []
        environment = {}

        def emergency(reason):
            calls.append(reason)
            if len(calls) == 1:
                raise OSError('fictional first cleanup failure')
            environment['cleanup_verified'] = True
            return {'status': 'initialization_failure_terminal_collected'}

        def signal_during_retry(seconds):
            environment['fault'](15, None)

        function, environment = extract('fault', {
            'faults': [], 'launching': False, 'launch_attempted': True,
            'cleanup_verified': False, 'engine': None, 'final': {'failure': 'fictional launch failure'},
            'stopped': SimpleNamespace(set=lambda: None), 'monitor': None,
            'emergency_cleanup': emergency, 'cleanup_record': lambda row: None,
            'time': SimpleNamespace(sleep=signal_during_retry),
        })
        try:
            exec(compile(ast.Module(body=prefix, type_ignores=[]), str(SOURCE), 'exec'), environment)
        except InterruptedError as exc:
            self.fail('a repeated signal unwound incomplete lock-retaining cleanup: ' + str(exc))
        self.assertTrue(environment['cleanup_verified'])
        self.assertEqual(len(calls), 2)

    def test_cleanup_does_not_kill_parent_before_pending_report_publication(self):
        model = PURE['terminal_zombie']()
        live = {row['pid']: copy.deepcopy(row) for row in (PURE['BASE'], PURE['PROOF'])}
        waits = {}
        signalled = []
        publication_polls = []

        class PublishingPath(FictionalPath):
            def __truediv__(self, other):
                return self

            def exists(self):
                publication_polls.append(True)
                return len(publication_polls) >= 2

        def signal(pid, start, number):
            row = live.pop(pid, None)
            if row is not None:
                signalled.append(row)
            return row is not None

        def collect():
            for row in signalled:
                waits[(row['pid'], row['start_ticks'])] = {'pid': row['pid'], 'start_ticks': row['start_ticks'],
                    'wait_status': 15, 'observation': 'host_wait', 'reaped': True}
            signalled.clear()

        clock = iter(range(1000))
        function, environment = extract('cleanup', {
            'engine': model, 'stopped': SimpleNamespace(set=lambda: None), 'monitor': None,
            '_table': lambda: copy.deepcopy(list(live.values())), 'waits': waits,
            'signal': SimpleNamespace(SIGTERM=15, SIGKILL=9),
            'time': SimpleNamespace(monotonic=lambda: next(clock), sleep=lambda seconds: None),
            'table_rows': PURE['SUP']['table_rows'], 'owned': PURE['SUP']['owned'],
            'require': PURE['SUP']['require'],
            '_pidfd_signal': signal, 'collect_direct_waits': collect, 'os': SimpleNamespace(getpid=lambda: 100),
            'job': SimpleNamespace(memory_sample=PURE['memory']), 'disk': lambda: 20 * 2 ** 30,
            'elapsed': lambda: model.elapsed + .01,
            'cleanup_events': lambda: None, 'cleanup_record': lambda value: None,
            'cleanup_io_errors': [], 'cleanup_verified': False,
            'binding': {'nonce': PURE['NONCE'], 'request_digest': PURE['REQUEST']},
            'run': PublishingPath('/fictional/run'),
            '_lines': lambda directory, name: ['400', 'exit=0', PURE['NONCE'], PURE['REQUEST']],
        })
        try:
            result = function('fictional failure between parent waitpid and report publication')
        except ValueError as exc:
            self.fail('cleanup lost the observed nested child status before its parent report could publish: ' + str(exc))
        self.assertEqual(result['status'], 'failed_collected')


if __name__ == '__main__':
    buffer = io.StringIO()
    result = unittest.TextTestRunner(stream=buffer, verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(AdapterSourceFictions))
    record = {'scope': 'AST-selected adapter snippets with fictional OS/IO callbacks only; operational adapter not imported/run',
              'tests_run': result.testsRun, 'successful': result.wasSuccessful(),
              'failures': [{'test': str(test), 'traceback': trace} for test, trace in result.failures],
              'errors': [{'test': str(test), 'traceback': trace} for test, trace in result.errors],
              'source_pin': json.loads((HERE / 'reviewed-final-source-pins-v5.json').read_text()),
              'proof_acceptance': False}
    with (HERE / 'independent-adapter-results-v3.json').open('x') as stream:
        json.dump(record, stream, indent=2); stream.write('\n')
    with (HERE / 'independent-adapter-output-v3.txt').open('x') as stream:
        stream.write(buffer.getvalue())
    print(buffer.getvalue())
    raise SystemExit(0 if result.wasSuccessful() else 1)
