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
SOURCE = HERE / 'reviewed-adapter-v1-hol_stage2_linux_runtime_v1.py'
TREE = ast.parse(SOURCE.read_text())
SUPERVISE = next(node for node in TREE.body if isinstance(node, ast.FunctionDef) and node.name == '_supervise_bound')
pure_path = HERE / 'test_independent_supervisor_v3.py'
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
                      if isinstance(node, ast.If) and isinstance(node.test, ast.Call)
                      and isinstance(node.test.func, ast.Attribute) and node.test.func.attr == 'exists'
                      and isinstance(node.test.func.value, ast.Name) and node.test.func.value.id == 'evidence']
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
            '_pidfd_signal': signal, 'collect_direct_waits': collect, 'os': SimpleNamespace(getpid=lambda: 100),
            'job': SimpleNamespace(memory_sample=PURE['memory']), 'disk': lambda: 20 * 2 ** 30,
            'elapsed': lambda: model.elapsed + .01,
            'cleanup_events': lambda: None, 'cleanup_record': lambda value: None,
            'cleanup_io_errors': [], 'cleanup_verified': False,
            'run': FictionalPath('/fictional/run'),
            '_lines': lambda directory, name: ['400', 'exit=0', PURE['NONCE'], PURE['REQUEST']],
        })
        try:
            result = function('fictional failure after terminal parent reap before main consumption')
        except ValueError as exc:
            self.fail('held zero-status zombie plus exact pending parent report must be collected: ' + str(exc))
        self.assertEqual(result['status'], 'failed_collected')


if __name__ == '__main__':
    buffer = io.StringIO()
    result = unittest.TextTestRunner(stream=buffer, verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(AdapterSourceFictions))
    record = {'scope': 'AST-selected adapter snippets with fictional OS/IO callbacks only; operational adapter not imported/run',
              'tests_run': result.testsRun, 'successful': result.wasSuccessful(),
              'failures': [{'test': str(test), 'traceback': trace} for test, trace in result.failures],
              'errors': [{'test': str(test), 'traceback': trace} for test, trace in result.errors],
              'source_pin': json.loads((HERE / 'reviewed-adapter-source-pins-v1.json').read_text()),
              'proof_acceptance': False}
    with (HERE / 'independent-adapter-results-v1.json').open('x') as stream:
        json.dump(record, stream, indent=2); stream.write('\n')
    with (HERE / 'independent-adapter-output-v1.txt').open('x') as stream:
        stream.write(buffer.getvalue())
    print(buffer.getvalue())
    raise SystemExit(0 if result.wasSuccessful() else 1)
