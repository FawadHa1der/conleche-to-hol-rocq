"""Independent synthetic driver probes; never retain or project the real corpus."""
import sys
sys.dont_write_bytecode = True
import copy
import hashlib
import json
from pathlib import Path
import types
import unittest
from unittest.mock import patch

BASE = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
SOURCE = BASE / 'project_native_helper_setups_v1.py'
EXPECTED = 'aaaed6197bcb6222d84876ca920b6548fa70aeaa6fa103ccb944ff213f3fc3e3'
raw = SOURCE.read_bytes()
assert hashlib.sha256(raw).hexdigest() == EXPECTED
D = types.ModuleType('independent_projection_driver')
D.__file__ = str(SOURCE)
sys.modules[D.__name__] = D
exec(compile(raw, str(SOURCE), 'exec'), D.__dict__)
CODE = {}
for name, sha in D.CONTROL_PINS.items():
    if name.endswith('.py'):
        buf = (BASE / name).read_bytes()
        assert hashlib.sha256(buf).hexdigest() == sha
        CODE[name] = buf


def fixture():
    config = b'name="Pkg"\n[[lean_lib]]\nname="A"\n'
    source = b'module\nprelude\n'
    source_sha = hashlib.sha256(source).hexdigest()
    packages, workspaces, expected, phases = {}, [], [], []
    for i, version in enumerate(('4.35.0', '4.37.0-nightly-2026-10-20')):
        key = 'p' + str(i)
        state = 'F' + str(i)
        packages[key] = {'root': 'STAGED/' + key, 'config': config,
                         'sources': {'A/Root.lean': source},
                         'inventory': {'lakefile.toml': hashlib.sha256(config).hexdigest(),
                                       'A/Root.lean': source_sha}}
        workspaces.append((version, (key,), state, state + 'fresh', 1,
                           {key: '/HYPOTHETICAL/' + key}))
        phases.append({'state': state, 'project': key, 'target_names': ['A.Root']})
        expected.append({'version': version, 'fixed_targets': [[key, 'module', 'A.Root']],
                         'module_contexts': [{'key': [key, 'A.Root'],
                           'context': ['library', key, 'A'], 'source': 'A/Root.lean',
                           'sha256': source_sha}]})
    controls = dict(CODE)
    controls['native-helper-build-transition-source-plan-v1.json'] = json.dumps({'phase_templates': phases}).encode()
    controls['evidence/native-helper-context-source-v1/calculation-reviewed-candidate.json'] = json.dumps({'workspaces': expected}).encode()
    return controls, packages, tuple(workspaces)


class SyntheticProbes(unittest.TestCase):
    def setUp(self):
        # All inputs above are retained source code or literal synthetic bytes.
        # Even an accidental call to retain_inputs fails before touching a path.
        self.guards = [patch(name, side_effect=AssertionError('real operation prohibited: ' + name))
                       for name in D.REAL_OPERATIONS]
        for guard in self.guards:
            guard.start()
        self.addCleanup(lambda: [guard.stop() for guard in reversed(self.guards)])

    def invoke(self, controls=None, transform=None):
        originals, packages, workspaces = fixture()
        controls = originals if controls is None else controls
        calls = []
        original_loader = D.load_module
        def loader(name, buf):
            module = original_loader(name, buf)
            if transform and name == 'native_helper_setup_trace_semantics_v3':
                transform(module)
            return module
        with patch.object(D, 'WORKSPACES', workspaces), patch.object(D, 'load_module', loader):
            rows = D.project(controls, packages, calls)
        return rows, calls

    def test_two_synthetic_workspaces_use_source_only_values(self):
        rows, calls = self.invoke()
        self.assertEqual(calls, [])
        for i, row in enumerate(rows):
            self.assertTrue(row['source_projection_complete'])
            self.assertTrue(row['exact_source_context_closure_equal'])
            entry, = row['projected_setups']
            self.assertEqual(entry['source_display_path'], '/HYPOTHETICAL/p' + str(i) + '/./././A/Root.lean')
            self.assertEqual(entry['setup'], {'name': 'A.Root', 'package': 'Pkg', 'isModule': True,
                                             'importArts': {}, 'dynlibs': [], 'plugins': [], 'options': {}})

    def test_same_count_context_source_and_hash_mismatch_fail(self):
        for field, bad in (('context', ['library', 'p0', 'Wrong']),
                           ('source', 'Wrong.lean'), ('sha256', '0' * 64)):
            with self.subTest(field=field):
                controls, _, _ = fixture()
                key = 'evidence/native-helper-context-source-v1/calculation-reviewed-candidate.json'
                value = json.loads(controls[key])
                value['workspaces'][0]['module_contexts'][0][field] = bad
                controls[key] = json.dumps(value).encode()
                rows, calls = self.invoke(controls)
                self.assertFalse(rows[0]['source_projection_complete'])
                self.assertIn('exact source/context/hash closure mismatch', str(rows[0]['failures']))
                self.assertEqual(calls, [])

    def test_per_module_failure_is_retained_and_incomplete(self):
        def transform(module):
            def reject(self, key):
                raise ValueError('synthetic setup failure')
            module.Semantics.derive_setup = reject
        rows, calls = self.invoke(transform=transform)
        self.assertEqual(calls, [])
        for row in rows:
            self.assertFalse(row['source_projection_complete'])
            self.assertIn('synthetic setup failure', str(row['failures']))
            self.assertIn('not every selected source was projected exactly once', str(row['failures']))

    def test_guarded_actual_interface_attempts_are_recorded(self):
        for method in ('derive_trace', 'derive_outputs', 'check_trace', 'check_setup', '_bytes', '_lean', '_platform'):
            with self.subTest(method=method):
                def transform(module):
                    def attempt(self, key):
                        return getattr(self, method)(key)
                    module.Semantics.derive_setup = attempt
                rows, calls = self.invoke(transform=transform)
                self.assertEqual(calls, [method, method])
                self.assertTrue(all(not row['source_projection_complete'] for row in rows))

    def test_filesystem_attempt_is_blocked_and_retained(self):
        def transform(module):
            def attempt(self, key):
                return Path('/PROHIBITED/synthetic-only').read_bytes()
            module.Semantics.derive_setup = attempt
        rows, calls = self.invoke(transform=transform)
        self.assertEqual(calls, ['io.open', 'io.open'])
        self.assertTrue(all(not row['source_projection_complete'] for row in rows))

    def test_report_never_upgrades_actual_acceptance(self):
        controls, packages, workspaces = fixture()
        with patch.object(D, 'WORKSPACES', workspaces), patch.object(D, 'retain_inputs', return_value=(controls, packages)):
            report = D.run(raw)
        self.assertTrue(report['source_projection_complete'])
        for field in ('actual_roots', 'actual_tool_facts', 'actual_capabilities', 'actual_artifact_bytes', 'actual_registry'):
            self.assertIsNone(report[field])
        for field in ('actual_setup_trace_validation', 'actual_jobs_audits_locks', 'runtime_acceptance', 'proof_acceptance', 'full_port_complete'):
            self.assertIs(report[field], False)

    def test_duplicate_context_rejected_and_changed_buffers_rejected(self):
        row = {'key': ['p', 'M'], 'context': ['library', 'p', 'L'], 'source': 'M.lean', 'sha256': '0' * 64}
        with self.assertRaisesRegex(D.ProjectionError, 'duplicate'):
            D.context_rows([row, copy.deepcopy(row)])
        with self.assertRaisesRegex(D.ProjectionError, 'pinned source bytes changed'):
            D.checked(b'changed', '0' * 64, 'synthetic')


if __name__ == '__main__':
    unittest.main(verbosity=2)
