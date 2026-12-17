"""Offline saved-graph and synthetic request tests. No proof executables.

Add (build name, reviewed origins.json SHA256) to CASES for each new joint
profile. The profile symbol follows the driver's WORKER_CALL naming convention.
"""
from pathlib import Path
import unittest
from unittest.mock import patch

import rocq_joint_review as j
import test_rocq_incremental as fixtures
from rocq_joint_review import digest, encode, inc, read, sha

CASES = (
    (j.FIRST, 'dae599916db40e4bfb9e9c8ef7ed0df3cc6dd4d4e0c86e006e404966fa7b3bf6'),
    ('agua-worker-eq-audit-v1', '5a663d063717244bf883f5fc8d9b78e874e2297d0b791531dcdefda7089f6bf7'),
    ('agua-worker-presize-audit-v3', '6961cbd4d113d37e0e61f0301e8469b4dd3709d8782418d61e515addcfb82db9'),
    ('agua-worker-first-miss-audit-v1', '44545982250a52006e951a21c6fb17b187cd6522861eda88f27b251af8cc281c'),
    ('agua-worker-first-miss-audit-v2', '5d2045f47baf2387c5e13abe2ada7d85414ac4b9966f3ca038215c9fb9c9d954'),
    ('agua-worker-first-miss-audit-v3', '1caf996fa467726b1babea12eeb417b952a14425470bd597c3557b4e8e438403'),
    ('agua-worker-presize-audit-v2', '3075e42c85b2b875b5ca90db94394030010dbd39f65d0dc2489011d3e6ae5022'),
)


def check_graph(case, spec, selection):
    info, plan = selection.info, selection.plan
    for key in ('assignment', 'delta', 'imports', 'targets', *j.FLAGS):
        case.assertEqual(encode(spec[key]), encode(info[key]), key)
    for original, projected in zip(spec['origins'], info['origins'], strict=True):
        for key in ('name', 'modules', 'delta'):
            case.assertEqual(original[key], projected[key])
    case.assertEqual(spec['assignment'][0], spec['origins'][0]['modules'])
    case.assertEqual(sum(spec['assignment']), len(plan['modules']))
    case.assertEqual(plan['order'], list(selection.owners))
    roots = []
    for row in info['origins']:
        roots.extend(row['targets'])
        case.assertEqual(len(inc.closure(plan['modules'], row['targets'])), row['modules'])
    case.assertEqual(plan['targets'], roots)


def check_registered(case, name, expected):
    folder = j.EVIDENCE / name
    spec = j.pinned((folder / 'origins.json').read_bytes(), expected)
    selection = j.project([r['name'] for r in spec['origins']])
    profile = spec['profile']
    case.assertEqual((folder / 'delta.json').read_bytes(), selection.delta)
    check_graph(case, spec, selection)
    if name != j.FIRST:
        case.assertEqual(name, spec['build'])
        case.assertEqual(spec['origins'][0]['name'], j.FIRST)
        for k, v in selection.info.items():
            if k != 'origins':
                case.assertEqual(encode(spec[k]), encode(v), k)
        for row, original in zip(selection.info['origins'], spec['origins'], strict=True):
            case.assertEqual(row, {k: original[k] for k in row})
            origin = j.EVIDENCE / row['name']
            for key, path in [('start', 'driver-start.json'), ('exit', 'driver-exit.json'),
                              ('review', 'check-origins.log')]:
                case.assertEqual(original[key], sha(origin / path))
            case.assertEqual(original['driver_sha256'], read(origin / 'driver-start.json')['driver_sha256'])
            case.assertEqual(original['result'], read(origin / 'driver-exit.json')['result_sha256'])
        case.assertEqual(len(spec['controls']), 8)
        case.assertEqual(spec['kernel_inputs'], len(selection.owners) * 2 + len(spec['controls']))
        for key, value in [('source-plan.json', 'plan_sha256'), ('source-pins.json', 'source_pins_sha256')]:
            case.assertEqual(spec['controls'][str(j.BASE / name / key)], spec[value])
        for helper in j.HELPERS:
            case.assertRegex(spec['controls'][str(j.BASE / name / 'controls' / helper)], r'^[0-9a-f]{64}$')
    j.registered(profile, selection)
    label, expected_roots, expected_digest = inc.joint_profiles()[profile]
    entries, targets = selection.plan['modules'], selection.plan['targets']
    case.assertEqual(tuple(targets), expected_roots)
    case.assertEqual(selection.info['closure_sha256'], expected_digest)
    for bad in (targets[:-1], targets[1:], targets[:-2] + targets[-2:][::-1], targets + targets[:1]):
        with case.assertRaisesRegex(RuntimeError, label + ' targets'):
            inc.validate_profile(profile, entries, bad)
    extra = targets[len(selection.info['origins'][0]['targets']):]
    for module in ['AguaLPendingTempSliceCalls', 'X64AbiMemRelHidden', *extra]:
        for mutation in [{'imports': []}, {'sha256': '0' * 64}]:
            changed = {**entries, module: {**entries[module], **mutation}}
            case.assertNotEqual(changed[module], entries[module], module)
            with case.assertRaisesRegex(RuntimeError, label + ' dependency'):
                inc.validate_profile(profile, changed, targets)
    fixture = fixtures.IncrementalTests()
    case.addCleanup(fixture.doCleanups)
    fixture.setUp()
    fixture.check_extended_kernel_guards(profile, profile.removeprefix('agua-').replace('-', '_').upper())


class ReviewTests(unittest.TestCase):
    def test_registered_selections(self):
        for name, expected in CASES:
            with self.subTest(name=name):
                check_registered(self, name, expected)

    def test_origins_cannot_conflict_or_reassign(self):
        entry = dict(path='x/A.v', imports=['B'], sha256='0' * 64)
        plan = dict(order=[], modules={}, targets=[])
        owners = {}
        old = dict(order=['A'], modules={'A': entry}, targets=['A'])
        j.merge(plan, owners, 'first', old)
        j.merge(plan, owners, 'second', old)
        self.assertEqual(owners, {'A': 'first'})
        self.assertEqual(plan['order'], ['A'])
        for mutation in [dict(path='elsewhere/A.v'), dict(imports=[]), dict(sha256='1' * 64)]:
            with self.assertRaisesRegex(RuntimeError, 'origin source'):
                j.merge(plan, owners, 'third', dict(old, modules={'A': dict(entry, **mutation)}))
        for bad in [[], ['../bad'], ['a', 'a']]:
            with self.assertRaises(RuntimeError):
                j.project(bad)

    def test_completion_rejects_partial_or_unsafe_results(self):
        result = dict(schema='rocq_incremental_linux_result_v1', compile_only=True,
                      status='compiled_diagnostic_not_kernel_checked', partial_certificate_issued=False,
                      recursive_kernel_checked=False, failed_modules={}, blocked_modules={},
                      compiled_modules=['A'], reused_modules=['B'], **j.FLAGS)
        j.complete(result, True, ['A', 'B'])
        for change in [dict(compiled_modules=[]), dict(reused_modules=['A']),
                       dict(compile_only=False), dict(partial_certificate_issued=True),
                       dict(recursive_kernel_checked=True), dict(status='failed'),
                       dict(failed_modules={'A': 1}), dict(blocked_modules={'B': 1}),
                       dict(proof_acceptance=0), dict(full_port_complete=True)]:
            with self.assertRaises(RuntimeError):
                j.complete(dict(result, **change), True, ['A', 'B'])

    def test_eight_predicted_controls_match_mocked_driver(self):
        fixture = fixtures.IncrementalTests()
        self.addCleanup(fixture.doCleanups)
        fixture.setUp()
        profile = 'agua-worker-call'
        closure = inc.closure_digest(fixture.plan['modules'], fixture.plan['targets'])
        summary = 'CONTEXT SUMMARY\n' + ''.join('* ' + c + ' <none>\n' for c in inc.fresh.CATEGORIES)
        with patch.object(inc, 'WORKER_CALL_TARGETS', ('B',)), \
                patch.object(inc, 'WORKER_CALL_CLOSURE_SHA256', closure):
            result, _ = fixture.fixture_build(profile=profile, kernel_log=summary)
        build = fixture.root / 'build'
        info = dict(plan_sha256=sha(build / 'source-plan.json'),
                    source_pins_sha256=sha(build / 'source-pins.json'),
                    origins=[dict(name='origin', identity=sha(fixture.origin / 'identity.json'))])
        env = dict(tool_sha256=fixture.tool_hashes, library_sha256=fixture.libraries, runtime=fixture.runtime)
        with patch.object(j, 'BASE', fixture.root):
            controls = j.controls_for(build, profile, info, env)
        receipt = read(Path(result['kernel_receipt']['receipt']))
        order = fixture.plan['order']
        files = {**controls, **{str(build / (m + suf)): sha(build / (m + suf))
                                for m in order for suf in ('.v', '.vo')}}
        j.check_inputs(files, controls, order, receipt)
        self.assertEqual(len(controls), 8)
        for path in controls:
            with self.subTest(path=path):
                for bad in [{p: h for p, h in files.items() if p != path},
                            dict(files, **{path: '0' * 64}), dict(files, extra='0' * 64)]:
                    with self.assertRaisesRegex(RuntimeError, 'request inputs'):
                        j.check_inputs(files, controls, order, dict(receipt, inputs=bad))
                content = Path(path).read_bytes()
                Path(path).write_bytes(content + b' ')
                with self.assertRaisesRegex(RuntimeError, str(Path(path).name)):
                    j.check_inputs(files, controls, order, receipt)
                Path(path).write_bytes(content)

    def test_exact_assignment_distinguishes_equal_counts(self):
        sel = j.Selection(dict(order=['A', 'B']), b'', dict(A='first', B='second'), {})
        spec = dict(assignment=[1, 1], assignment_sha256=digest(encode(sel.owners)),
                    origins=[dict(name='first'), dict(name='second')])
        j.verify_owners(sel, spec)
        sel.owners.update(A='second', B='first')
        with self.assertRaisesRegex(RuntimeError, 'assignment'):
            j.verify_owners(sel, spec)
        sel.owners = dict(B='second', A='first')
        with self.assertRaisesRegex(RuntimeError, 'assignment'):
            j.verify_owners(sel, spec)

    def test_origin_driver_and_launch_pins(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp, \
                patch.object(j, 'BASE', Path(tmp) / 'builds'), \
                patch.object(j, 'EVIDENCE', Path(tmp) / 'evidence'):
            name = 'fixture'
            build, folder = j.BASE / name, j.EVIDENCE / name
            save = fixtures.save
            source = build / 'controls' / j.HELPERS[0]
            save(source, 'historical driver bytes')
            save(build / 'source-plan.json', {'modules': ['A']})
            save(build / 'source-pins.json', {'A': '0' * 64})
            row = dict(name=name, modules=1, plan_sha256=sha(build / 'source-plan.json'),
                       source_pins_sha256=sha(build / 'source-pins.json'))
            save(build / 'identity.json', dict(**row, **j.FLAGS, profile='agua', compile_only=True,
                 keep_going=True, origins=[], driver_sha256=sha(source),
                 helpers={str(inc.CLOUD / j.HELPERS[0]): sha(source)}, **dict.fromkeys(j.TOOLCHAIN, {})))
            save(build / 'result.json', dict(**j.FLAGS, schema='rocq_incremental_linux_result_v1',
                 status='compiled_diagnostic_not_kernel_checked', compile_only=True,
                 recursive_kernel_checked=False, partial_certificate_issued=False, failed_modules={},
                 blocked_modules={}, compiled_modules=['A'], reused_modules=[]))
            save(folder / 'check-origins.log', dict(**j.FLAGS, proof_job_run=False, origins=[dict(
                 origin=str(build), copied_original_compiles=0, verified_successful_compiles=1,
                 plan_modules=1, missing_success_markers=0)]))
            save(folder / 'driver.log', 'synthetic')
            argv = j.argv_for(name, 'agua', [], ['--compile-only', '--keep-going'])
            workdir = str(j.driver_exit.ROOT)
            ids = dict(driver_pid=1, monitor_pid=2, **j.FLAGS)
            save(folder / 'launch-tool-return.json', dict(tool='exec_command',
                 arguments=dict(cmd=j.launch_command(argv), workdir=workdir)))
            save(folder / 'driver-start.json', dict(**ids, kind='linux-driver-start', argv=argv,
                 cwd=workdir, driver_sha256=sha(source), monitor_sha256=sha(inc.CLOUD / 'driver_exit.py')))
            end = dict(**ids, kind='linux-driver-waitpid', launch_sha256=sha(folder / 'driver-start.json'),
                       launch_tool_sha256=sha(folder / 'launch-tool-return.json'),
                       log_sha256=sha(folder / 'driver.log'), result_sha256=sha(build / 'result.json'),
                       wait_status=0, exit_code=0, signal=None)
            save(folder / 'driver-exit.json', end)
            pin, _ = j.compiler_pin(row)
            self.assertEqual(pin['driver_sha256'], sha(source))
            for change in [dict(exit_code=1), dict(wait_status=False), dict(signal=15),
                           dict(launch_sha256='0' * 64), dict(result_sha256='0' * 64)]:
                save(folder / 'driver-exit.json', dict(end, **change))
                with self.assertRaisesRegex(RuntimeError, 'launch or exit'):
                    j.compiler_pin(row)
            save(folder / 'driver-exit.json', end)
            save(source, 'different driver')
            with self.assertRaisesRegex(RuntimeError, 'origin identity or driver'):
                j.compiler_pin(row)

    def test_failed_registration_and_mutated_spec(self):
        with self.assertRaisesRegex(RuntimeError, 'unregistered'):
            j.registered('agua', j.Selection(dict(modules={}, targets=[]), b'', {}, {}))
        path = j.EVIDENCE / j.FIRST / 'origins.json'
        data = read(path)
        for change in [dict(assignment=data['assignment'][::-1]), dict(origins=data['origins'][::-1]),
                       dict(delta='0' * 64), dict(profile='agua'), dict(targets=data['targets'] - 1)]:
            with self.assertRaisesRegex(RuntimeError, 'review spec'):
                j.pinned(encode(dict(data, **change)), digest(encode(data)))


if __name__ == '__main__':
    unittest.main()
