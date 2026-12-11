"""Pure source fixtures only. No producer, runner, proc or artifact IO is run."""
import ast
import copy
import hashlib
import json
from pathlib import Path
import unittest

HERE = Path(__file__).absolute().parent
SOURCE = HERE / 'generation_clock_v2.py'
TREE = ast.parse(SOURCE.read_text(), filename=str(SOURCE))
PURE = {'require', 'sha', 'digest', 'canonical', 'strict_json', 'fields', 'path_text',
        'finite_time', 'identity_fields', 'ClockLedger', 'validate_plan', 'validate_review',
        'validate_contract_plan', 'canonical_runner_inputs', '_pin_inputs'}
BODY = [node for node in TREE.body if isinstance(node, (ast.Import, ast.ImportFrom, ast.Assign)) or
        isinstance(node, (ast.FunctionDef, ast.ClassDef)) and node.name in PURE]
NS = {'__name__': '_clock_pure_fixtures'}
exec(compile(ast.Module(body=BODY, type_ignores=[]), str(SOURCE), 'exec'), NS)
CONTRACT_PATH = HERE.parent / 'hol-dynamic-stage2-linux-source-design-v1' / 'exact-audit-contract.json'
CONTRACT_RAW = CONTRACT_PATH.read_bytes()
CONTRACT = json.loads(CONTRACT_RAW)
FIXTURE_SHA = 'a' * 64
BOOT = '00000000-0000-0000-0000-000000000001'
IDENTITY = {'pid': 123, 'start_ticks': 456, 'executable_sha256': FIXTURE_SHA}


def receipt(elapsed=1):
    return NS['canonical']({'status': 'command_passed_not_proof_accepted', 'exit_code': 0,
        'failure': None, 'elapsed_seconds': elapsed, 'runner_sha256': NS['RUNNER_SHA'],
        'proof_acceptance': False, 'full_port_complete': False, 'fixture_only': True})


def ledger():
    return NS['ClockLedger'](10, BOOT, IDENTITY, FIXTURE_SHA)


def complete():
    value = ledger()
    for index in range(39):
        value.begin(index, 11 + index * 3, BOOT, IDENTITY)
        value.finish(index, 13 + index * 3, BOOT, IDENTITY, receipt())
    return value


def plan():
    paths = {}
    initial = {}
    def add(path, kind, pin=None):
        paths[path] = {'path': path, 'kind': kind}
        if pin is not None:
            initial[path] = pin
    bindings = {}
    for key, pin in [('runner', NS['RUNNER_SHA']), ('binder', NS['BINDER_SHA']),
                     ('audit_contract', NS['CONTRACT_SHA']), ('source', FIXTURE_SHA),
                     ('source_review', FIXTURE_SHA), ('executable', FIXTURE_SHA)]:
        path = '/fixture/initial/' + key
        bindings[key] = {'path': path, 'sha256': pin}
        add(path, 'elf' if key == 'executable' else 'source', pin)
    add('/usr/bin/env', 'elf', FIXTURE_SHA)
    add('/fixture/install/bin/ocamlc', 'elf', FIXTURE_SHA)
    add('/fixture/initial/metadata.py', 'source', FIXTURE_SHA)
    add('/fixture/initial/observer.py', 'source', NS['OBSERVER_SHA'])
    env = {'PATH': '/fixture/install/bin:/usr/bin:/bin', 'OCAMLLIB': '/fixture/install/lib/ocaml',
        'OCAMLPATH': '/fixture/install/lib', 'CAML_LD_LIBRARY_PATH': '/fixture/install/lib/stublibs',
        'HOLLIGHT_DIR': '/fixture/core', 'HOME': '/fixture/build/runtime-home',
        'TMPDIR': '/fixture/build/runtime-tmp', 'LANG': 'C', 'LC_ALL': 'C', 'TZ': 'UTC'}
    wrapper = ['/usr/bin/env', '-i', *[k + '=' + v for k, v in sorted(env.items())],
               '/fixture/install/bin/ocamlc']
    jobs = []
    for unit in ['Native_dynamic_restore_stage2_linux_baseline', *CONTRACT['exact_load_order']]:
        name = unit.lower()
        add('/fixture/build/' + name + '.ml', 'ml', FIXTURE_SHA)
        outputs = ['/fixture/build/' + name + suffix for suffix in ('.cmo', '.cmi')]
        for output, kind in zip(outputs, ('cmo', 'cmi')):
            add(output, kind)
        jobs.append({'label': 'compile_' + unit, 'command': wrapper + ['-c', name + '.ml', '-o', name + '.cmo'],
                     'cwd': '/fixture/build', 'outputs': outputs, 'seconds': 90,
                     'executable': {'path': '/usr/bin/env', 'sha256': FIXTURE_SHA}})
    add('/fixture/build/stage2-baseline.byte', 'bytecode')
    jobs.append({'label': 'link', 'command': wrapper + ['-o', 'stage2-baseline.byte'],
        'cwd': '/fixture/build', 'outputs': ['/fixture/build/stage2-baseline.byte'], 'seconds': 90,
        'executable': {'path': '/usr/bin/env', 'sha256': FIXTURE_SHA}})
    for label in ('metadata', 'observer'):
        catalog = '/fixture/catalogs/' + label + '.json'
        add(catalog, 'evidence')
        jobs.append({'label': label, 'command': ['/fixture/initial/executable', '-I', '-B',
            '/fixture/initial/' + label + '.py', '--catalog', catalog], 'cwd': '/fixture/build',
            'outputs': [], 'seconds': 30, 'executable': bindings['executable']})
    return {'schema': 'hol_stage2_generation_clock_plan_v1', **bindings,
        'artifacts': {'artifacts/p%04d' % i: row for i, row in enumerate(paths.values())},
        'initial_inputs': initial, 'jobs': jobs, 'roots': ['/fixture', '/usr/bin'],
        'metadata_catalog': '/fixture/catalogs/metadata.json',
        'observer_catalog': '/fixture/catalogs/observer.json'}


def review(value):
    members = {row['path']: member for member, row in value['artifacts'].items()}
    return {'schema': 'hol_stage2_generation_clock_source_review_v1',
        'producer_source_member': members[value['source']['path']],
        'producer_source_sha256': value['source']['sha256'],
        'producer_executable_member': members[value['executable']['path']],
        'required_observations': NS['REQUIRED_OBSERVATIONS'], 'source_review_passed': True,
        **NS['FALSE_FLAGS']}


class ClockTests(unittest.TestCase):
    def test_exact39_complete_schema_and_raw_receipt_hashes(self):
        result = complete().complete(130, BOOT, IDENTITY)
        self.assertEqual(set(result), {'schema', 'clock', 'generation_started_monotonic',
            'boot_id', 'producer_identity', 'source_review_sha256', 'jobs'})
        self.assertEqual(len(result['jobs']), 39)
        self.assertEqual(result['jobs'][0]['receipt_sha256'], hashlib.sha256(receipt()).hexdigest())

    def test_38_cannot_complete(self):
        value = complete(); value.jobs.pop()
        with self.assertRaises(ValueError): value.complete(130, BOOT, IDENTITY)

    def test_zero_jobs_cannot_complete(self):
        with self.assertRaises(ValueError): ledger().complete(11, BOOT, IDENTITY)

    def test_finish_without_start(self):
        with self.assertRaises(ValueError): ledger().finish(0, 12, BOOT, IDENTITY, receipt())

    def test_double_begin(self):
        value = ledger(); value.begin(0, 11, BOOT, IDENTITY)
        with self.assertRaises(ValueError): value.begin(0, 12, BOOT, IDENTITY)

    def test_skip_job(self):
        with self.assertRaises(ValueError): ledger().begin(1, 11, BOOT, IDENTITY)

    def test_bool_job_index(self):
        with self.assertRaises(ValueError): ledger().begin(False, 11, BOOT, IDENTITY)

    def test_extra40th_job(self):
        with self.assertRaises(ValueError): complete().begin(39, 130, BOOT, IDENTITY)

    def test_changed_boot(self):
        with self.assertRaises(ValueError): ledger().begin(0, 11, BOOT[:-1] + '2', IDENTITY)

    def test_changed_pid_start_or_executable(self):
        for key, changed in [('pid', 124), ('start_ticks', 457), ('executable_sha256', 'b' * 64)]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                ledger().begin(0, 11, BOOT, {**IDENTITY, key: changed})

    def test_reversed_clock(self):
        with self.assertRaises(ValueError): ledger().begin(0, 9, BOOT, IDENTITY)

    def test_unobserved_generation_gap_exceeds_budget(self):
        with self.assertRaises(ValueError): ledger().begin(0, 7211, BOOT, IDENTITY)

    def test_finish_beyond_budget(self):
        value = ledger(); value.begin(0, 11, BOOT, IDENTITY)
        with self.assertRaises(ValueError): value.finish(0, 7211, BOOT, IDENTITY, receipt())

    def test_failure_latches(self):
        value = ledger()
        with self.assertRaises(ValueError): value.begin(1, 11, BOOT, IDENTITY)
        with self.assertRaises(ValueError): value.begin(0, 12, BOOT, IDENTITY)

    def test_receipt_interval_too_short(self):
        value = ledger(); value.begin(0, 11, BOOT, IDENTITY)
        with self.assertRaises(ValueError): value.finish(0, 12, BOOT, IDENTITY, receipt(2))

    def test_failed_receipt(self):
        value = ledger(); value.begin(0, 11, BOOT, IDENTITY)
        raw = json.loads(receipt()); raw['status'] = 'command_failed'
        with self.assertRaises(ValueError): value.finish(0, 13, BOOT, IDENTITY, NS['canonical'](raw))

    def test_changed_runner_or_acceptance(self):
        for key, changed in [('runner_sha256', 'b' * 64), ('proof_acceptance', True),
                             ('full_port_complete', True), ('exit_code', True)]:
            value = ledger(); value.begin(0, 11, BOOT, IDENTITY)
            raw = json.loads(receipt()); raw[key] = changed
            with self.subTest(key=key), self.assertRaises(ValueError):
                value.finish(0, 13, BOOT, IDENTITY, NS['canonical'](raw))

    def test_nonfinite_and_duplicate_json(self):
        for raw in (b'{"x":1,"x":2}', b'{"x":NaN}', b'{"x":1e999}'):
            with self.subTest(raw=raw), self.assertRaises(ValueError): NS['strict_json'](raw)

    def test_bool_and_nonfinite_times(self):
        for now in (True, float('inf'), float('nan'), -1):
            with self.subTest(now=now), self.assertRaises(ValueError): ledger().begin(0, now, BOOT, IDENTITY)

    def test_actual_contract_hash_preserved(self):
        self.assertEqual(hashlib.sha256(CONTRACT_RAW).hexdigest(), NS['CONTRACT_SHA'])


class PlanTests(unittest.TestCase):
    def test_valid_fictional_plan_shape(self):
        value = plan()
        self.assertEqual(NS['validate_plan'](NS['canonical'](value)), value)
        NS['validate_contract_plan'](CONTRACT_RAW, value)
        NS['validate_review'](NS['canonical'](review(value)), value)

    def reject(self, mutate):
        value = plan(); mutate(value)
        with self.assertRaises(ValueError): NS['validate_plan'](NS['canonical'](value))

    def test_missing_job(self): self.reject(lambda p: p['jobs'].pop())
    def test_changed_timeout(self): self.reject(lambda p: p['jobs'][0].update(seconds=91))
    def test_observer_before_metadata(self): self.reject(lambda p: p['jobs'].reverse())
    def test_nonisolated_reader(self): self.reject(lambda p: p['jobs'][37]['command'].__setitem__(1, '-S'))
    def test_extra_reader_arg(self): self.reject(lambda p: p['jobs'][37]['command'].append('extra'))
    def test_unbound_executable(self): self.reject(lambda p: p['initial_inputs'].pop('/usr/bin/env'))
    def test_changed_runner(self): self.reject(lambda p: p['runner'].update(sha256='b' * 64))
    def test_changed_binder(self): self.reject(lambda p: p['binder'].update(sha256='b' * 64))
    def test_preseeded_metadata_catalog(self):
        self.reject(lambda p: p['initial_inputs'].update({p['metadata_catalog']: FIXTURE_SHA}))
    def test_preseeded_fresh_output(self):
        self.reject(lambda p: p['initial_inputs'].update({p['jobs'][0]['outputs'][0]: FIXTURE_SHA}))
    def test_unclassified_artifact(self):
        self.reject(lambda p: p['artifacts'].update({'artifacts/extra': {'path': '/fixture/extra', 'kind': 'source'}}))
    def test_output_collision(self):
        self.reject(lambda p: p['jobs'][1]['outputs'].__setitem__(0, p['jobs'][0]['outputs'][0]))
    def test_unbounded_root(self): self.reject(lambda p: p.update(roots=['/']))
    def test_double_slash_path(self): self.reject(lambda p: p['source'].update(path='//fixture/source'))
    def test_frozen_contract_order_required(self):
        value = plan(); value['jobs'][0], value['jobs'][1] = value['jobs'][1], value['jobs'][0]
        with self.assertRaises(ValueError): NS['validate_contract_plan'](CONTRACT_RAW, value)
    def test_changed_environment(self):
        value = plan(); argv = value['jobs'][1]['command']; argv[argv.index('TZ=UTC')] = 'TZ=other'
        with self.assertRaises(ValueError): NS['validate_contract_plan'](CONTRACT_RAW, value)
    def test_review_must_be_source_only_and_exact(self):
        value = plan()
        for key, changed in [('source_review_passed', False), ('execution_authorized', True),
                             ('required_observations', []), ('producer_source_sha256', 'b' * 64)]:
            data = review(value); data[key] = changed
            with self.subTest(key=key), self.assertRaises(ValueError):
                NS['validate_review'](NS['canonical'](data), value)


class AliasInputTests(unittest.TestCase):
    def example(self):
        return ({'/fixture/ocamlc': 'a' * 64, '/fixture/ocamlc.opt': 'a' * 64},
                {'/fixture/ocamlc': {'kind': 'symlink', 'canonical_path': '/fixture/ocamlc.opt'},
                 '/fixture/ocamlc.opt': {'kind': 'regular', 'canonical_path': '/fixture/ocamlc.opt'}})

    def test_alias_target_projection_is_exact_and_preserves_both_inputs(self):
        pins, paths = self.example(); prior = copy.deepcopy((pins, paths))
        self.assertEqual(NS['canonical_runner_inputs'](pins, paths), {'/fixture/ocamlc.opt': 'a' * 64})
        self.assertEqual((pins, paths), prior)

    def test_alias_without_explicit_target_refuses(self):
        pins, paths = self.example(); del pins['/fixture/ocamlc.opt']
        with self.assertRaises(ValueError): NS['canonical_runner_inputs'](pins, paths)

    def test_alias_conflicting_target_bytes_refuses(self):
        pins, paths = self.example(); pins['/fixture/ocamlc'] = 'b' * 64
        with self.assertRaises(ValueError): NS['canonical_runner_inputs'](pins, paths)

    def test_full_per_job_capture_uses_cleared_core_and_retains_identity_maps(self):
        pins, paths = self.example()
        class Capture:
            def __init__(self, ops):
                self.files = {}; self.paths = copy.deepcopy(paths); self.raw = copy.deepcopy(paths)
            def hash_file(self, path): self.files[path] = pins[path]
            def complete_paths(self): pass
            def bind(self, path): pass
        class Observer:
            _Capture = Capture
            _OS = staticmethod(lambda: object())
        result = NS['_pin_inputs'](pins, Observer)
        self.assertEqual(result, {'files': pins, 'paths': paths})

    def test_missing_alias_identity_refuses(self):
        pins, paths = self.example(); del paths['/fixture/ocamlc']
        with self.assertRaises(ValueError): NS['canonical_runner_inputs'](pins, paths)


class ConservationV2Tests(unittest.TestCase):
    def test_v1_source_unchanged(self):
        source = (HERE.parent / 'hol-stage2-generation-clock-source-v1' / 'generation_clock_v1.py').read_bytes()
        self.assertEqual(hashlib.sha256(source).hexdigest(), '3039762193e6f1a2f6835d84dbd9f1da9d9ec27b9e4b6b2cab891e2c857a35ef')

    def test_ledger_policy_and_catalog_contracts_unchanged(self):
        source = (HERE.parent / 'hol-stage2-generation-clock-source-v1' / 'generation_clock_v1.py').read_text()
        old = {n.name: n for n in ast.parse(source).body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
        new = {n.name: n for n in TREE.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
        changed = {'_open_parent', '_validate_terminal', 'produce'}
        for name in set(old) - changed:
            self.assertEqual(ast.dump(old[name]), ast.dump(new[name]), name)
        self.assertEqual(set(new) - set(old), {'canonical_runner_inputs', '_load_observer', '_pin_inputs', '_write_input_observation'})

    def test_binder_projection_is_identical_apart_from_path_validator_name(self):
        binder = (HERE.parent / 'hol-stage2-std-exit-binding-source-v2' / 'hol_stage2_linux_binding_v2.py').read_text()
        before = next(n for n in ast.parse(binder).body if isinstance(n, ast.FunctionDef) and n.name == 'canonical_runner_inputs')
        after = next(n for n in TREE.body if isinstance(n, ast.FunctionDef) and n.name == 'canonical_runner_inputs')
        for node in ast.walk(before):
            if isinstance(node, ast.Name) and node.id == 'absolute': node.id = 'path_text'
        self.assertEqual(ast.dump(before), ast.dump(after))


class SourceBoundaryTests(unittest.TestCase):
    def test_no_operational_function_in_fixture_namespace(self):
        self.assertFalse({'produce', '_identity', '_read_file', '_load_runner'} & set(NS))

    def test_runner_call_has_unchanged_limits(self):
        calls = [node for node in ast.walk(TREE) if isinstance(node, ast.Call) and
                 isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and
                 node.func.value.id == 'runner' and node.func.attr == 'run']
        self.assertEqual(len(calls), 1)
        self.assertEqual(ast.unparse(calls[0].args[-2]), 'GIB')
        self.assertEqual(ast.unparse(calls[0].args[-1]), '7 * GIB')
        self.assertEqual({k.arg: ast.unparse(k.value) for k in calls[0].keywords},
                         {'lock': 'Path(LOCK)', 'interval': '0.1'})


if __name__ == '__main__':
    unittest.main(verbosity=2)
