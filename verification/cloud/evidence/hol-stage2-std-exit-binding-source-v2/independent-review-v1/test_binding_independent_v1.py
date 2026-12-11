"""Independent pure source/fictional-byte checks. No operational imports or IO."""
import ast
import copy
import hashlib
import json
from pathlib import Path
import unittest

HERE = Path(__file__).absolute().parent
PACKET = HERE.parent
CLOUD = PACKET.parent.parent
OLD = (CLOUD / 'hol_stage2_linux_binding_v1.py').read_bytes()
NEW = (PACKET / 'hol_stage2_linux_binding_v2.py').read_bytes()
SELECT = {'require', 'sha', 'digest', 'canonical', 'strict_json', 'fields', 'same_json',
          'natural', 'memory_headroom', 'check_policy', 'process_identity', 'absolute',
          'member_name', 'resolve_observed_path', 'validate_observations',
          'canonical_runner_inputs', 'pure_job_receipt', 'provider_relation', 'bind_linkage'}


def selected_namespace(raw):
    tree = ast.parse(raw)
    body = [n for n in tree.body if isinstance(n, (ast.Import, ast.Assign)) or
            isinstance(n, ast.ImportFrom) and n.module in ('pathlib', 'datetime') or
            isinstance(n, ast.FunctionDef) and n.name in SELECT]
    ns = {'__name__': 'independent_pure_source'}
    exec(compile(ast.Module(body=body, type_ignores=[]), '<pure-source>', 'exec'), ns)
    return ns


V1, V2 = selected_namespace(OLD), selected_namespace(NEW)
BOOT = V2['BOOTSTRAP']
A, B = 'a' * 64, 'b' * 64
GIB = 2**30


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False).encode() + b'\n'


def alias_observation():
    def row(path, kind='directory', target=None, link=None, ino=100):
        directory = kind == 'directory'
        return {'canonical_path': target or path, 'kind': kind, 'dev': 1, 'ino': ino,
                'mode': {'directory': 0o40755, 'regular': 0o100444, 'symlink': 0o120777}[kind],
                'nlink': 2 if directory else 1, 'size': None if directory else 3,
                'mtime_ns': None if directory else 11, 'ctime_ns': None if directory else 12,
                'link_target': link}
    paths = {p: row(p, ino=i + 100) for i, p in enumerate(('/', '/fixture', '/fixture/bin'))}
    paths['/fixture/bin/tool'] = row('/fixture/bin/tool', 'symlink', '/fixture/bin/tool.opt', 'middle', 200)
    paths['/fixture/bin/middle'] = row('/fixture/bin/middle', 'symlink', '/fixture/bin/tool.opt', 'tool.opt', 201)
    paths['/fixture/bin/tool.opt'] = row('/fixture/bin/tool.opt', 'regular', ino=202)
    members = {p.removeprefix('/fixture/'): {'kind': v['kind'], 'canonical_path': v['canonical_path']}
               for p, v in paths.items() if p.startswith('/fixture/')}
    files = {'/fixture/bin/tool': A, '/fixture/bin/tool.opt': A}
    snap = {'files': files, 'paths': paths, 'trees': {'/fixture': members}}
    doc = {'schema': 'hol_stage2_complete_artifact_observations_v1', 'before': snap,
           'after': copy.deepcopy(snap), 'observer_receipt_member': 'observation-job/receipt.json',
           'scope': 'finite_before_after_content_identity_alias_membership'}
    artifacts = {name: {'path': path, 'sha256': pin} for name, (path, pin) in enumerate(files.items())}
    return doc, artifacts


def receipt_fixture():
    alias, target, data = '/fixture/bin/runner_alias', '/fixture/bin/runner', '/fixture/data'
    inputs = {alias: A, target: A, data: B}
    paths = {alias: {'kind': 'symlink', 'canonical_path': target},
             target: {'kind': 'regular', 'canonical_path': target},
             data: {'kind': 'regular', 'canonical_path': data}}
    expected = {'command': [alias, '--fictional-fixture'], 'cwd': '/fixture', 'outputs': [],
                'seconds': 30, 'executable': {'path': target, 'sha256': A}}
    policy = {'timeout_seconds': 30, 'rss_cap_bytes': GIB, 'reserve_bytes': 7 * GIB,
              'sampling_seconds': 0.1, 'admission': 'headroom >= RSS cap + reserve',
              'live': 'headroom >= reserve; summed process-group RSS <= cap',
              'warning': 'sampling is not an allocation reservation or hard cgroup limit'}
    request = {'schema': 1, 'started_utc': '2026-12-11T00:00:00+00:00',
        'command': expected['command'], 'cwd': expected['cwd'], 'runner_sha256': V2['RUNNER_SHA'],
        'full_port_complete': False, 'proof_acceptance': False, 'scope': 'command execution evidence only',
        'policy': policy, 'status': 'not_started', 'exit_code': None, 'failure': None,
        'executable': expected['executable'], 'inputs': {target: A, data: B}, 'expected_outputs': []}
    memory = {'host_total_bytes': 16 * GIB, 'host_available_bytes': 12 * GIB,
        'scope': 'visible cgroup v2 ancestors; host ancestors outside namespace are unobservable',
        'cgroups': [{'path': '/fixture/cgroup', 'usage_bytes': GIB,
                    'limits_bytes': {'memory.max': 32 * GIB, 'memory.high': None},
                    'events': {'oom': 0, 'oom_kill': 0}}], 'effective_headroom_bytes': 12 * GIB}
    process = {'pid': 999, 'pgrp': 999, 'start_ticks': 1000, 'ppid': 998,
               'state': 'S', 'rss_bytes': 2**20}
    raw = {'request': encode(request), 'admission': encode(memory), 'final_memory': encode(memory),
           'samples': encode({'memory': memory, 'members': [process], 'elapsed_seconds': 0.1}),
           'log': b'fictional complete raw stdout\n'}
    receipt = {**request, 'status': 'command_passed_not_proof_accepted', 'exit_code': 0,
        'outputs': {}, 'leader': process, 'elapsed_seconds': 1.0, 'minimum_headroom_bytes': 12 * GIB,
        'sampled_peak_group_rss_bytes': 2**20, 'children_peak_rss_kib': 1024,
        'children_peak_scope': 'Linux cumulative child rusage for this runner process',
        'finished_utc': '2026-12-11T00:00:01+00:00',
        'evidence_files': {name: hashlib.sha256(raw[key]).hexdigest() for name, key in
            [('request.json', 'request'), ('admission.json', 'admission'), ('samples.jsonl', 'samples'),
             ('final-memory.json', 'final_memory'), ('command.log', 'log')]}}
    raw['receipt'] = encode(receipt)
    members = {k: 'fixture/' + k + '.json' for k in raw}
    bundle = {members[k]: v for k, v in raw.items()}
    return bundle, members, expected, inputs, paths


def providers():
    baseline = ['Stdlib', 'Dynlink', 'Prior', BOOT, 'Std_exit']
    loads = ['FreshA', 'FreshB']
    artifacts, rows, containers = {}, [], {}
    for i, unit in enumerate(baseline + loads):
        origin = 'fresh36' if unit in [BOOT, *loads] else 'accepted342' if unit == 'Prior' else 'toolchain'
        cmi, code = unit + '.cmi', unit + '.cmo'
        artifacts[cmi] = {'kind': 'cmi', 'origin': origin}
        artifacts[code] = {'kind': 'cmo', 'origin': origin}
        containers[code] = [unit]
        crc = '%032x' % (i + 1)
        rows.append({'unit': unit, 'origin': origin, 'cmi_member': cmi, 'code_member': code,
            'self_crc': crc, 'interface_imports': {unit: crc}, 'required_initializers': [],
            'global_reads': [] if unit == 'Stdlib' else ['Stdlib'], 'provided_globals': [unit], 'primitives': []})
    metadata = {'schema': 'hol_stage2_complete_ocaml_provider_metadata_v1', 'units': rows,
        'baseline_registry': sorted(baseline), 'baseline_initializer_order': list(baseline),
        'primitive_exports': {}, 'metadata_source_review_sha256': A,
        'code_containers': containers, 'linkage': {}}
    return metadata, artifacts, baseline, loads, ['Prior']


class CanonicalReceiptChecks(unittest.TestCase):
    def test_full_raw_canonical_receipt_accepted_only_by_successor(self):
        fixture = receipt_fixture()
        V2['pure_job_receipt'](*fixture)
        with self.assertRaisesRegex(ValueError, 'input chain'):
            V1['pure_job_receipt'](*fixture[:-1])

    def test_lexical_receipt_map_cannot_claim_to_be_runner_output(self):
        fixture = receipt_fixture(); bundle, members, expected, inputs, paths = fixture
        # Change both immutable request and terminal consistently, preserving raw hashes.
        request = json.loads(bundle[members['request']]); request['inputs'] = inputs
        bundle[members['request']] = encode(request)
        terminal = json.loads(bundle[members['receipt']]); terminal['inputs'] = inputs
        terminal['evidence_files']['request.json'] = hashlib.sha256(bundle[members['request']]).hexdigest()
        bundle[members['receipt']] = encode(terminal)
        with self.assertRaisesRegex(ValueError, 'canonical command input'):
            V2['pure_job_receipt'](*fixture)

    def test_receipt_cannot_substitute_executable_target(self):
        f = receipt_fixture(); f[4]['/fixture/bin/runner_alias']['canonical_path'] = '/fixture/data'
        with self.assertRaisesRegex(ValueError, 'executable alias'):
            V2['pure_job_receipt'](*f)

    def test_missing_canonical_input_remains_failure(self):
        f = receipt_fixture(); del f[3]['/fixture/bin/runner']
        with self.assertRaises(ValueError): V2['pure_job_receipt'](*f)

    def test_changed_complete_stdout_remains_failure(self):
        f = receipt_fixture(); f[0][f[1]['log']] += b'unbound suffix\n'
        with self.assertRaisesRegex(ValueError, 'command evidence'):
            V2['pure_job_receipt'](*f)

    def test_unchanged_policy_enforced(self):
        f = receipt_fixture(); bundle, members, *_ = f
        terminal = json.loads(bundle[members['receipt']]); terminal['policy']['rss_cap_bytes'] += 1
        bundle[members['receipt']] = encode(terminal)
        with self.assertRaisesRegex(ValueError, 'resource policy'):
            V2['pure_job_receipt'](*f)


class FullAliasObservationChecks(unittest.TestCase):
    def test_complete_intermediate_chain_survives_projection(self):
        doc, artifacts = alias_observation(); before = copy.deepcopy(doc)
        snap = V2['validate_observations'](doc, artifacts)
        projected = V2['canonical_runner_inputs'](snap['files'], snap['paths'])
        self.assertEqual(projected, {'/fixture/bin/tool.opt': A})
        self.assertEqual(doc, before)
        self.assertIn('/fixture/bin/middle', snap['paths'])

    def test_missing_intermediate_identity_refuses_before_projection(self):
        doc, artifacts = alias_observation()
        for phase in ('before', 'after'): del doc[phase]['paths']['/fixture/bin/middle']
        with self.assertRaisesRegex(ValueError, 'intermediate alias'):
            V2['validate_observations'](doc, artifacts)

    def test_claimed_target_cannot_override_link_text(self):
        doc, artifacts = alias_observation()
        for phase in ('before', 'after'):
            doc[phase]['paths']['/fixture/bin/middle']['link_target'] = 'different'
        with self.assertRaises(ValueError): V2['validate_observations'](doc, artifacts)

    def test_omitted_alias_membership_refuses(self):
        doc, artifacts = alias_observation()
        for phase in ('before', 'after'): del doc[phase]['trees']['/fixture']['bin/middle']
        with self.assertRaisesRegex(ValueError, 'membership omits'):
            V2['validate_observations'](doc, artifacts)

    def test_changed_before_after_alias_refuses(self):
        doc, artifacts = alias_observation(); doc['after']['paths']['/fixture/bin/tool']['ino'] += 1
        with self.assertRaisesRegex(ValueError, 'changed'):
            V2['validate_observations'](doc, artifacts)

    def test_alias_cannot_be_inventory_root(self):
        doc, artifacts = alias_observation()
        for phase in ('before', 'after'):
            doc[phase]['trees'] = {'/fixture/bin/tool': {}}
        with self.assertRaisesRegex(ValueError, 'membership root'):
            V2['validate_observations'](doc, artifacts)


class InitializerTimingChecks(unittest.TestCase):
    def test_full_registry_is_retained_with_std_exit(self):
        fixture = providers(); V2['provider_relation'](*fixture)
        self.assertIn('Std_exit', fixture[0]['baseline_registry'])

    def test_bootstrap_and_epilogue_are_not_dynamic_prerequisites(self):
        for field in ('global_reads', 'required_initializers'):
            for name in (BOOT, 'Std_exit'):
                fixture = providers(); fixture[0]['units'][-2][field] = [name]
                with self.subTest(field=field, name=name), self.assertRaisesRegex(ValueError, 'uninitialized'):
                    V2['provider_relation'](*fixture)

    def test_earlier_dynamic_initializer_is_available(self):
        fixture = providers(); fixture[0]['units'][-1]['required_initializers'] = ['FreshA']
        V2['provider_relation'](*fixture)

    def test_later_dynamic_initializer_is_unavailable(self):
        fixture = providers(); fixture[0]['units'][-2]['global_reads'] = ['FreshB']
        with self.assertRaisesRegex(ValueError, 'out-of-order'):
            V2['provider_relation'](*fixture)

    def test_statically_earlier_units_cannot_read_std_exit(self):
        fixture = providers(); fixture[0]['units'][2]['global_reads'] = ['Std_exit']
        with self.assertRaisesRegex(ValueError, 'out-of-order'):
            V2['provider_relation'](*fixture)


class ExactSourceChecks(unittest.TestCase):
    def test_candidate_and_baseline_hashes(self):
        self.assertEqual(hashlib.sha256(OLD).hexdigest(), 'cbc7ef95bd771b174517d5e3567f16745d09ffbfc9711991dc2d4bf95a1c5131')
        self.assertEqual(hashlib.sha256(NEW).hexdigest(), '7fbbfd129e9414807b43505273c55d300b681a18599e5bab7497244046020eb3')

    def test_whole_observation_native_clock_audit_logic_is_unchanged(self):
        old = {n.name: ast.dump(n) for n in ast.parse(OLD).body if isinstance(n, ast.FunctionDef)}
        new = {n.name: ast.dump(n) for n in ast.parse(NEW).body if isinstance(n, ast.FunctionDef)}
        allowed = {'pure_job_receipt', 'provider_relation', 'bind_linkage', 'validate_binding_bundle'}
        self.assertEqual(set(new) - set(old), {'canonical_runner_inputs'})
        for name in set(old) - allowed: self.assertEqual(old[name], new[name], name)

    def test_full_consumer_changes_only_direct_binder_import(self):
        old = (CLOUD / 'hol_stage2_linux_receipt_v1.py').read_bytes()
        new = (PACKET / 'hol_stage2_linux_receipt_v2.py').read_bytes()
        self.assertEqual(new, old.replace(b'from hol_stage2_linux_binding_v1 import validate_binding_bundle',
                                         b'from hol_stage2_linux_binding_v2 import validate_binding_bundle'))

    def test_static_frame_has_actual_metadata_alias_and_epilogue_entries(self):
        raw = (CLOUD / 'hol-remaining100-toolchain-frame-v1.json').read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), V2['TOOLCHAIN_SHA'])
        frame = json.loads(raw)['files']
        self.assertEqual(frame['bin/ocamlc']['kind'], 'symlink')
        self.assertEqual(frame['bin/ocamlc']['canonical_relative'], 'bin/ocamlc.opt')
        self.assertEqual(frame['bin/ocamlc']['sha256'], frame['bin/ocamlc.opt']['sha256'])
        self.assertEqual(frame['lib/ocaml/std_exit.ml']['sha256'],
                         '294f8a8187b8bcadd3e4bb8edd968400f2fdf16005d0af7632d768f88d25c1da')


if __name__ == '__main__': unittest.main(verbosity=2)
