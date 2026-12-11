"""Source/synthetic tests only: no native payload, staging or ordinary job.

Successful fixtures explicitly replace ONLY root/auditor/frame hash constants
with a tiny invented metadata shape. They do not pass real public origin pins.
The real source-plan, source code, controls and33 source bytes stay pinned.
"""
import ast
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
spec = importlib.util.spec_from_file_location('candidate', HERE / 'instantiate_full39_v2.py')
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)


def fixture():
    artifacts, raw, roles = {}, {}, {}
    def add(name, path, kind, origin, content=None, pin=None, original=None, canonical=None):
        member = 'artifacts/' + name
        artifacts[member] = {'path': path, 'sha256': m.sha(content) if content is not None else pin,
            'origin': origin, 'original_path': original, 'kind': kind, 'canonical_path': canonical or path}
        if content is not None:
            raw[member] = content
        return member
    cloud = 'verification/cloud/'
    source_paths = {
        'recipe_source': cloud + 'hol_stage2_linux_source_v1.py',
        'binder_source': cloud + 'evidence/hol-stage2-metadata-context-binding-source-v3/hol_stage2_linux_binding_v3.py',
        'clock_source': cloud + 'evidence/hol-stage2-generation-clock-source-v4/generation_clock_v4.py',
        'reader_source': cloud + 'evidence/hol-stage2-metadata-reader-source-v2/metadata_reader_v2.py',
        'helper_source': cloud + 'evidence/hol-stage2-metadata-reader-source-v2/ocaml_cmi_decoder_v2.ml',
        'observer_source': cloud + 'hol_stage2_artifact_observer_cli_v1.py',
        'runner_source': cloud + 'linux_job.py',
        'audit_contract': cloud + 'evidence/hol-dynamic-stage2-linux-source-design-v1/exact-audit-contract.json',
        'inventory': cloud + 'evidence/hol-dynamic-stage2-linux-source-design-v1/inventory.json',
        'source_plan': cloud + 'evidence/hol-dynamic-stage2-linux-supervisor-source-v1/source-plan-v1.json',
    }
    for role, path in source_paths.items():
        kind = 'ml' if role == 'helper_source' else 'source' if role.endswith('_source') else 'evidence'
        roles[role] = add(role, '/fixture/sources/' + Path(path).name, kind,
                          'source' if kind in ('ml', 'source') else 'evidence', (REPO / path).read_bytes())
    plan = m.strict_json(raw[roles['source_plan']])
    parameters = {'build': '/fixture/build', 'prefix': '/fixture/tool', 'core': '/fixture/core',
        'stdlib': '/fixture/tool/lib/ocaml', 'package_dirs': {'zarith': '/fixture/tool/lib/zarith',
            'camlp5': '/fixture/tool/lib/camlp5'}, 'ancestor_builds': ['/fixture/origin'],
        'dynlink_archive': '/fixture/tool/lib/ocaml/dynlink/dynlink.cma'}
    source_members, templates = {}, {}
    for row in plan['load_rows']:
        unit = row['unit']
        content = None if unit in m.CONTROL_PINS else (REPO / row['preserved_source']).read_bytes()
        source_members[unit] = add('staged_' + unit, '/fixture/build/' + unit.lower() + '.ml', 'ml', 'source', content)
    source_members[m.BOOTSTRAP] = add('staged_bootstrap', '/fixture/build/' + m.BOOTSTRAP.lower() + '.ml', 'ml', 'source')
    for unit in m.CONTROL_PINS:
        path = REPO / cloud / 'evidence/hol-dynamic-stage2-linux-binding-source-v1/controls-v4' / (unit.lower() + '.ml.in')
        templates[unit] = add('template_' + unit, '/fixture/templates/' + path.name, 'source', 'source', path.read_bytes())
    for unit in [m.BOOTSTRAP] + [row['unit'] for row in plan['load_rows']]:
        for ext in ('cmo', 'cmi'):
            add('fresh_' + unit + '_' + ext, '/fixture/build/' + unit.lower() + '.' + ext, ext, 'fresh36')
    add('fresh_baseline', '/fixture/build/stage2-baseline.byte', 'bytecode', 'fresh36')
    for role in m.LATE_ROLES:
        name = 'metadata-context.json' if role == 'metadata_context' else role + '.json'
        roles[role] = add(role, '/fixture/sources/' + name, 'evidence', 'evidence')
    late_rows = []
    for index in range(38):
        late_rows.append({key: add('late_%02d_%s' % (index, key), '/fixture/late/job-%02d/%s' % (index, name),
                                  'evidence', 'evidence') for key, name in m.LATE_EVIDENCE_NAMES.items()})
    native_pin = 'a' * 64
    python = add('python', '/fixture/native/python3', 'elf', 'native', pin=native_pin)
    for role in m.EXECUTABLE_ROLES:
        roles[role] = python
    add('env', '/usr/bin/env', 'elf', 'native', pin='b' * 64)
    # Canonical target and alias are distinct retained lexical initial inputs.
    add('old_cmo', '/fixture/origin/old.cmo', 'cmo', 'accepted342', pin='c' * 64, original='/retained/old.cmo')
    add('old_alias', '/fixture/origin/old_alias.cmo', 'cmo', 'native', pin='c' * 64, canonical='/fixture/origin/old.cmo')
    add('accepted_parser', '/fixture/core/pa_j.cmo', 'cmo', 'accepted342', pin='d' * 64,
        original='/retained/core/pa_j.cmo')
    tool_files = {}
    for name, kind in [('bin/ocamlc', 'toolchain_file'), ('bin/ocamlrun', 'elf'), ('bin/ocaml', 'toolchain_file'),
                       ('bin/camlp5r', 'toolchain_file'), ('lib/ocaml/compiler-libs/ocamlcommon.cma', 'cma'),
                       ('lib/ocaml/compiler-libs/helper.cmi', 'cmi'), ('lib/ocaml/stdlib.cma', 'cma'),
                       ('lib/ocaml/std_exit.cmo', 'cmo'), ('lib/ocaml/dynlink/dynlink.cma', 'cma'),
                       ('lib/ocaml/unix/unix.cma', 'cma'), ('lib/zarith/zarith.cma', 'cma'),
                       ('lib/camlp5/pa_lexer.cmo', 'cmo'), ('lib/camlp5/pa_extend.cmo', 'cmo'),
                       ('lib/camlp5/q_MLast.cmo', 'cmo')]:
        pin = hashlib.sha256(('SYNTHETIC METADATA ONLY ' + name).encode()).hexdigest()
        add('tool_' + name.replace('/', '_'), '/fixture/tool/' + name, kind, 'toolchain', pin=pin)
        tool_files[name] = {'sha256': pin, 'canonical_relative': name, 'kind': 'regular', 'link_target': None}
    frame = m.canonical({'files': tool_files, 'fixture_only': True})
    roles['toolchain_frame'] = add('toolchain_frame', '/fixture/sources/synthetic-frame.json', 'evidence', 'evidence', frame)
    ledger = m.canonical({'fixture_only': True, 'no_mathematics_or_native_payload': True})
    result = m.canonical({'status': 'fresh_remaining100_exact516_exports_and_state_extension_passed',
        'ledger_sha256': m.sha(ledger), 'full_port_complete': False, 'port_proof_acceptance': False,
        'commands': [{'label': 'fixture_' + str(i), 'command': ['fixture', '-pp',
            '/retained/camlp5r -I /retained/camlp5 pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I /retained/core pa_j.cmo']}
            for i in range(105)] + [
            {'label': 'link', 'command': ['/retained/ocamlc', 'unix.cma', 'zarith.cma', '/retained/old.cmo', '-o', 'baseline.byte']}],
        'inputs': {'/retained/old.cmo': 'c' * 64, '/retained/core/pa_j.cmo': 'd' * 64}, 'fixture_only': True})
    report = m.canonical({'status': 'actual_remaining100_exact516_exports_and_strict_chain_verified',
        'full_port_complete': False, 'historical_registry446_or_stage2_acceptance': False,
        'result_sha256': m.sha(result), 'ledger_sha256': m.sha(ledger), 'fixture_only': True})
    root = m.canonical({'component_replay_accepted': True, 'accepted_mathematical_source_prefix': 342,
        'stage2_acceptance': False, 'full_port_complete': False,
        'auditor_report': {'sha256': m.sha(report)}, 'fixture_only': True})
    for role, content in [('origin_ledger', ledger), ('origin_result', result), ('origin_auditor', report), ('origin_root', root)]:
        roles[role] = add(role, '/fixture/sources/' + role + '.json', 'evidence', 'evidence', content)
    for name, pin in {**plan['helpers'], **plan['supervisor_source_pins']}.items():
        basename = Path(name).name
        if basename == 'linux_job.py':
            continue
        add('frozen_' + basename, '/fixture/frozen/' + basename, 'source', 'source', pin=pin)
    for role, source, catalog, schema, extra in [
        ('metadata_review', 'reader_source', 'metadata_catalog', 'hol_stage2_metadata_reader_source_review_v1',
         {'complete_fields': sorted(m.METADATA_FIELDS)}),
        ('observer_review', 'observer_source', 'observer_catalog', 'hol_stage2_artifact_observer_source_review_v1',
         {'required_observations': m.OBSERVER_OBSERVATIONS})]:
        document = {'schema': schema, 'reader_source_member': roles[source], 'reader_source_sha256': m.PINS[source],
            'reader_command': ['/fixture/native/python3', '-I', '-B', artifacts[roles[source]]['path'],
                               '--catalog', artifacts[roles[catalog]]['path']], 'source_review_passed': True,
            'execution_authorized': False, 'proof_acceptance': False, 'full_port_complete': False, **extra}
        roles[role] = add(role, '/fixture/sources/' + role + '.json', 'evidence', 'evidence', m.canonical(document))
    review = {'schema': 'hol_stage2_generation_clock_source_review_v1', 'producer_source_member': roles['clock_source'],
        'producer_source_sha256': m.PINS['clock_source'], 'producer_executable_member': python,
        'required_observations': m.CLOCK_OBSERVATIONS, 'source_review_passed': True,
        'execution_authorized': False, 'proof_acceptance': False, 'full_port_complete': False}
    roles['clock_review'] = add('clock_review', '/fixture/sources/clock_review.json', 'evidence', 'evidence', m.canonical(review))
    roots = sorted({'/fixture/sources', '/fixture/templates', '/fixture/frozen', '/fixture/build', '/fixture/native',
        '/fixture/origin', '/fixture/core', '/fixture/tool', '/fixture/tool/lib/ocaml', '/fixture/tool/lib/ocaml/unix',
        '/fixture/tool/lib/ocaml/compiler-libs', '/fixture/tool/lib/ocaml/dynlink', '/fixture/tool/lib/zarith',
        '/fixture/tool/lib/camlp5', '/fixture/late', '/usr/bin'})
    request = {'schema': 'hol_stage2_full39_instantiation_request_v2', 'artifacts': artifacts, 'roles': roles,
        'source_members': source_members, 'control_template_members': templates, 'recipe_parameters': parameters,
        'run_directory': '/fixture/runtime-new', 'nonce': 'f' * 64, 'roots': roots,
        'plan_path': '/fixture/external/new-plan.json', 'producer_evidence_directory': '/fixture/evidence-new',
        'late_job_evidence': late_rows}
    replacements = {'origin_root': m.sha(root), 'origin_auditor': m.sha(report), 'toolchain_frame': m.sha(frame)}
    return request, raw, replacements


class SourceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.base = fixture()

    def setUp(self):
        self.request, self.raw, self.replacements = copy.deepcopy(self.base)

    def build(self):
        raw = m.canonical(self.request)
        # Clearly marked tiny metadata replacement; never production acceptance.
        with patch.dict(m.PINS, self.replacements), patch('builtins.open', side_effect=AssertionError('IO in pure API')):
            return m.instantiate(raw, m.sha(raw), self.raw)

    def bad(self, text=None):
        with self.assertRaises(ValueError) if text is None else self.assertRaisesRegex(ValueError, text):
            self.build()

    def update_raw(self, role, document):
        member = self.request['roles'][role]
        self.raw[member] = m.canonical(document)
        self.request['artifacts'][member]['sha256'] = m.sha(self.raw[member])

    def test_public_fixed_pins_refuse_synthetic_origin(self):
        raw = m.canonical(self.request)
        with self.assertRaisesRegex(ValueError, 'changed fixed toolchain_frame'):
            m.instantiate(raw, m.sha(raw), self.raw)

    def test_full_shape_exact39_and_holds(self):
        result = self.build(); plan = m.strict_json(result['clock_plan_bytes'])
        self.assertEqual(len(plan['jobs']), 39)
        self.assertEqual([row['label'] for row in plan['jobs'][-3:]], ['link', 'metadata', 'observer'])
        self.assertEqual(sum(len(row['outputs']) for row in plan['jobs']), 73)
        self.assertEqual([row['seconds'] for row in plan['jobs']], [90] * 37 + [30] * 2)
        self.assertTrue(all(value is None for value in result['actual_anchors'].values()))
        self.assertTrue(all(result[key] is False for key in m.FALSE_FLAGS))
        self.assertFalse(result['actual_artifact_provenance_verified'])

    def test_context_dag_and_initial_auxiliary(self):
        result = self.build(); context = m.strict_json(result['metadata_context_bytes'])
        plan = m.strict_json(result['clock_plan_bytes'])
        ctxpath = '/fixture/sources/metadata-context.json'
        self.assertNotIn(ctxpath, context['auxiliary_inputs'])
        self.assertEqual(plan['initial_inputs'][ctxpath], result['metadata_context_sha256'])
        self.assertEqual(set(context['auxiliary_inputs']) | {ctxpath}, set(plan['initial_inputs']))
        self.assertNotIn(plan['metadata_catalog'], plan['initial_inputs'])
        self.assertNotIn(plan['observer_catalog'], plan['initial_inputs'])
        self.assertNotIn(result['clock_plan_path'], plan['initial_inputs'])
        self.assertEqual(context['helper']['environment'], result['binding_inputs']['environment'])

    def test_source_preparation33_and_three_late_controls(self):
        result = self.build(); prepared = result['prepared_bytes']
        for unit, member in self.request['source_members'].items():
            path = self.request['artifacts'][member]['path']
            if unit in m.CONTROL_PINS:
                self.assertNotIn(b'@@CONFIG@@', prepared[path])
                self.assertIn(self.request['nonce'].encode(), prepared[path])
                self.assertNotIn(b'let request_digest = "', prepared[path])
            else:
                self.assertEqual(prepared[path], self.raw[member])

    def test_alias_lexical_and_canonical_maps_preserved(self):
        result = self.build(); initial = result['binding_inputs']['initial_inputs']
        self.assertIn('/fixture/origin/old_alias.cmo', initial)
        self.assertNotIn('/fixture/origin/old_alias.cmo', result['canonical_initial_inputs'])
        self.assertEqual(result['canonical_initial_inputs']['/fixture/origin/old.cmo'], 'c' * 64)

    def test_directory_and_absence_checklists(self):
        result = self.build()
        self.assertIn('/fixture/build/runtime-home', result['required_directory_paths'])
        self.assertIn('/fixture/build/runtime-tmp', result['required_directory_paths'])
        self.assertIn('/fixture', result['required_directory_paths'])
        self.assertNotIn('/fixture/evidence-new', result['required_directory_paths'])
        self.assertIn('/fixture/evidence-new', result['must_be_absent_paths_before_generation'])
        self.assertEqual(len(result['must_be_absent_paths_before_generation']), 304)

    def test_complete_late228_partition_and_context_cycle_absent(self):
        result = self.build(); plan = m.strict_json(result['clock_plan_bytes'])
        context = m.strict_json(result['metadata_context_bytes'])
        self.assertEqual(plan['schema'], 'hol_stage2_generation_clock_plan_v2')
        members = {member for row in plan['late_job_evidence'] for member in row.values()}
        self.assertEqual(len(members), 228)
        self.assertEqual(result['binding_inputs']['compile_receipts'], plan['late_job_evidence'][:37])
        self.assertEqual(result['binding_inputs']['metadata_execution'], plan['late_job_evidence'][37])
        self.assertEqual(set(result['binding_inputs']['observation_execution'].values()),
                         {'observation-job/' + name for name in m.LATE_EVIDENCE_NAMES.values()})
        for member in members:
            row = result['binding_inputs']['artifacts'][member]
            self.assertIsNone(row['sha256'])
            self.assertNotIn(row['path'], plan['initial_inputs'])
            self.assertNotIn(row['path'], context['auxiliary_inputs'])
            self.assertNotIn(member, context['origins'])
            self.assertNotIn(row['path'], result['binding_inputs']['source_pins'])
            self.assertNotIn(row['path'], result['prepared_bytes'])
            self.assertIn(row['path'], result['must_be_absent_paths_before_generation'])

    def test_late38_count_refused(self):
        self.request['late_job_evidence'].pop(); self.bad('exact38')

    def test_late_missing_key_refused(self):
        self.request['late_job_evidence'][0].pop('log'); self.bad('closed object')

    def test_late_duplicate_refused(self):
        self.request['late_job_evidence'][1]['receipt'] = self.request['late_job_evidence'][0]['receipt']
        self.bad('duplicate late evidence')

    def test_late_provider_kind_refused(self):
        member = self.request['late_job_evidence'][37]['log']
        self.request['artifacts'][member]['kind'] = 'cmi'; self.bad('provider-kind')

    def test_late_preseeded_refused(self):
        member = self.request['late_job_evidence'][0]['receipt']
        self.request['artifacts'][member]['sha256'] = '0' * 64; self.bad('preseeded')

    def test_late_wrong_origin_refused(self):
        member = self.request['late_job_evidence'][0]['receipt']
        self.request['artifacts'][member]['origin'] = 'native'; self.bad('provider-kind')

    def test_late_alias_refused(self):
        member = self.request['late_job_evidence'][0]['receipt']
        self.request['artifacts'][member]['canonical_path'] = '/fixture/old/receipt.json'; self.bad('aliased')

    def test_recipe_code_layout_exact_named_dependencies(self):
        result = self.build(); code = result['binding_inputs']['recipe_code_members']
        self.assertFalse(code['actual_directory_membership_verified'])
        self.assertEqual(code['explicit_archive_inputs'], {'unix.cma': 'artifacts/tool_lib_ocaml_unix_unix.cma',
                                                         'zarith.cma': 'artifacts/tool_lib_zarith_zarith.cma'})
        self.assertEqual(code['direct_preprocessor_inputs']['pa_j.cmo'], 'artifacts/accepted_parser')
        self.assertEqual(len(code['implicit_standard_inputs']), 2)

    def test_prior_link_cmo_misclassification_refused(self):
        self.request['artifacts']['artifacts/old_cmo']['kind'] = 'toolchain_file'
        self.bad('prior link object must be classified CMO')

    def test_implicit_library_misclassification_refused(self):
        self.request['artifacts']['artifacts/tool_lib_ocaml_stdlib.cma']['kind'] = 'toolchain_file'
        self.bad('recipe code kind/origin')

    def test_std_exit_misclassification_refused(self):
        self.request['artifacts']['artifacts/tool_lib_ocaml_std_exit.cmo']['kind'] = 'toolchain_file'
        self.bad('recipe code kind/origin')

    def test_dynlink_misclassification_refused(self):
        self.request['artifacts']['artifacts/tool_lib_ocaml_dynlink_dynlink.cma']['kind'] = 'toolchain_file'
        self.bad('recipe code kind/origin')

    def test_explicit_library_misclassification_refused(self):
        self.request['artifacts']['artifacts/tool_lib_ocaml_unix_unix.cma']['kind'] = 'toolchain_file'
        self.bad('recipe code kind/origin')

    def test_earlier_archive_shadow_refused(self):
        self.request['artifacts']['artifacts/archive_shadow'] = {'path': '/fixture/build/unix.cma',
            'sha256': '1' * 64, 'origin': 'native', 'original_path': None,
            'kind': 'cma', 'canonical_path': '/fixture/build/unix.cma'}
        self.bad('recipe code kind/origin')

    def test_direct_preprocessor_misclassification_refused(self):
        self.request['artifacts']['artifacts/tool_lib_camlp5_pa_lexer.cmo']['kind'] = 'toolchain_file'
        self.bad('recipe code kind/origin')

    def test_direct_preprocessor_shadow_refused(self):
        self.request['artifacts']['artifacts/preprocessor_shadow'] = {'path': '/fixture/build/pa_extend.cmo',
            'sha256': '1' * 64, 'origin': 'native', 'original_path': None,
            'kind': 'cmo', 'canonical_path': '/fixture/build/pa_extend.cmo'}
        self.bad('shadowed supplied preprocessor')

    def test_parser_misclassification_refused(self):
        self.request['artifacts']['artifacts/accepted_parser']['kind'] = 'toolchain_file'
        self.bad('recipe code kind/origin')

    def test_parser_wrong_current_core_refused(self):
        row = self.request['artifacts']['artifacts/accepted_parser']; row['path'] = row['canonical_path'] = '/fixture/build/pa_j.cmo'
        self.bad('current HOL parser differs')

    def test_external_request_pin(self):
        raw = m.canonical(self.request)
        with self.assertRaisesRegex(ValueError, 'external request pin'):
            m.instantiate(raw, '0' * 64, self.raw)

    def test_duplicate_json_keys(self):
        raw = b'{"schema":1,"schema":2}'
        with self.assertRaisesRegex(ValueError, 'duplicate JSON key'):
            m.instantiate(raw, m.sha(raw), {})

    def test_no_extra_request_fields(self):
        self.request['actual_native_verified'] = True; self.bad('closed object')

    def test_unknown_native_raw_refused(self):
        self.raw['artifacts/python'] = b'not native evidence'; self.bad('missing/extra supplied')

    def test_changed_source_refused(self):
        key = self.request['roles']['reader_source']; self.raw[key] += b'\n'
        self.request['artifacts'][key]['sha256'] = m.sha(self.raw[key]); self.bad('changed fixed reader_source')

    def test_review_false_refused(self):
        role = 'metadata_review'; review = m.strict_json(self.raw[self.request['roles'][role]])
        review['source_review_passed'] = False; self.update_raw(role, review); self.bad('externally supplied')

    def test_review_wrong_command_refused(self):
        role = 'observer_review'; review = m.strict_json(self.raw[self.request['roles'][role]])
        review['reader_command'][2] = '-c'; self.update_raw(role, review); self.bad('exact selection')

    def test_review_execution_claim_refused(self):
        role = 'clock_review'; review = m.strict_json(self.raw[self.request['roles'][role]])
        review['execution_authorized'] = True; self.update_raw(role, review); self.bad('externally supplied')

    def test_review_source_member_refused(self):
        role = 'metadata_review'; review = m.strict_json(self.raw[self.request['roles'][role]])
        review['reader_source_member'] = self.request['roles']['observer_source']
        self.update_raw(role, review); self.bad('exact selection')

    def test_missing_frame_member_refused(self):
        self.request['artifacts'].pop('artifacts/tool_lib_ocaml_std_exit.cmo'); self.bad('complete retained toolchain')

    def test_wrong_frame_alias_refused(self):
        self.request['artifacts']['artifacts/tool_bin_ocamlc']['canonical_path'] = '/fixture/tool/bin/other'
        self.bad('canonical alias differs')

    def test_preseeded_fresh_output_refused(self):
        self.request['artifacts']['artifacts/fresh_baseline']['sha256'] = '0' * 64
        self.bad('fresh output preseeded')

    def test_preseeded_context_refused(self):
        self.request['artifacts'][self.request['roles']['metadata_context']]['sha256'] = '0' * 64
        self.bad('derived evidence is preseeded')

    def test_preseeded_catalog_refused(self):
        self.request['artifacts'][self.request['roles']['observer_catalog']]['sha256'] = '0' * 64
        self.bad('derived evidence is preseeded')

    def test_unbound_initial_hash_refused(self):
        self.request['artifacts']['artifacts/env']['sha256'] = None
        self.bad('unclassified missing')

    def test_alias_target_missing_refused(self):
        self.request['artifacts']['artifacts/old_alias']['canonical_path'] = '/fixture/missing.cmo'
        self.bad('canonical target absent')

    def test_alias_hash_mismatch_refused(self):
        self.request['artifacts']['artifacts/old_alias']['sha256'] = 'd' * 64
        self.bad('canonical target absent')

    def test_source_alias_refused(self):
        row = self.request['artifacts'][self.request['roles']['reader_source']]
        row['canonical_path'] = '/fixture/elsewhere.py'; self.bad('ingress must be canonical')

    def test_duplicate_artifact_path_refused(self):
        self.request['artifacts']['artifacts/extra'] = copy.deepcopy(self.request['artifacts']['artifacts/python'])
        self.bad('duplicate path')

    def test_missing_search_root_refused(self):
        self.request['roots'].remove('/fixture/tool/lib/ocaml/compiler-libs')
        self.bad('admitted search root absent')

    def test_evidence_root_overlap_refused(self):
        self.request['producer_evidence_directory'] = '/fixture/build/output'; self.bad('overlaps artifact')

    def test_plan_self_hash_layout_refused(self):
        self.request['plan_path'] = '/fixture/sources/new-plan.json'; self.bad('outside artifact inventory')

    def test_toplevel_not_bytecode(self):
        self.request['artifacts']['artifacts/tool_bin_ocaml']['kind'] = 'bytecode'; self.bad('helper toolchain role')

    def test_helper_cmi_not_hidden(self):
        self.request['artifacts']['artifacts/tool_lib_ocaml_compiler-libs_helper.cmi']['kind'] = 'toolchain_file'
        self.bad('interface left uninspected')

    def test_nonaccepted_original_path_refused(self):
        self.request['artifacts']['artifacts/python']['original_path'] = '/retained/anything'
        self.bad('nonaccepted artifact')

    def test_no_source_side_effect_imports(self):
        source = (HERE / 'instantiate_full39_v2.py').read_bytes(); tree = ast.parse(source)
        imports = {alias.name for node in ast.walk(tree) if isinstance(node, ast.Import) for alias in node.names}
        self.assertEqual(imports, {'ast', 'hashlib', 'json', 'math', 're', 'shlex'})
        self.assertNotIn('subprocess', source.decode()); self.assertNotIn('open(', source.decode())


if __name__ == '__main__':
    unittest.main(verbosity=2)
