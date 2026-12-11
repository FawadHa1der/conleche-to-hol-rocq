"""Independent held-shape tests; synthetic origin pins never pass the public API."""
import ast
import copy
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import unittest
from unittest.mock import patch

HERE = Path(__file__).absolute().parent
PACKET = HERE.parent
SNAPSHOT = PACKET / 'review-snapshot-v2/instantiate_full39_v2.py'
spec = importlib.util.spec_from_file_location('independent_shape_fixtures', PACKET / 'review-snapshot-v2/test_instantiation_v2.py')
f = importlib.util.module_from_spec(spec); spec.loader.exec_module(f)
f.REPO = HERE.parents[4]
m = f.m
EXPECTED = '70ba444b808b61f306caccd8587c8988889d11863437c7f68379dd27dfdb1e0a'
BINDER_PATH = PACKET.parent / 'hol-stage2-metadata-context-binding-source-v3/hol_stage2_linux_binding_v3.py'
bt = ast.parse(BINDER_PATH.read_bytes())
BN = {'__name__': 'independent_pure_context_join', 'PurePosixPath': PurePosixPath,
      'require': m.require, 'sha': m.sha, 'digest': m.digest, 'strict_json': m.strict_json,
      'fields': m.fields, 'absolute': m.absolute}
node = next(n for n in bt.body if isinstance(n, ast.FunctionDef) and n.name == 'bind_metadata_context')
exec(compile(ast.Module(body=[node], type_ignores=[]), '<pinned-pure-context-join>', 'exec'), BN)


class ReviewTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.base = f.fixture()
    def setUp(self): self.request, self.raw, self.synthetic_pins = copy.deepcopy(self.base)
    def build(self):
        raw = m.canonical(self.request)
        with patch.dict(m.PINS, self.synthetic_pins), patch('builtins.open', side_effect=AssertionError('IO forbidden')):
            return m.instantiate(raw, m.sha(raw), self.raw)
    def test_exact_snapshot_and_main(self):
        self.assertEqual(hashlib.sha256(SNAPSHOT.read_bytes()).hexdigest(), EXPECTED)
        self.assertEqual(SNAPSHOT.read_bytes(), (PACKET / 'instantiate_full39_v2.py').read_bytes())
        self.assertEqual(hashlib.sha256(BINDER_PATH.read_bytes()).hexdigest(),
            '683c90c04d50e564ed7b0855d470ee28ed6993f763eab45bb251ba8fa1ede1f2')
    def test_public_fixed_origin_pins_refuse_all_synthetic_success_fixtures(self):
        raw = m.canonical(self.request)
        with self.assertRaises(ValueError): m.instantiate(raw, m.sha(raw), self.raw)
    def test_all_authority_outputs_remain_false_and_actual_anchors_null(self):
        result = self.build()
        for key in ('execution_authorized', 'runtime_activated', 'proof_acceptance', 'full_port_complete',
                    'actual_binding_accepted', 'actual_artifact_provenance_verified'):
            self.assertIs(result[key], False)
        self.assertTrue(all(value is None for value in result['actual_anchors'].values()))
    def test_late_receipt_log_have_no_pre38_dependencies(self):
        result = self.build(); context = m.strict_json(result['metadata_context_bytes'])
        plan = m.strict_json(result['clock_plan_bytes'])
        members = {member for row in self.request['late_job_evidence'] for member in row.values()}
        paths = {self.request['artifacts'][member]['path'] for member in members}
        self.assertEqual(len(members), 228)
        self.assertFalse(members & set(context['origins']))
        for mapping in (context['auxiliary_inputs'], plan['initial_inputs'], result['binding_inputs']['source_pins'],
                        result['prepared_bytes']):
            self.assertFalse(paths & set(mapping))
        self.assertTrue(paths <= set(result['must_be_absent_paths_before_generation']))
        self.assertTrue(paths <= {row['path'] for row in plan['artifacts'].values()})
    def test_exact_metadata_catalog_classification_is_not_reduced(self):
        result = self.build(); context = m.strict_json(result['metadata_context_bytes'])
        artifacts = result['binding_inputs']['artifacts']
        expected = {member: row['origin'] for member, row in artifacts.items()
                    if row['kind'] in ('cmi', 'cmo', 'cma', 'bytecode', 'elf')}
        self.assertEqual(context['origins'], expected)
        self.assertEqual(sum(row['origin'] == 'fresh36' and row['kind'] in ('cmi', 'cmo', 'bytecode')
                             for row in artifacts.values()), 73)
    def test_observer_owns_no_artifact_copy_of_itself(self):
        result = self.build(); binding = result['binding_inputs']
        self.assertEqual(len(binding['compile_receipts']), 37)
        self.assertEqual(binding['metadata_execution'], self.request['late_job_evidence'][37])
        self.assertEqual(set(binding['observation_execution'].values()),
            {'observation-job/' + name for name in m.LATE_EVIDENCE_NAMES.values()})
        self.assertTrue(set(binding['observation_execution'].values()).isdisjoint(binding['artifacts']))
    def test_no_prepared_or_caller_supplied_fake_receipt(self):
        member = self.request['late_job_evidence'][37]['receipt']
        self.raw[member] = b'{"fake_receipt":true}'
        with self.assertRaisesRegex(ValueError, 'missing/extra supplied'): self.build()
    def test_external_source_review_cannot_gain_proof_authority(self):
        member = self.request['roles']['metadata_review']; value = m.strict_json(self.raw[member])
        value['proof_acceptance'] = True; self.raw[member] = m.canonical(value)
        self.request['artifacts'][member]['sha256'] = m.sha(self.raw[member])
        with self.assertRaisesRegex(ValueError, 'source-only review'): self.build()
    def test_extra_same_hash_alias_retains_lexical_input_and_target(self):
        result = self.build(); inputs = result['binding_inputs']['initial_inputs']
        self.assertEqual(inputs['/fixture/origin/old_alias.cmo'], inputs['/fixture/origin/old.cmo'])
        self.assertNotIn('/fixture/origin/old_alias.cmo', result['canonical_initial_inputs'])
        self.assertEqual(result['retained_canonical_paths']['/fixture/origin/old_alias.cmo'],
                         '/fixture/origin/old.cmo')
    def test_preseeded_metadata38_receipt_or_provider_kind_refuses(self):
        member = self.request['late_job_evidence'][37]['receipt']
        self.request['artifacts'][member]['sha256'] = 'a' * 64
        with self.assertRaises(ValueError): self.build()
        self.request, self.raw, self.synthetic_pins = copy.deepcopy(self.base)
        self.request['artifacts'][member]['kind'] = 'cmo'
        with self.assertRaises(ValueError): self.build()
    def test_producer_output_is_outside_every_observed_root(self):
        result = self.build()
        self.assertTrue(all(m.disjoint(root, result['producer_evidence_directory']) for root in self.request['roots']))
        self.assertNotIn(result['producer_evidence_directory'], result['required_directory_paths'])
        self.assertIn('/fixture/build/runtime-home', result['required_directory_paths'])
        self.assertIn('/fixture/build/runtime-tmp', result['required_directory_paths'])
        self.assertIn('/fixture/late', result['required_directory_paths'])
    def test_exact_binder_context_join_accepts_held_shape_not_provenance(self):
        result = self.build(); binding = result['binding_inputs']; artifacts = copy.deepcopy(binding['artifacts'])
        for row in artifacts.values():
            if row['sha256'] is None: row['sha256'] = 'd' * 64  # explicitly fictional terminal pins
        bypath = {row['path']: (member, row) for member, row in artifacts.items()}
        snapshot = {'paths': {path: {'kind': 'regular', 'canonical_path': path} for path in bypath},
                    'trees': {root: {} for root in self.request['roots']}}
        catalog = {'artifacts': {member: {key: row[key] for key in ('path', 'sha256', 'kind')}
            for member, row in artifacts.items() if row['kind'] in m.CATALOG_KINDS}}
        source_review = m.strict_json(self.raw[self.request['roles']['metadata_review']])
        context_member = self.request['roles']['metadata_context']
        ctx = BN['bind_metadata_context']({context_member: result['metadata_context_bytes']}, binding,
            artifacts, bypath, snapshot, self.request['recipe_parameters'],
            binding['metadata_expected_command']['command'], source_review, catalog, binding['environment'])
        self.assertEqual(ctx, m.strict_json(result['metadata_context_bytes']))
        self.assertFalse(result['actual_binding_accepted'])
    def test_no_operational_module_imports_or_entrypoint(self):
        tree = ast.parse(SNAPSHOT.read_bytes())
        names = {alias.name for node in tree.body if isinstance(node, ast.Import) for alias in node.names}
        self.assertEqual(names, {'ast', 'hashlib', 'json', 'math', 're', 'shlex'})
        self.assertFalse(any(isinstance(node, ast.If) for node in tree.body))
        self.assertNotIn('open(', SNAPSHOT.read_text())
    def test_full_normal_link_and_parser_members_are_explicit(self):
        result = self.build(); selected = result['binding_inputs']['recipe_code_members']
        self.assertFalse(selected['actual_directory_membership_verified'])
        self.assertEqual([self.request['artifacts'][member]['path'].split('/')[-1]
                          for member in selected['implicit_standard_inputs']], ['stdlib.cma', 'std_exit.cmo'])
        self.assertEqual(set(selected['explicit_archive_inputs']), {'unix.cma', 'zarith.cma'})
        self.assertEqual(set(selected['direct_preprocessor_inputs']),
                         {'pa_lexer.cmo', 'pa_extend.cmo', 'q_MLast.cmo', 'pa_j.cmo'})
    def test_std_exit_cannot_be_hidden_as_toolchain_file(self):
        row = next(row for row in self.request['artifacts'].values() if row['path'].endswith('/std_exit.cmo'))
        row['kind'] = 'toolchain_file'
        with self.assertRaisesRegex(ValueError, 'recipe code kind'): self.build()
    def test_parser_cmo_cannot_be_hidden_as_toolchain_file(self):
        row = next(row for row in self.request['artifacts'].values() if row['path'].endswith('/pa_j.cmo'))
        row['kind'] = 'toolchain_file'
        with self.assertRaisesRegex(ValueError, 'recipe code kind'): self.build()
    def test_prior_object_cannot_be_hidden_from_metadata(self):
        row = next(row for row in self.request['artifacts'].values() if row['path'] == '/fixture/origin/old.cmo')
        row['kind'] = 'toolchain_file'
        with self.assertRaisesRegex(ValueError, 'classified CMO'): self.build()


if __name__ == '__main__': unittest.main()
