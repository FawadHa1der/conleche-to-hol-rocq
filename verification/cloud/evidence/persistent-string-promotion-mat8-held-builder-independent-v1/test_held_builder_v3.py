"""Held source derivation and fictional in-memory lifecycle tests only.

No concrete GEN, actual MAT candidate/output, provider payload, preparation or
materialization is read or executed. The builder stops before output code.
"""
import ast
import hashlib
import json
from pathlib import Path
from types import SimpleNamespace
import unittest

HERE = Path(__file__).absolute().parent
E = HERE.parent
CLOUD = E.parent
H13 = E / 'persistent-string-promotion-recovery-gate-source-v13'
PATHS = {
    'builder': E / 'persistent-string-promotion-boundary-builder-source-v8/build-source-v3.py',
    'hold': E / 'persistent-string-promotion-boundary-builder-source-v8/generation-hold-v3.json',
    'mat7': E / 'persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py',
    'context': E / 'persistent-string-promotion-boundary-prepared-context-source-v1/prepared_context_v2.py',
    'context_root': CLOUD / 'persistent-string-promotion-boundary-prepared-context-root-source-review-v2.json',
    'context_peer': E / 'persistent-string-promotion-v13-phase-buffer-budget-independent-v1/prepared-context-review-v2.json',
    'helper': H13 / 'helper-representation-integration-v1/recovery_operational_v13.represented.py',
    'helper_base': H13 / 'routes/recovery_operational_v13.draft03.py',
    'provider': H13 / 'historical-representation-source-v1/provider.draft09.py',
    'policy': H13 / 'historical-representation-source-v1/fixed-policy-v4.json',
}
PINS = {
    'builder': '070b5e2e997a0a1784933a6f084e4ea70612d82656007d796f318f6aeec523cd',
    'mat7': '428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d',
    'context': '6645730c9a5a6d80e4a24825b463402ebb3782eda82f3b37fd275e87fbe17dca',
    'context_root': '0363f08e579b91f3fed0f6f83e6e951363bd88f7b12d3ece3f13d4dfc46a01dc',
    'context_peer': 'b6ca2c795bf06d55a0d4b8fe9dd68fc5fba3a862454bf82fa4106b3417897f59',
    'helper': 'e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588',
    'helper_base': '101d3facab7193a1fa7af0dd04b32071ffef27af36b83ad5dd56221698ea16b6',
    'provider': 'b55630fa703309092b4cbbbf21e90287d89aca7ac570bfb652ac7fe0e5095ce3',
    'policy': 'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43',
}
RAW = {key: path.read_bytes() for key, path in PATHS.items()}
for key, pin in PINS.items():
    assert hashlib.sha256(RAW[key]).hexdigest() == pin, key


def functions(source):
    source = source.decode() if isinstance(source, bytes) else source
    return {n.name: ast.get_source_segment(source, n) for n in ast.parse(source).body
            if isinstance(n, (ast.FunctionDef, ast.ClassDef))}


def derive_in_memory():
    # The pending GEN and its plan/guard/outer/migration descriptors are fictional.
    # The exact concrete helper and already reviewed context source are real
    # repository source bytes, never native/artifact payload bytes.
    fixture = {
        '/fictional/held/plan.json': json.dumps({'schema': 'persistent_string_promotion_recovery_source_plan_v13',
            'actual_anchors': {str(i): None for i in range(18)}}).encode(),
        '/fictional/held/migration.py': b"FICTIONAL_MIGRATION = 'NOT_ACTUAL_GEN'\ndef fixture_migration():\n return False\n",
    }
    fixture['/fictional/held/guard.py'] = fixture['/fictional/held/migration.py']
    fixture['/fictional/held/outer.py'] = fixture['/fictional/held/migration.py']
    fixture['/fictional/held/helper.py'] = RAW['helper']
    gen = {key: {'path': '/fictional/held/' + name, 'sha256': hashlib.sha256(fixture['/fictional/held/' + name]).hexdigest()}
           for key, name in [('plan', 'plan.json'), ('guard', 'guard.py'), ('outer', 'outer.py'),
                             ('migration', 'migration.py'), ('helper', 'helper.py')]}
    available = {str(PATHS[key]): RAW[key] for key in ('mat7', 'context', 'context_root', 'context_peer', 'helper_base')}
    available.update(fixture)
    # This key is intercepted as an inert string. The actual GEN path is never opened.
    available[str(H13 / 'integration-represented-v1/source-generation.json')] = json.dumps(gen).encode()
    ns = {'__name__': 'held_source_transform', '__file__': '/fictional/review/build-source-v3.py'}
    calls = []
    def memory_read(path, pin=None):
        path = str(path); assert path in available, 'unlisted/operational read: ' + path
        raw = available[path]; digest = hashlib.sha256(raw).hexdigest()
        assert pin is None or digest == pin
        ns['checked'][path] = digest; calls.append(path); return raw
    ns['read'] = memory_read
    nodes = []
    for node in ast.parse(RAW['builder']).body:
        if isinstance(node, ast.FunctionDef) and node.name == 'read': continue
        if isinstance(node, ast.Expr) and isinstance(node.value, ast.Call) and isinstance(node.value.func, ast.Attribute) \
           and isinstance(node.value.func.value, ast.Name) and node.value.func.value.id == 'ast' \
           and node.value.func.attr == 'parse':
            break  # Stop before ast.parse(new), out=..., and every output/open/report statement.
        nodes.append(node)
    exec(compile(ast.Module(body=nodes, type_ignores=[]), '<held-derivation-no-output>', 'exec'), ns)
    ast.parse(ns['new'])
    return ns, calls


DERIVED, READ_CALLS = derive_in_memory()
OLD, NEW = functions(RAW['mat7']), functions(DERIVED['new'])
HELPER = functions(RAW['helper'])
POLICY = json.loads(RAW['policy'])


class DerivationTests(unittest.TestCase):
    def test_exact_six_changed_and_two_context_definitions(self):
        self.assertEqual({name for name in OLD if OLD[name] != NEW[name]},
            {'bind_audit_outputs', 'materialize', 'portable_decoder_job', 'prepare', 'retained_pure_functions', 'source_closure'})
        self.assertEqual(set(NEW) - set(OLD), {'seal_prepared_context', 'reuse_prepared_context'})
    def test_physical_and_archive_predicates_byte_identical(self):
        for name in ('Memory', 'RetainedSnapshot', 'prepared_snapshot', 'archive_bytes', 'modules'):
            self.assertEqual(NEW[name], OLD[name])
    def test_only_output_and_sources_assignments_change(self):
        def assignments(source):
            return {ast.dump(n.targets[0]): ast.dump(n.value) for n in ast.parse(source).body
                    if isinstance(n, ast.Assign) and len(n.targets) == 1}
        before, after = assignments(RAW['mat7']), assignments(DERIVED['new'])
        self.assertEqual(set(before), set(after))
        changed = {name for name in before if before[name] != after[name]}
        self.assertEqual(changed, {ast.dump(ast.Name(id=name, ctx=ast.Store())) for name in ('OUTPUT', 'SOURCES')})
    def test_exact_prepared_context_functions_reused(self):
        for name, source in functions(RAW['context']).items(): self.assertEqual(NEW[name], source)
    def test_history_before_inputs_before_factory(self):
        body = NEW['prepare']
        self.assertLess(body.index('history_ref=memory.add_history(history)'), body.index("inputs=h['Inputs']"))
        self.assertLess(body.index("inputs=h['Inputs']"), body.index("h['new_representation_provider'](inputs)"))
        self.assertEqual(body.count('history_ref=memory.add_history(history)'), 1)
        self.assertIn("'recorded_utc':binding['recorded_utc']", body)
        self.assertIn('persistent_string_promotion_post_disposition_history_v13', body)
    def test_one_prepare_owner_and_explicit_shared_routes(self):
        body = NEW['prepare']
        self.assertEqual(body.count("h['new_representation_provider'](inputs)"), 1)
        self.assertEqual(body.count('representation_provider.assert_same_physical_map('), 1)
        calls = [n for n in ast.walk(ast.parse(body)) if isinstance(n, ast.Call)]
        self.assertEqual(sum(k.arg == 'representation_provider' for n in calls for k in n.keywords), 2)
        self.assertIn("representation_provider.begin_phase('materializer.prepare')", body)
        self.assertLess(body.index('historical_representation=representation_provider.finish_phase()'),
                        body.index('memory._representation_provider=representation_provider'))
        self.assertNotIn('.summary(', body)
    def test_materialize_reuses_tuple_and_owner(self):
        body = NEW['materialize']
        self.assertIn('*,prepared_context=None', body)
        self.assertIn('else:prepared_context=reuse_prepared_context(binding,buffers,prepared_context)', body)
        self.assertIn('representation_provider=memory._representation_provider', body)
        self.assertEqual(body.count('representation_provider.assert_same_physical_map('), 1)
        self.assertIn('legacy,checked,representation_provider=representation_provider)', body)
        self.assertNotIn('new_representation_provider', body)
    def test_exact_four_identity_checks_and_two_summary_exports(self):
        self.assertEqual(HELPER['new_representation_provider'].count('.assert_same_physical_map('), 1)
        self.assertEqual(HELPER['validate'].count('.assert_same_physical_map('), 1)
        self.assertEqual(NEW['prepare'].count('.assert_same_physical_map(') +
                         NEW['materialize'].count('.assert_same_physical_map(') +
                         HELPER['new_representation_provider'].count('.assert_same_physical_map(') +
                         HELPER['validate'].count('.assert_same_physical_map('), 4)
        self.assertEqual(NEW['prepare'].count('.finish_phase()') + HELPER['validate'].count('.finish_phase()'), 2)
        self.assertNotIn('.summary(', HELPER['new_representation_provider'] + HELPER['validate'])
    def test_helper_provider_api_and_phase(self):
        self.assertIn('*, representation_provider):', HELPER['bundle_checks'])
        self.assertIn('*, representation_provider):', HELPER['later_history'])
        self.assertIn('*, representation_provider=None):', HELPER['validate'])
        self.assertIn("representation_phase='materializer.validate'", HELPER['validate'])
        self.assertIn('representation_provider.begin_phase(representation_phase)', HELPER['validate'])
    def test_exact20_map_scope_and_physical_fallback(self):
        body = NEW['portable_decoder_job']; tag = 'mat.portable_decoder_job.recipe_inputs'
        self.assertIn("open_whole_map('" + tag + "',outcome['recipe'],recipe['exact_input_sha256'])", body)
        self.assertIn('if path in scope.represented_refs:scope.file(path,pinned_sha)', body)
        self.assertIn('else:memory.file(path,pinned_sha)', body)
        self.assertIn('scope.finish()', body)
        row = POLICY['whole_map_contexts'][tag]
        self.assertEqual(row['logical_map_entry_count'], 20)
        self.assertEqual(row['required_phases'], ['materializer.prepare'])
        self.assertEqual(row['source_field'], 'exact_input_sha256')
    def test_null_review_pins_and_source_closure_extension(self):
        self.assertEqual([k for k, value in DERIVED['sources'].items() if value[1] is None], ['source_root', 'source_peer'])
        self.assertIn("for key in ('source_root','source_peer'):descriptor(ref(key))", NEW['prepare'])
        self.assertIn("'prepared_context','prepared_context_root','prepared_context_peer'", NEW['source_closure'])
        self.assertIn('persistent_string_promotion_v13_boundary_preparation_v1', NEW['prepare'])
        self.assertIn("'historical_representation':historical_representation", NEW['prepare'])
    def test_four_module_frame_and_fresh_output_binding(self):
        self.assertIn("for name in ('post','peer','capture','helper')", NEW['modules'])
        self.assertIn("OUTPUT = E+'/persistent-string-promotion-boundary-bindings-v10'", DERIVED['new'])
    def test_generation_hold_is_not_actual_generation(self):
        hold = json.loads(RAW['hold'])
        for key in ('actual_run_performed', 'source_builder_executed', 'concrete_materializer_generated',
                    'integrated_source_clearance', 'execution_authorization', 'proof_acceptance', 'full_port_complete'):
            self.assertIs(hold[key], False)
        self.assertEqual(hold['builder']['sha256'], PINS['builder'])


class ProviderIdentityTests(unittest.TestCase):
    def setUp(self):
        tree = ast.parse(RAW['provider']); cls = next(n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == '_Provider')
        node = next(n for n in cls.body if isinstance(n, ast.FunctionDef) and n.name == 'assert_same_physical_map')
        def need(value, message):
            if not value: raise ValueError(message)
        ns = {'_need': need}; exec(compile(ast.Module(body=[node], type_ignores=[]), '<actual-identity-method-only>', 'exec'), ns)
        self.check = ns['assert_same_physical_map']; self.pins = {'/fictional/input': 'a' * 64}
        self.raw = b'fictional immutable bytes'; self.buffers = {'/fictional/input': self.raw}
        self.owner = SimpleNamespace(_idle=lambda: None, _scope=None, _pins=dict(self.pins),
            _buffers=dict(self.buffers), _identity_exports=[], _policy_sha256='b' * 64)
        self.provider = SimpleNamespace(_owner=self.owner); self.owner._provider = self.provider
    def test_four_calls_then_fifth_refuses(self):
        for _ in range(4): self.check(self.provider, self.pins, self.buffers)
        self.assertEqual(len(self.owner._identity_exports), 4)
        with self.assertRaisesRegex(ValueError, 'finite reviewed'): self.check(self.provider, self.pins, self.buffers)
    def test_equal_bytes_replacement_is_not_same_object(self):
        changed = {'/fictional/input': bytes(bytearray(self.raw))}
        with self.assertRaisesRegex(ValueError, 'byte-object'): self.check(self.provider, self.pins, changed)
        self.assertFalse(self.owner._identity_exports)
    def test_added_history_after_owner_creation_refuses(self):
        pins = {**self.pins, '/fictional/history': 'c' * 64}; buffers = {**self.buffers, '/fictional/history': b'history'}
        with self.assertRaisesRegex(ValueError, 'immutable physical pins'): self.check(self.provider, pins, buffers)
    def test_active_scope_refuses_identity_export(self):
        self.owner._scope = object()
        with self.assertRaisesRegex(ValueError, 'idle owner'): self.check(self.provider, self.pins, self.buffers)


class PreparedContextTests(unittest.TestCase):
    def setUp(self):
        class Memory: pass
        def require(value, message):
            if not value: raise ValueError(message)
        def encode(value): return (json.dumps(value, sort_keys=True, indent=2) + '\n').encode()
        digest = lambda raw: hashlib.sha256(raw).hexdigest()
        ns = {'Memory': Memory, 'require': require, 'encode': encode, 'digest': digest,
              'prepared_snapshot': lambda memory: memory.fixture_snapshot}
        # Execute only the already reviewed two pure context functions.
        exec(compile(ast.parse(RAW['context']), '<exact-pure-context-fragment>', 'exec'), ns)
        self.seal, self.reuse = ns['seal_prepared_context'], ns['reuse_prepared_context']
        raw = b'fictional base bytes'; history = {'fixture_only': True, 'jobs': []}
        history_raw = encode(history); path = '/fictional/base'; hp = '/fictional/history.json'
        self.binding = {'input_refs': {path: digest(raw)}, 'fixture_only': True}
        self.buffers = {path: raw}; self.memory = Memory()
        self.memory.pins = {path: digest(raw), hp: digest(history_raw)}
        self.memory.buffers = {path: raw, hp: history_raw}; self.memory.fixture_snapshot = object()
        self.memory._representation_provider = SimpleNamespace(identity_export_count=2)
        self.result = {'complete_input_refs': dict(self.memory.pins), 'history_ref': {'path': hp, 'sha256': digest(history_raw)},
                       'history': history, 'proof_acceptance': False, 'full_port_complete': False}
        self.returned = (self.result, self.memory, {}, {}, {}, {}, {})
        self.seal(self.binding, self.buffers, self.returned)
    def test_reuse_exact_tuple_and_owner_without_extra_export(self):
        provider = self.memory._representation_provider
        self.assertIs(self.reuse(self.binding, self.buffers, self.returned), self.returned)
        self.assertIs(self.memory._representation_provider, provider)
        self.assertEqual(provider.identity_export_count, 2)
    def test_equal_tuple_copy_refuses(self):
        copied = tuple(list(self.returned)); self.assertIsNot(copied, self.returned)
        with self.assertRaisesRegex(ValueError, 'original sealed preparation tuple'):
            self.reuse(self.binding, self.buffers, copied)
    def test_equal_binding_or_buffer_map_copy_refuses(self):
        with self.assertRaisesRegex(ValueError, 'another binding or buffer map'):
            self.reuse(dict(self.binding), self.buffers, self.returned)
        with self.assertRaisesRegex(ValueError, 'another binding or buffer map'):
            self.reuse(self.binding, dict(self.buffers), self.returned)
    def test_changed_result_refuses(self):
        self.result['proof_acceptance'] = True
        with self.assertRaisesRegex(ValueError, 'preparation result changed'):
            self.reuse(self.binding, self.buffers, self.returned)
    def test_equal_bytes_replacement_in_both_maps_refuses(self):
        changed = bytes(bytearray(self.buffers['/fictional/base']))
        self.buffers['/fictional/base'] = changed; self.memory.buffers['/fictional/base'] = changed
        with self.assertRaisesRegex(ValueError, 'original sealed byte object changed'):
            self.reuse(self.binding, self.buffers, self.returned)
    def test_extra_physical_entry_after_prepare_refuses(self):
        self.memory.pins['/fictional/extra'] = 'a' * 64; self.memory.buffers['/fictional/extra'] = b'extra'
        with self.assertRaisesRegex(ValueError, 'complete prepared physical map changed'):
            self.reuse(self.binding, self.buffers, self.returned)
    def test_preparation_cannot_be_resealed(self):
        with self.assertRaisesRegex(ValueError, 'cannot be resealed'):
            self.seal(self.binding, self.buffers, self.returned)


if __name__ == '__main__': unittest.main()
