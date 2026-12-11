"""Independent pure predicates only; all fixture rows are fictional.

No production module, compiler, payload, runtime, process or observer is invoked.
"""
import ast
import copy
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import re
import unittest

HERE = Path(__file__).absolute().parent
NEW = HERE.parent / 'hol_stage2_linux_binding_v3.py'
OLD = HERE.parent.parent / 'hol-stage2-std-exit-binding-source-v2' / 'hol_stage2_linux_binding_v2.py'
READER = HERE.parent.parent / 'hol-stage2-metadata-reader-source-v2' / 'review-snapshot-v2' / 'metadata_reader_v2.py'
HELPER = HERE.parent.parent / 'hol-stage2-metadata-reader-source-v2' / 'review-snapshot-v2' / 'ocaml_cmi_decoder_v2.ml'
HELPER_PIN = '227d46337414f04982ba5eb38e7f4d4b7f1314c011284fa33151a14e19858ac6'
SOURCE_PIN = '683c90c04d50e564ed7b0855d470ee28ed6993f763eab45bb251ba8fa1ede1f2'
TREE = ast.parse(NEW.read_text())
NAMES = {'require', 'sha', 'digest', 'strict_json', 'fields', 'absolute', 'bind_metadata_context'}
NS = dict(hashlib=hashlib, json=json, math=math, re=re, PurePosixPath=PurePosixPath)
exec(compile(ast.Module(body=[n for n in TREE.body if isinstance(n, ast.FunctionDef) and n.name in NAMES],
                        type_ignores=[]), str(NEW), 'exec'), NS)


def fictional():
    rows = [
        ('reader', '/src/reader.py', 'source', 'source', '1'),
        ('review', '/src/review.json', 'evidence', 'evidence', '2'),
        ('helper', '/src/helper.ml', 'ml', 'source', None),
        ('python', '/python3', 'elf', 'native', '3'),
        ('runtime', '/ocaml/bin/ocamlrun', 'elf', 'toolchain', '4'),
        ('toplevel', '/ocaml/bin/ocaml', 'toolchain_file', 'toolchain', '5'),
        ('archive', '/ocaml/lib/ocaml/compiler-libs/ocamlcommon.cma', 'cma', 'toolchain', '6'),
        ('interface', '/ocaml/lib/ocaml/compiler-libs/cmi_format.cmi', 'cmi', 'toolchain', '7')]
    artifacts = {'artifacts/' + member: dict(path=path, kind=kind, origin=origin,
                 sha256=HELPER_PIN if pin is None else pin * 64) for member, path, kind, origin, pin in rows}
    auxiliary = {row['path']: {key: row[key] for key in ('sha256', 'kind')} for row in artifacts.values()}
    catalog = {'artifacts': {member: {key: row[key] for key in ('path', 'kind', 'sha256')}
               for member, row in artifacts.items() if row['kind'] in ('elf', 'cmi', 'cmo', 'cma', 'bytecode')}}
    environment = {'fixture': 'already-authenticated exact environment'}
    context = dict(schema='hol_stage2_metadata_context_v2', reader_source_member='artifacts/reader',
        reader_source_path='/src/reader.py', reader_source_sha256='1' * 64,
        reader_review={'path': '/src/review.json', 'sha256': '2' * 64}, auxiliary_inputs=auxiliary,
        origins={member: artifacts[member]['origin'] for member in catalog['artifacts']},
        cwd='/build', stdlib='/ocaml/lib/ocaml', helper=dict(runtime='/ocaml/bin/ocamlrun',
        toplevel='/ocaml/bin/ocaml', archive='/ocaml/lib/ocaml/compiler-libs/ocamlcommon.cma',
        source='/src/helper.ml', include_directory='/ocaml/lib/ocaml/compiler-libs', environment=environment))
    artifacts['artifacts/context'] = dict(path='/src/metadata-context.json', kind='evidence', origin='evidence', sha256='0' * 64)
    spec = dict(initial_inputs={row['path']: row['sha256'] for row in artifacts.values()},
        source_pins={row['path']: row['sha256'] for row in artifacts.values() if row['kind'] in ('source', 'evidence', 'ml')},
        metadata_source_review_member='artifacts/review', cwd='/build')
    bypath = {row['path']: (member, row) for member, row in artifacts.items()}
    snapshot = dict(paths={path: dict(kind='regular', canonical_path=path) for path in bypath},
        trees={'/build': {}, '/ocaml/lib/ocaml': {}, '/ocaml/lib/ocaml/compiler-libs': {'cmi_format.cmi': {'kind': 'regular'}}})
    parameters = dict(prefix='/ocaml', stdlib='/ocaml/lib/ocaml', build='/build')
    argv = ['/python3', '-I', '-B', '/src/reader.py', '--catalog', '/build/catalog.json']
    review = dict(reader_source_member='artifacts/reader', reader_source_sha256='1' * 64)
    args = [{}, spec, artifacts, bypath, snapshot, parameters, argv, review, catalog, environment]
    encode(context, args)
    return context, args


def encode(context, args):
    raw = json.dumps(context, sort_keys=True).encode()
    pin = hashlib.sha256(raw).hexdigest()
    args[0]['artifacts/context'] = raw
    args[2]['artifacts/context']['sha256'] = pin
    for key in ('initial_inputs', 'source_pins'):
        args[1][key]['/src/metadata-context.json'] = pin


class Joins(unittest.TestCase):
    def refusal(self, mutate):
        context, args = fictional()
        mutate(context, args)
        encode(context, args)
        with self.assertRaises((ValueError, KeyError)):
            NS['bind_metadata_context'](*args)

    def test_complete_pure_join_returns_context_without_acceptance(self):
        context, args = fictional()
        self.assertEqual(NS['bind_metadata_context'](*args), context)
        self.assertNotIn('proof_acceptance', context)

    def test_unknown_context_field_refuses(self):
        self.refusal(lambda c, a: c.update(activation_authorized=True))

    def test_reader_member_substitution_refuses(self):
        self.refusal(lambda c, a: c.update(reader_source_member='artifacts/helper'))

    def test_reader_hash_substitution_refuses(self):
        self.refusal(lambda c, a: c.update(reader_source_sha256='a' * 64))

    def test_review_hash_substitution_refuses(self):
        self.refusal(lambda c, a: c['reader_review'].update(sha256='a' * 64))

    def test_missing_native_catalog_origin_refuses(self):
        self.refusal(lambda c, a: c['origins'].pop('artifacts/runtime'))

    def test_extra_origin_refuses(self):
        self.refusal(lambda c, a: c['origins'].update({'artifacts/invented': 'source'}))

    def test_auxiliary_unknown_artifact_refuses(self):
        self.refusal(lambda c, a: c['auxiliary_inputs'].update({'/unbound': {'sha256': '0' * 64, 'kind': 'source'}}))

    def test_auxiliary_late_runtime_refuses(self):
        self.refusal(lambda c, a: a[1]['initial_inputs'].pop('/ocaml/bin/ocamlrun'))

    def test_auxiliary_kind_laundering_refuses(self):
        self.refusal(lambda c, a: c['auxiliary_inputs']['/src/helper.ml'].update(kind='toolchain_file'))

    def test_preseeded_catalog_in_auxiliary_refuses(self):
        def mutate(c, a):
            row = dict(path='/build/catalog.json', kind='evidence', sha256='a' * 64, origin='evidence')
            a[2]['artifacts/catalog'] = row
            a[3][row['path']] = ('artifacts/catalog', row)
            a[1]['initial_inputs'][row['path']] = row['sha256']
            a[1]['source_pins'][row['path']] = row['sha256']
            c['auxiliary_inputs'][row['path']] = {key: row[key] for key in ('sha256', 'kind')}
        self.refusal(mutate)

    def test_missing_source_auxiliary_refuses(self):
        self.refusal(lambda c, a: c['auxiliary_inputs'].pop('/src/reader.py'))

    def test_missing_interpreter_auxiliary_refuses(self):
        self.refusal(lambda c, a: c['auxiliary_inputs'].pop('/python3'))

    def test_wrong_selected_runtime_origin_refuses(self):
        def mutate(c, a):
            a[2]['artifacts/runtime']['origin'] = 'native'
            c['origins']['artifacts/runtime'] = 'native'
        self.refusal(mutate)

    def test_toplevel_reclassified_as_fresh_baseline_refuses(self):
        def mutate(c, a):
            a[2]['artifacts/toplevel']['kind'] = 'bytecode'
            c['auxiliary_inputs']['/ocaml/bin/ocaml']['kind'] = 'bytecode'
        self.refusal(mutate)

    def test_helper_pin_substitution_even_with_matching_artifact_refuses(self):
        def mutate(c, a):
            a[2]['artifacts/helper']['sha256'] = 'a' * 64
            a[1]['initial_inputs']['/src/helper.ml'] = 'a' * 64
            a[1]['source_pins']['/src/helper.ml'] = 'a' * 64
            c['auxiliary_inputs']['/src/helper.ml']['sha256'] = 'a' * 64
        self.refusal(mutate)

    def test_helper_ancestor_alias_refuses(self):
        self.refusal(lambda c, a: a[4]['paths']['/src/helper.ml'].update(canonical_path='/canonical/helper.ml'))

    def test_context_ancestor_alias_refuses(self):
        self.refusal(lambda c, a: a[4]['paths']['/src/metadata-context.json'].update(canonical_path='/canonical/metadata-context.json'))

    def test_changed_include_directory_refuses(self):
        self.refusal(lambda c, a: c['helper'].update(include_directory='/different/compiler-libs'))

    def test_missing_stdlib_membership_refuses(self):
        self.refusal(lambda c, a: a[4]['trees'].pop('/ocaml/lib/ocaml'))

    def test_unbound_immediate_helper_archive_refuses(self):
        self.refusal(lambda c, a: a[4]['trees']['/ocaml/lib/ocaml/compiler-libs'].update({'surprise.cma': {'kind': 'regular'}}))

    def test_cmi_hidden_as_unparsed_toolchain_file_refuses(self):
        def mutate(c, a):
            a[2]['artifacts/interface']['kind'] = 'toolchain_file'
            c['auxiliary_inputs']['/ocaml/lib/ocaml/compiler-libs/cmi_format.cmi']['kind'] = 'toolchain_file'
        self.refusal(mutate)


class Conservation(unittest.TestCase):
    def test_reviewed_exact_sources(self):
        self.assertEqual(hashlib.sha256(NEW.read_bytes()).hexdigest(), SOURCE_PIN)
        self.assertEqual(hashlib.sha256(OLD.read_bytes()).hexdigest(), '7fbbfd129e9414807b43505273c55d300b681a18599e5bab7497244046020eb3')
        self.assertEqual(hashlib.sha256(READER.read_bytes()).hexdigest(), 'bf6ce200691fc06b776443f1af3e4d2bb576dba86e7ccd04b8b5942a23da2c93')
        self.assertEqual(hashlib.sha256(HELPER.read_bytes()).hexdigest(), HELPER_PIN)

    def test_all_prior_top_level_ast_except_one_call_is_identical(self):
        old = ast.parse(OLD.read_text())
        new = copy.deepcopy(TREE)
        additions = [n for n in new.body if isinstance(n, ast.FunctionDef) and n.name == 'bind_metadata_context']
        self.assertEqual(len(additions), 1)
        new.body.remove(additions[0])
        entry = next(n for n in new.body if isinstance(n, ast.FunctionDef) and n.name == 'validate_binding_bundle')
        calls = [n for n in entry.body if isinstance(n, ast.Expr) and isinstance(n.value, ast.Call)
                 and isinstance(n.value.func, ast.Name) and n.value.func.id == 'bind_metadata_context']
        self.assertEqual(len(calls), 1)
        index = entry.body.index(calls[0])
        self.assertIsInstance(entry.body[index + 1], ast.Assign)
        self.assertIn('growing', ast.unparse(entry.body[index + 1]))
        entry.body.remove(calls[0])
        self.assertEqual(ast.dump(new), ast.dump(old))

    def test_consumer_only_changes_direct_binder_import(self):
        old = (OLD.parent / 'hol_stage2_linux_receipt_v2.py').read_text()
        new = (NEW.parent / 'hol_stage2_linux_receipt_v3.py').read_text()
        self.assertEqual(new, old.replace('from hol_stage2_linux_binding_v2 import validate_binding_bundle',
                                         'from hol_stage2_linux_binding_v3 import validate_binding_bundle'))

    def test_complete_context_fields_match_reader(self):
        reader = ast.parse(READER.read_text())
        function = next(n for n in reader.body if isinstance(n, ast.FunctionDef) and n.name == '_context')
        reader_fields = next(n for n in ast.walk(function) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
                             and n.func.id == 'json_fields' and isinstance(n.args[0], ast.Call))
        binder = next(n for n in TREE.body if isinstance(n, ast.FunctionDef) and n.name == 'bind_metadata_context')
        binder_fields = next(n for n in ast.walk(binder) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
                             and n.func.id == 'fields' and isinstance(n.args[0], ast.Name) and n.args[0].id == 'context')
        self.assertEqual(ast.literal_eval(reader_fields.args[1]), ast.literal_eval(binder_fields.args[1]))

    def test_bound_context_predicate_has_no_io_or_process_calls(self):
        function = next(n for n in TREE.body if isinstance(n, ast.FunctionDef) and n.name == 'bind_metadata_context')
        names = {n.func.id for n in ast.walk(function) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)}
        self.assertEqual(names, {'str', 'PurePosixPath', 'require', 'strict_json', 'fields', 'type', 'absolute', 'digest', 'set'})


if __name__ == '__main__':
    unittest.main(verbosity=2)
