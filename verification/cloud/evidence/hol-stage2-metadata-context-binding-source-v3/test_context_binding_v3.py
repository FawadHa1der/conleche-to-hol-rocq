"""Pure metadata-context joins. No fixture is an actual provider/origin bundle."""
import ast
import copy
import hashlib
import json
from pathlib import Path
import unittest

HERE = Path(__file__).absolute().parent
OLD_PATH = HERE.parent / 'hol-stage2-std-exit-binding-source-v2' / 'hol_stage2_linux_binding_v2.py'
NEW_PATH = HERE / 'hol_stage2_linux_binding_v3.py'
OLD, NEW = OLD_PATH.read_text(), NEW_PATH.read_text()
NAMES = {'require', 'sha', 'digest', 'strict_json', 'fields', 'absolute', 'bind_metadata_context'}
tree = ast.parse(NEW)
nodes = [n for n in tree.body if isinstance(n, (ast.Import, ast.Assign)) or
         isinstance(n, ast.ImportFrom) and n.module in ('pathlib', 'datetime') or
         isinstance(n, ast.FunctionDef) and n.name in NAMES]
NS = {'__name__': '_pure_context_fixtures'}
exec(compile(ast.Module(body=nodes, type_ignores=[]), str(NEW_PATH), 'exec'), NS)
HELPER = '227d46337414f04982ba5eb38e7f4d4b7f1314c011284fa33151a14e19858ac6'


def fixture():
    definitions = [
        ('reader', '/sources/metadata_reader.py', 'source', 'source', 'a' * 64),
        ('review', '/sources/review.json', 'evidence', 'evidence', 'b' * 64),
        ('helper', '/sources/helper.ml', 'ml', 'source', HELPER),
        ('python', '/python/bin/python3', 'elf', 'native', 'c' * 64),
        ('runtime', '/toolchain/bin/ocamlrun', 'elf', 'toolchain', 'd' * 64),
        ('toplevel', '/toolchain/bin/ocaml', 'toolchain_file', 'toolchain', 'e' * 64),
        ('archive', '/toolchain/lib/ocaml/compiler-libs/ocamlcommon.cma', 'cma', 'toolchain', 'f' * 64)]
    artifacts = {'artifacts/' + name: {'path': path, 'kind': kind, 'origin': origin, 'sha256': pin}
                 for name, path, kind, origin, pin in definitions}
    auxiliary = {row['path']: {'kind': row['kind'], 'sha256': row['sha256']} for row in artifacts.values()}
    catalog = {'artifacts': {member: {'path': row['path'], 'kind': row['kind'], 'sha256': row['sha256']}
        for member, row in artifacts.items() if row['kind'] in ('cmi', 'cmo', 'cma', 'bytecode', 'elf')}}
    env = {'fixture': 'exact caller-supplied authenticated environment'}
    context = {'schema': 'hol_stage2_metadata_context_v2', 'reader_source_member': 'artifacts/reader',
        'reader_source_path': '/sources/metadata_reader.py', 'reader_source_sha256': 'a' * 64,
        'reader_review': {'path': '/sources/review.json', 'sha256': 'b' * 64},
        'auxiliary_inputs': auxiliary,
        'origins': {member: artifacts[member]['origin'] for member in catalog['artifacts']},
        'cwd': '/stage/build', 'stdlib': '/toolchain/lib/ocaml',
        'helper': {'runtime': '/toolchain/bin/ocamlrun', 'toplevel': '/toolchain/bin/ocaml',
            'archive': '/toolchain/lib/ocaml/compiler-libs/ocamlcommon.cma', 'source': '/sources/helper.ml',
            'include_directory': '/toolchain/lib/ocaml/compiler-libs', 'environment': env}}
    raw = json.dumps(context, sort_keys=True).encode()
    context_row = {'path': '/sources/metadata-context.json', 'kind': 'evidence', 'origin': 'evidence',
                   'sha256': hashlib.sha256(raw).hexdigest()}
    artifacts['artifacts/context'] = context_row
    bypath = {row['path']: (member, row) for member, row in artifacts.items()}
    initial = {row['path']: row['sha256'] for row in artifacts.values()}
    pins = {row['path']: row['sha256'] for row in artifacts.values() if row['kind'] in ('source', 'ml', 'evidence')}
    spec = {'initial_inputs': initial, 'source_pins': pins, 'metadata_source_review_member': 'artifacts/review',
            'cwd': '/stage/build'}
    snapshot = {'paths': {path: {'canonical_path': path, 'kind': 'regular'} for path in bypath},
                'trees': {root: {} for root in ['/stage/build', '/toolchain/lib/ocaml', '/toolchain/lib/ocaml/compiler-libs']}}
    parameters = {'prefix': '/toolchain', 'stdlib': '/toolchain/lib/ocaml', 'build': '/stage/build'}
    argv = ['/python/bin/python3', '-I', '-B', '/sources/metadata_reader.py', '--catalog', '/stage/catalog.json']
    review = {'reader_source_member': 'artifacts/reader', 'reader_source_sha256': 'a' * 64}
    args = [{'artifacts/context': raw}, spec, artifacts, bypath, snapshot, parameters, argv, review, catalog, env]
    return context, args


def update(context, args):
    raw = json.dumps(context, sort_keys=True).encode(); pin = hashlib.sha256(raw).hexdigest()
    args[0]['artifacts/context'] = raw
    args[2]['artifacts/context']['sha256'] = pin
    args[1]['initial_inputs']['/sources/metadata-context.json'] = pin
    args[1]['source_pins']['/sources/metadata-context.json'] = pin


class ContextTests(unittest.TestCase):
    def test_complete_join_has_no_acceptance_output(self):
        context, args = fixture(); self.assertEqual(NS['bind_metadata_context'](*args), context)
        self.assertNotIn('proof_acceptance', context)

    def test_missing_initial_context(self):
        _, args = fixture(); del args[1]['initial_inputs']['/sources/metadata-context.json']
        with self.assertRaises(ValueError): NS['bind_metadata_context'](*args)

    def test_missing_context_source_pin(self):
        _, args = fixture(); del args[1]['source_pins']['/sources/metadata-context.json']
        with self.assertRaises(ValueError): NS['bind_metadata_context'](*args)

    def test_context_alias_refuses(self):
        _, args = fixture(); args[4]['paths']['/sources/metadata-context.json']['kind'] = 'symlink'
        with self.assertRaises(ValueError): NS['bind_metadata_context'](*args)

    def test_unbound_or_late_helper_refuses(self):
        _, args = fixture(); del args[1]['initial_inputs']['/sources/helper.ml']
        with self.assertRaises(ValueError): NS['bind_metadata_context'](*args)

    def test_missing_helper_source_pin(self):
        _, args = fixture(); del args[1]['source_pins']['/sources/helper.ml']
        with self.assertRaises(ValueError): NS['bind_metadata_context'](*args)

    def test_origin_laundering_refuses(self):
        context, args = fixture(); context['origins']['artifacts/archive'] = 'accepted342'; update(context, args)
        with self.assertRaises(ValueError): NS['bind_metadata_context'](*args)

    def test_wrong_helper_toplevel_refuses(self):
        context, args = fixture(); context['helper']['toplevel'] = '/other/ocaml'; update(context, args)
        with self.assertRaises(ValueError): NS['bind_metadata_context'](*args)

    def test_wrong_helper_archive_refuses(self):
        context, args = fixture(); context['helper']['archive'] = '/other/ocamlcommon.cma'; update(context, args)
        with self.assertRaises(ValueError): NS['bind_metadata_context'](*args)

    def test_changed_auxiliary_hash_refuses(self):
        context, args = fixture(); context['auxiliary_inputs']['/sources/helper.ml']['sha256'] = '0' * 64; update(context, args)
        with self.assertRaises(ValueError): NS['bind_metadata_context'](*args)

    def test_review_substitution_refuses(self):
        context, args = fixture(); context['reader_review']['path'] = '/other/review'; update(context, args)
        with self.assertRaises(ValueError): NS['bind_metadata_context'](*args)

    def test_helper_environment_drift_refuses(self):
        context, args = fixture(); context['helper']['environment'] = {}; update(context, args)
        with self.assertRaises(ValueError): NS['bind_metadata_context'](*args)

    def test_missing_complete_search_root_refuses(self):
        _, args = fixture(); del args[4]['trees']['/toolchain/lib/ocaml/compiler-libs']
        with self.assertRaises(ValueError): NS['bind_metadata_context'](*args)

    def test_uninspected_admitted_interface_refuses(self):
        _, args = fixture(); args[4]['trees']['/toolchain/lib/ocaml/compiler-libs']['hidden.cmi'] = {'kind': 'regular'}
        with self.assertRaises(ValueError): NS['bind_metadata_context'](*args)

    def test_context_self_hash_refuses(self):
        context, args = fixture(); context['auxiliary_inputs']['/sources/metadata-context.json'] = {'kind': 'evidence', 'sha256': '0' * 64}; update(context, args)
        with self.assertRaises(ValueError): NS['bind_metadata_context'](*args)


class ConservationTests(unittest.TestCase):
    def test_reviewed_v2_unchanged(self):
        self.assertEqual(hashlib.sha256(OLD.encode()).hexdigest(), '7fbbfd129e9414807b43505273c55d300b681a18599e5bab7497244046020eb3')

    def test_all_existing_functions_conserved_except_one_context_call(self):
        old = {n.name: n for n in ast.parse(OLD).body if isinstance(n, ast.FunctionDef)}
        new = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
        self.assertEqual(set(new) - set(old), {'bind_metadata_context'})
        entry = copy.deepcopy(new['validate_binding_bundle'])
        removed = [n for n in entry.body if isinstance(n, ast.Expr) and isinstance(n.value, ast.Call) and
                   isinstance(n.value.func, ast.Name) and n.value.func.id == 'bind_metadata_context']
        self.assertEqual(len(removed), 1)
        entry.body.remove(removed[0]); new['validate_binding_bundle'] = entry
        for name in old:
            self.assertEqual(ast.dump(old[name]), ast.dump(new[name]), name)

    def test_runtime_consumer_only_selects_successor_binder(self):
        old = (HERE.parent / 'hol-stage2-std-exit-binding-source-v2' / 'hol_stage2_linux_receipt_v2.py').read_text()
        new = (HERE / 'hol_stage2_linux_receipt_v3.py').read_text()
        self.assertEqual(new, old.replace('from hol_stage2_linux_binding_v2 import validate_binding_bundle',
                                         'from hol_stage2_linux_binding_v3 import validate_binding_bundle'))


if __name__ == '__main__':
    unittest.main(verbosity=2)
