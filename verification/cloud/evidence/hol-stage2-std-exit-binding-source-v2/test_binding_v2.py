"""Pure source checks; all provider examples are fictional, never actual evidence."""
import ast
import copy
import hashlib
import json
from pathlib import Path
import unittest

HERE = Path(__file__).absolute().parent
CLOUD = HERE.parent.parent
OLD = (CLOUD / 'hol_stage2_linux_binding_v1.py').read_text()
NEW = (HERE / 'hol_stage2_linux_binding_v2.py').read_text()
CONTRACT = json.loads((HERE.parent / 'hol-dynamic-stage2-linux-source-design-v1' / 'exact-audit-contract.json').read_text())
SELECT = {'require', 'sha', 'digest', 'canonical', 'mapping_sha', 'strict_json', 'fields',
          'same_json', 'natural', 'absolute', 'member_name', 'provider_relation', 'bind_linkage',
          'canonical_runner_inputs'}


def namespace(source):
    nodes = [n for n in ast.parse(source).body if isinstance(n, (ast.Import, ast.Assign)) or
             isinstance(n, ast.ImportFrom) and n.module in ('pathlib', 'datetime') or
             isinstance(n, ast.FunctionDef) and n.name in SELECT]
    result = {'__name__': '_pure_binder_fixtures'}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), '<selected-source>', 'exec'), result)
    return result


V1, V2 = namespace(OLD), namespace(NEW)
BOOTSTRAP = V2['BOOTSTRAP']
STD_EXIT = V2['STANDARD_EPILOGUE']


def fixture():
    baseline = ['Stdlib', 'Dynlink', 'Hol_core', BOOTSTRAP, STD_EXIT]
    loads = CONTRACT['exact_load_order']
    artifacts, rows, containers = {}, [], {}
    for i, name in enumerate(baseline + loads):
        origin = 'fresh36' if name in [BOOTSTRAP, *loads] else 'accepted342' if name == 'Hol_core' else 'toolchain'
        kind = 'cma' if name in ('Stdlib', 'Dynlink') else 'cmo'
        cmi, code = 'artifacts/' + name + '.cmi', 'artifacts/' + name + '.' + kind
        codepath = '/toolchain/lib/ocaml/' + name.lower() + '.' + kind
        if name == BOOTSTRAP: codepath = '/build/' + name.lower() + '.cmo'
        if name == 'Hol_core': codepath = '/prior/hol_core.cmo'
        artifacts[cmi] = {'path': '/interfaces/' + name.lower() + '.cmi', 'kind': 'cmi', 'origin': origin}
        artifacts[code] = {'path': codepath, 'kind': kind, 'origin': origin}
        containers[code] = [name]
        imports = {name: '%032x' % i}
        global_reads = ['Hol_core'] if name in loads else ['Stdlib'] if name != 'Stdlib' else []
        rows.append({'unit': name, 'cmi_member': cmi, 'code_member': code, 'self_crc': imports[name],
            'interface_imports': imports, 'required_initializers': [], 'global_reads': global_reads,
            'provided_globals': [name], 'primitives': [], 'origin': origin})
    # The fixture has a separate explicit unix/zarith container so full link
    # segments can be checked without conflating real units or native files.
    for name in ('Unix', 'Zarith'):
        i = len(rows); cmi, code = 'artifacts/' + name + '.cmi', 'artifacts/' + name + '.cma'
        artifacts[cmi] = {'path': '/interfaces/' + name.lower() + '.cmi', 'kind': 'cmi', 'origin': 'toolchain'}
        artifacts[code] = {'path': '/toolchain/lib/ocaml/' + name.lower() + '.cma', 'kind': 'cma', 'origin': 'toolchain'}
        containers[code] = [name]
        rows.append({'unit': name, 'cmi_member': cmi, 'code_member': code, 'self_crc': '%032x' % i,
            'interface_imports': {name: '%032x' % i}, 'required_initializers': [], 'global_reads': ['Stdlib'],
            'provided_globals': [name], 'primitives': [], 'origin': 'toolchain'})
    baseline[1:1] = ['Unix', 'Zarith']
    artifacts['artifacts/baseline.byte'] = {'path': '/build/stage2-baseline.byte', 'kind': 'bytecode', 'origin': 'fresh36'}
    explicit = ['artifacts/Unix.cma', 'artifacts/Zarith.cma', 'artifacts/Dynlink.cma',
                'artifacts/Hol_core.cmo', 'artifacts/' + BOOTSTRAP + '.cmo']
    arguments = ['unix.cma', 'zarith.cma', '/toolchain/lib/ocaml/dynlink.cma',
                 '/prior/hol_core.cmo', '/build/' + BOOTSTRAP.lower() + '.cmo']
    implicit = ['artifacts/Stdlib.cma', 'artifacts/Std_exit.cmo']
    metadata = {'schema': 'hol_stage2_complete_ocaml_provider_metadata_v1', 'units': rows,
        'baseline_registry': sorted(baseline), 'baseline_initializer_order': baseline,
        'primitive_exports': {}, 'metadata_source_review_sha256': 'a' * 64, 'code_containers': containers,
        'linkage': {'bytecode_member': 'artifacts/baseline.byte', 'explicit_arguments': arguments,
            'implicit_standard_inputs': implicit,
            'segments': [{'code_member': m, 'units': containers[m]} for m in [implicit[0], *explicit, implicit[1]]]}}
    command = ['/usr/bin/env', '-i', '/toolchain/bin/ocamlc', *arguments, '-o', 'stage2-baseline.byte']
    members = {'/toolchain/lib/ocaml': {'unix.cma': {}, 'zarith.cma': {}}}
    return metadata, artifacts, baseline, loads, command, members


def provider(ns, f):
    metadata, artifacts, baseline, loads, *_ = f
    return ns['provider_relation'](metadata, artifacts, baseline, loads, ['Hol_core'])


def linkage(ns, f):
    metadata, artifacts, baseline, loads, command, members = f
    return ns['bind_linkage'](metadata, artifacts, command, '/build/stage2-baseline.byte', baseline,
                              ['/toolchain/lib/ocaml'], members, '/toolchain/lib/ocaml')


class BindingTests(unittest.TestCase):
    def test_original_refuses_complete_normal_link(self):
        with self.assertRaises(ValueError): provider(V1, fixture())

    def test_successor_accepts_full_link_with_fictional_bytes_only(self):
        f = fixture(); provider(V2, f); linkage(V2, f)

    def test_omitted_standard_tail(self):
        f = fixture(); f[2].pop()
        with self.assertRaises(ValueError): provider(V2, f)

    def test_std_exit_before_bootstrap(self):
        f = fixture(); f[2][-2:] = list(reversed(f[2][-2:]))
        with self.assertRaises(ValueError): provider(V2, f)

    def test_duplicate_epilogue(self):
        f = fixture(); f[2].append(STD_EXIT)
        with self.assertRaises(ValueError): provider(V2, f)

    def test_source_origin_cannot_masquerade_as_epilogue(self):
        f = fixture(); row = next(r for r in f[0]['units'] if r['unit'] == STD_EXIT); row['origin'] = 'accepted342'
        f[1][row['cmi_member']]['origin'] = 'accepted342'; f[1][row['code_member']]['origin'] = 'accepted342'
        with self.assertRaises(ValueError): provider(V2, f)

    def test_dynamic_reads_paused_bootstrap_or_unrun_std_exit(self):
        for forbidden in (BOOTSTRAP, STD_EXIT):
            for field in ('global_reads', 'required_initializers'):
                f = fixture(); row = next(r for r in f[0]['units'] if r['unit'] == f[3][0]); row[field] = [forbidden]
                with self.subTest(unit=forbidden, field=field), self.assertRaises(ValueError): provider(V2, f)

    def test_missing_import_provider_is_still_refused(self):
        f = fixture(); f[0]['units'][0]['interface_imports']['Absent'] = 'b' * 32
        with self.assertRaises(ValueError): provider(V2, f)

    def test_crc_mismatch_is_still_refused(self):
        f = fixture(); f[0]['units'][0]['interface_imports']['Dynlink'] = 'b' * 32
        with self.assertRaises(ValueError): provider(V2, f)

    def test_missing_cmi_metadata_is_still_refused(self):
        f = fixture(); f[0]['units'].pop()
        with self.assertRaises(ValueError): provider(V2, f)

    def test_global_order_is_still_refused(self):
        f = fixture(); f[0]['units'][0]['global_reads'] = ['Hol_core']
        with self.assertRaises(ValueError): provider(V2, f)

    def test_link_segments_cannot_omit_epilogue(self):
        f = fixture(); f[0]['linkage']['segments'].pop()
        with self.assertRaises(ValueError): linkage(V2, f)

    def test_link_segments_cannot_move_epilogue(self):
        f = fixture(); segs = f[0]['linkage']['segments']; segs.insert(1, segs.pop())
        with self.assertRaises(ValueError): linkage(V2, f)

    def test_wrong_standard_path(self):
        f = fixture(); f[1]['artifacts/Std_exit.cmo']['path'] = '/toolchain/lib/ocaml/fake.cmo'
        with self.assertRaises(ValueError): linkage(V2, f)

    def test_wrong_standard_unit(self):
        f = fixture(); f[0]['code_containers']['artifacts/Std_exit.cmo'] = ['Wrong']
        with self.assertRaises(ValueError): linkage(V2, f)

    def test_missing_standard_input(self):
        f = fixture(); f[0]['linkage']['implicit_standard_inputs'].pop()
        with self.assertRaises(ValueError): linkage(V2, f)

    def test_changed_link_mode(self):
        f = fixture(); f[4].insert(2, '-nopervasives')
        with self.assertRaises(ValueError): linkage(V2, f)


class CanonicalInputTests(unittest.TestCase):
    def example(self):
        return ({'/tool/bin/ocamlc': 'a' * 64, '/tool/bin/ocamlc.opt': 'a' * 64},
                {'/tool/bin/ocamlc': {'kind': 'symlink', 'canonical_path': '/tool/bin/ocamlc.opt'},
                 '/tool/bin/ocamlc.opt': {'kind': 'regular', 'canonical_path': '/tool/bin/ocamlc.opt'}})

    def test_exact_projection_preserves_alias_inputs(self):
        inputs, paths = self.example(); before = copy.deepcopy((inputs, paths))
        self.assertEqual(V2['canonical_runner_inputs'](inputs, paths), {'/tool/bin/ocamlc.opt': 'a' * 64})
        self.assertEqual((inputs, paths), before)

    def test_missing_canonical_target_is_refused(self):
        inputs, paths = self.example(); del inputs['/tool/bin/ocamlc.opt']
        with self.assertRaises(ValueError): V2['canonical_runner_inputs'](inputs, paths)

    def test_conflicting_alias_hash_is_refused(self):
        inputs, paths = self.example(); inputs['/tool/bin/ocamlc'] = 'b' * 64
        with self.assertRaises(ValueError): V2['canonical_runner_inputs'](inputs, paths)

    def test_directory_input_is_refused(self):
        inputs, paths = self.example(); paths['/tool/bin/ocamlc']['kind'] = 'directory'
        with self.assertRaises(ValueError): V2['canonical_runner_inputs'](inputs, paths)

    def test_noncanonical_target_is_refused(self):
        inputs, paths = self.example(); paths['/tool/bin/ocamlc.opt']['canonical_path'] = '/other'
        with self.assertRaises(ValueError): V2['canonical_runner_inputs'](inputs, paths)


class ConservationTests(unittest.TestCase):
    def test_original_binder_unchanged(self):
        self.assertEqual(hashlib.sha256(OLD.encode()).hexdigest(),
                         'cbc7ef95bd771b174517d5e3567f16745d09ffbfc9711991dc2d4bf95a1c5131')

    def test_all_other_functions_ast_identical(self):
        old = {n.name: n for n in ast.parse(OLD).body if isinstance(n, ast.FunctionDef)}
        new = {n.name: n for n in ast.parse(NEW).body if isinstance(n, ast.FunctionDef)}
        self.assertEqual(set(new) - set(old), {'canonical_runner_inputs'})
        changed = {'pure_job_receipt', 'provider_relation', 'bind_linkage', 'validate_binding_bundle'}
        for name in set(old) - changed:
            self.assertEqual(ast.dump(old[name]), ast.dump(new[name]), name)

    def test_binding_entry_only_supplies_complete_path_map(self):
        old = next(n for n in ast.parse(OLD).body if isinstance(n, ast.FunctionDef) and n.name == 'validate_binding_bundle')
        new = next(n for n in ast.parse(NEW).body if isinstance(n, ast.FunctionDef) and n.name == 'validate_binding_bundle')
        count = 0
        for node in ast.walk(new):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == 'pure_job_receipt':
                self.assertEqual(ast.unparse(node.args[-1]), "snapshot['paths']")
                node.args.pop(); count += 1
        self.assertEqual(count, 3)
        self.assertEqual(ast.dump(old), ast.dump(new))

    def test_consumer_only_changes_binder_import(self):
        old = (CLOUD / 'hol_stage2_linux_receipt_v1.py').read_text()
        new = (HERE / 'hol_stage2_linux_receipt_v2.py').read_text()
        self.assertEqual(new, old.replace('from hol_stage2_linux_binding_v1 import validate_binding_bundle',
                                         'from hol_stage2_linux_binding_v2 import validate_binding_bundle'))

    def test_clock_contract_and_all_acceptance_boundaries_unchanged(self):
        self.assertEqual(V1['RUNNER_SHA'], V2['RUNNER_SHA'])
        self.assertEqual(V1['ROOT_SHA'], V2['ROOT_SHA'])
        self.assertEqual(V1['AUDITOR_SHA'], V2['AUDITOR_SHA'])
        self.assertEqual(V1['CONTROL_PINS'], V2['CONTROL_PINS'])


if __name__ == '__main__':
    unittest.main(verbosity=2)
