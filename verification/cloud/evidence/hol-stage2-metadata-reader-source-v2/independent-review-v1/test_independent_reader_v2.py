"""Independent source/synthetic checks; no actual child or native payload reads."""
import ast
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import struct
import unittest

HERE = Path(__file__).absolute().parent
SNAPSHOT = HERE.parent / 'review-snapshot-v2'
spec = importlib.util.spec_from_file_location('independent_ingress_fixtures', SNAPSHOT / 'test_ingress_v2.py')
f = importlib.util.module_from_spec(spec)
spec.loader.exec_module(f)
m = f.m


def repin_context(fs, context):
    fs.change('/fixture/inputs/metadata-context.json', m.canonical_json(context))


def repin_review(fs, context, review):
    raw = m.canonical_json(review)
    pin = hashlib.sha256(raw).hexdigest()
    path = context['reader_review']['path']
    context['reader_review']['sha256'] = context['auxiliary_inputs'][path]['sha256'] = pin
    fs.change(path, raw)
    repin_context(fs, context)


def response_rows():
    a, _ = f.f.cmi('Alpha')
    b, _ = f.f.cmi('Beta')
    chunks, expected = m.prepare_cmi_stream({'artifacts/a': a, 'artifacts/b': b})
    result = f.fake_child([], {}, '', chunks)
    return json.loads(result['stdout']), expected


class IndependentSourceTests(unittest.TestCase):
    def test_exact_reader_snapshot(self):
        self.assertEqual(hashlib.sha256((SNAPSHOT / 'metadata_reader_v2.py').read_bytes()).hexdigest(),
            'bf6ce200691fc06b776443f1af3e4d2bb576dba86e7ccd04b8b5942a23da2c93')

    def test_exact_helper_source(self):
        self.assertEqual(hashlib.sha256((SNAPSHOT / 'ocaml_cmi_decoder_v2.ml').read_bytes()).hexdigest(),
            '227d46337414f04982ba5eb38e7f4d4b7f1314c011284fa33151a14e19858ac6')

    def test_cleared_anchored_capture_conserved(self):
        cloud = HERE.parents[2]
        old = (cloud / 'hol_stage2_artifact_observer_cli_v1.py').read_bytes()
        self.assertEqual(hashlib.sha256(old).hexdigest(),
            '59f45d85893f1a9ab38194224b92a840b089b331eefcd231954a16df6eeaeb8c')
        def selected(raw):
            return {n.name: ast.dump(n, include_attributes=False) for n in ast.parse(raw).body
                    if isinstance(n, (ast.ClassDef, ast.FunctionDef))}
        before = selected(old)
        after = selected((SNAPSHOT / 'metadata_reader_v2.py').read_bytes())
        for name in ('_Capture', '_OS', 'path_text', 'stat_record', 'strict_json'):
            self.assertEqual(before[name], after[name], name)

    def test_helper_bounds_before_marshal_and_no_payload_path_open(self):
        source = (SNAPSHOT / 'ocaml_cmi_decoder_v2.ml').read_text()
        self.assertLess(source.index('let p3, e3'), source.index('Marshal.from_string'))
        self.assertLess(source.index('total CMI allocation/trailing bound'), source.index('Marshal.from_string'))
        self.assertNotIn('open_in', source)
        self.assertIn('Sys.ocaml_version = "5.4.1"', source)
        self.assertIn('Gc.full_major ()', source)

    def test_isolated_cli_and_original_outer_policy(self):
        self.assertEqual(m.HELPER_SECONDS, 20)
        self.assertEqual(m.MAX_HELPER_STDOUT, 8 * 2**20)
        self.assertEqual(m.MAX_HELPER_STDERR, 2**20)
        source = (SNAPSHOT / 'metadata_reader_v2.py').read_text()
        self.assertIn('start_new_session=False', source)
        self.assertNotIn('os.killpg', source)
        self.assertNotIn('resource.setrlimit', source)


class IndependentRawJoinTests(unittest.TestCase):
    def test_reverse_helper_order_refuses(self):
        doc, expected = response_rows(); doc['rows'].reverse()
        with self.assertRaisesRegex(ValueError, 'changed input order'):
            m.join_cmi_stdout(m.canonical_json(doc), expected)

    def test_self_crc_mismatch_refuses(self):
        doc, expected = response_rows(); doc['rows'][0]['self_crc'] = '0' * 32
        with self.assertRaisesRegex(ValueError, 'exact raw CMI bytes'):
            m.join_cmi_stdout(m.canonical_json(doc), expected)

    def test_boolean_raw_length_refuses(self):
        doc, expected = response_rows(); doc['rows'][0]['raw_bytes'] = True
        with self.assertRaises(ValueError): m.join_cmi_stdout(m.canonical_json(doc), expected)

    def test_missing_self_import_refuses(self):
        doc, expected = response_rows(); doc['rows'][0]['interface_imports'] = []
        with self.assertRaisesRegex(ValueError, 'self import differs'):
            m.join_cmi_stdout(m.canonical_json(doc), expected)

    def test_duplicate_import_refuses(self):
        doc, expected = response_rows()
        doc['rows'][0]['interface_imports'] *= 2
        with self.assertRaisesRegex(ValueError, 'duplicate/invalid'):
            m.join_cmi_stdout(m.canonical_json(doc), expected)

    def test_three_individually_bounded_heaps_need_aggregate_bound(self):
        raw, _ = f.f.cmi('Alpha'); value = bytearray(raw); cursor = 12
        for _ in range(3):
            length = int.from_bytes(value[cursor + 4:cursor + 8], 'big')
            value[cursor + 16:cursor + 20] = (m.MAX_EXPANDED // 16).to_bytes(4, 'big')
            cursor += 20 + length
        with self.assertRaisesRegex(ValueError, 'complete CMI frame/allocation'):
            m.cmi_bound(bytes(value))

    def test_compressed_allocation_header_checked_without_decode(self):
        # Header declarations only; synthetic x is not a claimed Zstd payload.
        header = bytes.fromhex('8495a6bd') + bytes([10, 1, 1, 0, 0, 0]) + b'x'
        self.assertEqual(m.marshal_frame_bound(header, 0), (11, 1, 0, 0))
        with self.assertRaises(ValueError): m.marshal_frame_bound(header[:-1], 0)


class IndependentIngressTests(unittest.TestCase):
    def test_review_command_substitution_refuses_before_child(self):
        fs, argv, python, context, catalog, review = f.fixture()
        review['reader_command'][2] = '-E'; repin_review(fs, context, review)
        with self.assertRaisesRegex(ValueError, 'exact source-only'):
            m._metadata_with_ops(argv, python, fs, lambda *a: self.fail('must not call child'))
        self.assertFalse(fs.descriptors)

    def test_review_acceptance_flag_refuses_before_child(self):
        fs, argv, python, context, catalog, review = f.fixture()
        review['proof_acceptance'] = True; repin_review(fs, context, review)
        with self.assertRaises(ValueError):
            m._metadata_with_ops(argv, python, fs, lambda *a: self.fail('must not call child'))

    def test_extra_helper_search_ml_refuses_before_child(self):
        fs, argv, python, context, catalog, review = f.fixture()
        fs.add_file('/fixture/stdlib/compiler-libs/unbound.ml', b'not a provider fixture')
        with self.assertRaisesRegex(ValueError, 'unbound admitted'):
            m._metadata_with_ops(argv, python, fs, lambda *a: self.fail('must not call child'))

    def test_context_mutation_after_child_retains_raw_stdout(self):
        fs, argv, python, context, catalog, review = f.fixture(); outputs = []
        def child(*args):
            result = f.fake_child(*args); outputs.append(result['stdout'])
            fs.change('/fixture/inputs/metadata-context.json', b'changed context')
            return result
        with self.assertRaises(m.HelperFailure) as caught:
            m._metadata_with_ops(argv, python, fs, child)
        self.assertEqual(caught.exception.stdout, outputs[0]); self.assertFalse(fs.descriptors)

    def test_metadata_success_keeps_full_std_exit_order(self):
        fs, argv, python, context, catalog, review = f.fixture()
        result = json.loads(m._metadata_with_ops(argv, python, fs, f.fake_child))
        self.assertEqual(result['baseline_initializer_order'][-2:],
            ['Native_dynamic_restore_stage2_linux_baseline', 'Std_exit'])
        self.assertIn('Std_exit', result['baseline_registry'])
        self.assertEqual(set(result), {'schema', 'units', 'baseline_registry',
            'baseline_initializer_order', 'primitive_exports', 'code_containers',
            'metadata_source_review_sha256', 'linkage'})

    def test_helper_receives_exact_initial_command_and_raw_batch(self):
        fs, argv, python, context, catalog, review = f.fixture(); commands = []
        def child(command, environment, cwd, chunks):
            commands.append((command, environment, cwd))
            self.assertEqual(chunks[0], b'HOL_STAGE2_RAW_CMI_V2\n')
            return f.fake_child(command, environment, cwd, chunks)
        m._metadata_with_ops(argv, python, fs, child)
        h = context['helper']
        self.assertEqual(commands, [([h['runtime'], h['toplevel'], '-noinit', '-noprompt',
            '-I', h['include_directory'], h['archive'], h['source']], h['environment'], context['cwd'])])


if __name__ == '__main__': unittest.main()
