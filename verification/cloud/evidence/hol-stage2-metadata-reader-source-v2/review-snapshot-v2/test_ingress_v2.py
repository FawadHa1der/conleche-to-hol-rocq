"""Source fixtures: all filesystem/child operations use in-memory backends.
No real compiler/native payload/process/resource observation is performed.
"""
import copy
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import stat
import struct
import types
import unittest

HERE = Path(__file__).absolute().parent
spec = importlib.util.spec_from_file_location('format_fixtures', HERE / 'test_decoder_v2.py')
f = importlib.util.module_from_spec(spec); spec.loader.exec_module(f)
m = f.m
SOURCE_RAW = (HERE / 'metadata_reader_v2.py').read_bytes()
HELPER_RAW = (HERE / 'ocaml_cmi_decoder_v2.ml').read_bytes()


class MemoryFS:
    def __init__(self):
        self.nodes = {}; self.descriptors = {}; self.next_inode = 1; self.next_fd = 10
        self.add_dir('/'); self.read_hook = None

    def add_dir(self, path):
        if path in self.nodes: return
        if path != '/': self.add_dir(str(PurePosixPath(path).parent))
        self.nodes[path] = {'kind': stat.S_IFDIR, 'data': b'', 'inode': self.next_inode, 'stamp': 1}
        self.next_inode += 1

    def add_file(self, path, data):
        self.add_dir(str(PurePosixPath(path).parent))
        self.nodes[path] = {'kind': stat.S_IFREG, 'data': data, 'inode': self.next_inode, 'stamp': 1}
        self.next_inode += 1

    def change(self, path, data):
        self.nodes[path]['data'] = data; self.nodes[path]['stamp'] += 1

    def path(self, name, dir_fd=None):
        return str(PurePosixPath(self.descriptors[dir_fd][0]) / name) if dir_fd is not None else name

    def lstat(self, name, dir_fd=None):
        path = self.path(name, dir_fd); row = self.nodes[path]
        return types.SimpleNamespace(st_dev=1, st_ino=row['inode'], st_mode=row['kind'] | 0o444,
            st_nlink=2 if row['kind'] == stat.S_IFDIR else 1, st_size=len(row['data']),
            st_mtime_ns=row['stamp'], st_ctime_ns=row['stamp'])

    def readlink(self, name, dir_fd=None): return self.nodes[self.path(name, dir_fd)]['data'].decode()

    def open(self, name, flags, dir_fd=None):
        path = self.path(name, dir_fd); row = self.nodes[path]
        if row['kind'] == stat.S_IFLNK: raise OSError('no-follow fixture')
        if flags & m.os.O_DIRECTORY and row['kind'] != stat.S_IFDIR: raise OSError('not directory')
        fd = self.next_fd; self.next_fd += 1; self.descriptors[fd] = [path, 0]; return fd

    def close(self, fd): del self.descriptors[fd]
    def fstat(self, fd): return self.lstat(self.descriptors[fd][0])

    def read(self, fd, count):
        path, offset = self.descriptors[fd]
        if self.read_hook is not None: self.read_hook(path, offset)
        result = self.nodes[path]['data'][offset:offset + count]
        self.descriptors[fd][1] += len(result); return result

    def listdir(self, fd):
        root = PurePosixPath(self.descriptors[fd][0])
        return [PurePosixPath(path).name for path in self.nodes if path != str(root) and PurePosixPath(path).parent == root]


def elf_fixture():
    raw = bytearray(128); raw[:7] = b'\x7fELF\x02\x01\x01'
    raw[18:20] = (62).to_bytes(2, 'little'); raw[40:48] = (64).to_bytes(8, 'little')
    raw[52:54] = (64).to_bytes(2, 'little'); raw[58:60] = (64).to_bytes(2, 'little')
    raw[60:62] = (1).to_bytes(2, 'little'); return bytes(raw)


def archive_fixture(name, crc):
    original = f.cmo(name, crc); offset = int.from_bytes(original[12:16], 'big')
    descriptor, _ = m.marshal_at(original, offset)
    return m.MAGIC['cma'] + offset.to_bytes(4, 'big') + original[16:offset] + f.marshal(
        f.block(f.ml_list([descriptor]), 0, 0, 0, 0))


def linked_fixture(names, crcs, codes):
    code = bytearray(); tree = 0
    for index, name in enumerate(names):
        current = bytearray(codes[name]); current[8:12] = index.to_bytes(4, 'little'); code.extend(current)
    for name in reversed(sorted(names)):
        tree = f.block(0, f.block(name.encode(), tag=0), names.index(name), tree, 1)
    parts = {'CODE': bytes(code) + (143).to_bytes(4, 'little'), 'DATA': f.marshal(f.block(*([0] * len(names)))),
        'SYMB': f.marshal(f.block(len(names), tree)), 'PRIM': b'caml_fixture\0',
        'CRCS': f.marshal(f.ml_list([f.block(n.encode(), f.block(bytes.fromhex(crcs[n]))) for n in names]))}
    return b''.join(parts.values()) + b''.join(k.encode() + len(v).to_bytes(4, 'big') for k, v in parts.items()) + \
        len(parts).to_bytes(4, 'big') + m.MAGIC['bytecode']


def fixture():
    fs = MemoryFS(); artifacts = {}; origins = {}; aux = {}; crcs = {}; codes = {}
    source = '/fixture/inputs/metadata_reader_v2.py'; catalog_path = '/fixture/catalog.json'
    context_path = '/fixture/inputs/metadata-context.json'; review_path = '/fixture/inputs/review.json'
    helper_path = '/fixture/inputs/helper.ml'; python = '/fixture/bin/python'; runtime = '/fixture/bin/ocamlrun'
    def artifact(path, kind, data, origin='toolchain', initial=False):
        member = 'artifacts/p%03d' % len(artifacts); fs.add_file(path, data)
        row = {'path': path, 'kind': kind, 'sha256': hashlib.sha256(data).hexdigest()}
        artifacts[member] = row; origins[member] = origin
        if initial: aux[path] = {'kind': kind, 'sha256': row['sha256']}
        return member
    def auxiliary(path, data, kind='source'):
        fs.add_file(path, data); aux[path] = {'kind': kind, 'sha256': hashlib.sha256(data).hexdigest()}
    names = ['Stdlib', 'Unix', 'Zarith', 'Dynlink', 'Native_dynamic_restore_stage2_linux_baseline', 'Std_exit']
    for name in names + ['Compiler_helper']:
        raw, crc = f.cmi(name); crcs[name] = crc
        directory = '/fixture/build' if name.startswith('Native_') else '/fixture/stdlib/compiler-libs' if name == 'Compiler_helper' else '/fixture/stdlib'
        origin = 'fresh36' if name.startswith('Native_') else 'toolchain'
        artifact(directory + '/' + name.lower() + '.cmi', 'cmi', raw, origin)
        code = f.cmo(name, crc); codes[name] = m.code_container(code, 'cmo')[0]['_code']
        if name in ('Stdlib', 'Unix', 'Zarith', 'Dynlink', 'Compiler_helper'):
            leaf = 'ocamlcommon' if name == 'Compiler_helper' else name.lower()
            artifact(directory + '/' + leaf + '.cma', 'cma', archive_fixture(name, crc), origin, name == 'Compiler_helper')
        else:
            artifact(directory + '/' + name.lower() + '.cmo', 'cmo', code, origin)
    artifact('/fixture/build/stage2-baseline.byte', 'bytecode', linked_fixture(names, crcs, codes), 'fresh36')
    artifact(python, 'elf', elf_fixture(), 'native', True); artifact(runtime, 'elf', elf_fixture(), 'native', True)
    auxiliary(source, SOURCE_RAW); auxiliary(helper_path, HELPER_RAW, 'ml')
    auxiliary('/fixture/bin/ocaml', b'synthetic toplevel identity, never executed', 'toolchain_file')
    env = {'PATH': '/fixture/bin:/usr/bin:/bin', 'OCAMLLIB': '/fixture/stdlib', 'OCAMLPATH': '/fixture',
        'CAML_LD_LIBRARY_PATH': '/fixture/stublibs', 'HOLLIGHT_DIR': '/fixture/core',
        'HOME': '/fixture/build/runtime-home', 'TMPDIR': '/fixture/build/runtime-tmp',
        'LANG': 'C', 'LC_ALL': 'C', 'TZ': 'UTC'}
    argv = ['/usr/bin/env', '-i', *[k + '=' + v for k, v in sorted(env.items())], '/fixture/bin/ocamlc',
        '-I', '/fixture/stdlib', '-I', '/fixture/build', 'unix.cma', 'zarith.cma',
        '/fixture/stdlib/dynlink.cma', '/fixture/build/native_dynamic_restore_stage2_linux_baseline.cmo',
        '-o', 'stage2-baseline.byte']
    catalog = {'schema': 'hol_stage2_metadata_catalog_v1', 'artifacts': artifacts, 'baseline_link_command': argv}
    complete = ['unit', 'cmi_member', 'code_member', 'self_crc', 'interface_imports', 'required_initializers',
        'global_reads', 'provided_globals', 'primitives', 'primitive_exports', 'baseline_registry',
        'baseline_initializer_order', 'code_containers', 'linkage']
    review = {'schema': 'hol_stage2_metadata_reader_source_review_v1', 'reader_source_member': 'artifacts/source',
        'reader_source_sha256': hashlib.sha256(SOURCE_RAW).hexdigest(), 'reader_command':
        [python, '-I', '-B', source, '--catalog', catalog_path], 'complete_fields': complete,
        'source_review_passed': True, 'execution_authorized': False, 'proof_acceptance': False, 'full_port_complete': False}
    auxiliary(review_path, m.canonical_json(review), 'evidence')
    context = {'schema': 'hol_stage2_metadata_context_v2', 'reader_source_member': 'artifacts/source',
        'reader_source_path': source, 'reader_source_sha256': hashlib.sha256(SOURCE_RAW).hexdigest(),
        'reader_review': {'path': review_path, 'sha256': aux[review_path]['sha256']}, 'auxiliary_inputs': aux,
        'origins': origins, 'cwd': '/fixture/build', 'stdlib': '/fixture/stdlib', 'helper': {
            'runtime': runtime, 'toplevel': '/fixture/bin/ocaml', 'archive': '/fixture/stdlib/compiler-libs/ocamlcommon.cma',
            'source': helper_path, 'include_directory': '/fixture/stdlib/compiler-libs', 'environment': env}}
    fs.add_file(catalog_path, m.canonical_json(catalog)); fs.add_file(context_path, m.canonical_json(context))
    return fs, [source, '--catalog', catalog_path], python, context, catalog, review


def fake_child(command, environment, cwd, chunks):
    # Decode actual fixture CMI bytes; no supplied normalized provider is used.
    raw = b''.join(chunks); cursor = 0
    def line():
        nonlocal cursor
        end = raw.index(b'\n', cursor); value = raw[cursor:end]; cursor = end + 1; return value
    assert line() == b'HOL_STAGE2_RAW_CMI_V2'; count = int(line()); rows = []
    for _ in range(count):
        member = line().decode(); size = int(line()); value = raw[cursor:cursor + size]; cursor += size
        assert raw[cursor:cursor + 1] == b'\n'; cursor += 1
        decoded = m.cmi(value)
        rows.append({'member': member, 'raw_bytes': len(value), 'raw_blake2b256': hashlib.blake2b(value, digest_size=32).hexdigest(),
            'unit': decoded['unit'], 'self_crc': decoded['self_crc'], 'interface_imports': list(decoded['interface_imports'].items())})
    assert raw[cursor:] == b'\0'
    return {'stdout': m.canonical_json({'schema': 'hol_stage2_raw_cmi_decode_v2', 'rows': rows}),
            'stderr': b'', 'returncode': 0, 'input_complete': True}


class IngressTests(unittest.TestCase):
    def test_complete_memory_ingress_raw_join_and_full_std_exit(self):
        fs, argv, python, context, catalog, review = fixture()
        result = json.loads(m._metadata_with_ops(argv, python, fs, fake_child))
        self.assertEqual(result['baseline_initializer_order'][-2:], ['Native_dynamic_restore_stage2_linux_baseline', 'Std_exit'])
        self.assertEqual(result['schema'], 'hol_stage2_complete_ocaml_provider_metadata_v1')
        self.assertEqual(len(result['units']), 7)
        self.assertFalse(fs.descriptors)

    def test_failed_review_refuses_before_child(self):
        fs, argv, python, context, catalog, review = fixture(); review['source_review_passed'] = False
        raw = m.canonical_json(review); path = context['reader_review']['path']; pin = hashlib.sha256(raw).hexdigest()
        context['reader_review']['sha256'] = context['auxiliary_inputs'][path]['sha256'] = pin
        fs.change(path, raw); fs.change('/fixture/inputs/metadata-context.json', m.canonical_json(context))
        with self.assertRaisesRegex(ValueError, 'source-only reader review'):
            m._metadata_with_ops(argv, python, fs, lambda *a: self.fail('child must not run'))

    def test_context_cannot_hash_itself(self):
        fs, argv, python, context, catalog, review = fixture()
        context['auxiliary_inputs']['/fixture/inputs/metadata-context.json'] = {'kind': 'evidence', 'sha256': 'a' * 64}
        with self.assertRaisesRegex(ValueError, 'self-hashed'):
            m._context(m.canonical_json(context), catalog, argv[0], python, argv[2])

    def test_catalog_cannot_be_preseeded_auxiliary(self):
        fs, argv, python, context, catalog, review = fixture()
        context['auxiliary_inputs'][argv[2]] = {'kind': 'evidence', 'sha256': 'a' * 64}
        with self.assertRaises(ValueError): m._context(m.canonical_json(context), catalog, argv[0], python, argv[2])

    def test_changed_helper_source_pin_refuses(self):
        fs, argv, python, context, catalog, review = fixture()
        context['auxiliary_inputs'][context['helper']['source']]['sha256'] = 'a' * 64
        with self.assertRaises(ValueError): m._context(m.canonical_json(context), catalog, argv[0], python, argv[2])

    def test_unbound_link_search_interface_refuses(self):
        fs, argv, python, context, catalog, review = fixture(); fs.add_file('/fixture/build/shadow.cmi', b'unknown')
        with self.assertRaisesRegex(ValueError, 'unbound admitted'):
            m._metadata_with_ops(argv, python, fs, lambda *a: self.fail('child must not run'))

    def test_child_diagnostics_are_not_success(self):
        fs, argv, python, context, catalog, review = fixture()
        def bad(*args): return {**fake_child(*args), 'stderr': b'warning'}
        with self.assertRaisesRegex(ValueError, 'failed CMI child'): m._metadata_with_ops(argv, python, fs, bad)

    def test_child_missing_raw_input_join_refuses(self):
        fs, argv, python, context, catalog, review = fixture()
        def bad(*args):
            result = fake_child(*args); doc = json.loads(result['stdout']); doc['rows'][0]['raw_blake2b256'] = 'a' * 64
            result['stdout'] = m.canonical_json(doc); return result
        with self.assertRaisesRegex(ValueError, 'exact raw CMI bytes'): m._metadata_with_ops(argv, python, fs, bad)

    def test_none_crc_is_never_filled(self):
        raw, crc = f.cmi('Fixture'); chunks, expected = m.prepare_cmi_stream({'artifacts/f': raw})
        response = fake_child([], {}, '', chunks); doc = json.loads(response['stdout'])
        doc['rows'][0]['interface_imports'].append(['Missing', None])
        with self.assertRaisesRegex(ValueError, 'None'): m.join_cmi_stdout(m.canonical_json(doc), expected)

    def test_complete_rehash_catches_post_child_source_change(self):
        fs, argv, python, context, catalog, review = fixture()
        def changed(*args):
            result = fake_child(*args); fs.change(argv[0], b'changed source'); return result
        with self.assertRaises(ValueError): m._metadata_with_ops(argv, python, fs, changed)

    def test_complete_membership_catches_post_child_addition(self):
        fs, argv, python, context, catalog, review = fixture()
        def changed(*args):
            result = fake_child(*args); fs.add_file('/fixture/build/new.cmi', b'new'); return result
        with self.assertRaisesRegex(ValueError, 'membership changed'): m._metadata_with_ops(argv, python, fs, changed)

    def test_context_env_cannot_add_loader_injection(self):
        fs, argv, python, context, catalog, review = fixture()
        context['helper']['environment']['LD_PRELOAD'] = '/bad'
        with self.assertRaises(ValueError): m._context(m.canonical_json(context), catalog, argv[0], python, argv[2])

    def test_compressed_header_allocation_rejected_before_child(self):
        # Bounded format header, not a valid Zstd stream or accepted CMI.
        def vlq(n):
            result = [n & 127]; n >>= 7
            while n: result.append(128 | (n & 127)); n >>= 7
            return bytes(reversed(result))
        values = [1, m.MAX_EXPANDED + 1, 1, 1, 1]
        header = b''.join(vlq(n) for n in values)
        raw = bytes.fromhex('8495a6bd') + bytes([5 + len(header)]) + header + b'x'
        with self.assertRaisesRegex(ValueError, 'allocation'): m.marshal_frame_bound(raw, 0)

    def test_duplicate_helper_stdout_json_refuses(self):
        with self.assertRaisesRegex(ValueError, 'duplicate JSON'):
            m.join_cmi_stdout(b'{"schema":1,"schema":2,"rows":[]}', {})

    def test_small_marshal_heap_bound_before_decode(self):
        header = struct.pack('>IIIII', 0x8495A6BE, 1, 1, 1, m.MAX_EXPANDED // 8 + 1)
        with self.assertRaisesRegex(ValueError, 'allocation'): m.marshal_frame_bound(header + b'\x40', 0)

    def test_big_marshal_reserved_bytes_refuse(self):
        raw = struct.pack('>IIQQQ', 0x8495A6BF, 1, 1, 0, 0) + b'\x40'
        with self.assertRaisesRegex(ValueError, 'reserved'): m.marshal_frame_bound(raw, 0)

    def test_compressed_reserved_header_bits_refuse(self):
        with self.assertRaisesRegex(ValueError, 'reserved'):
            m.marshal_frame_bound(bytes.fromhex('8495a6bd') + bytes([0x80 | 10]) + b'\0' * 10, 0)

    def test_three_frame_cmi_requires_exact_end(self):
        raw, crc = f.cmi('Fixture')
        with self.assertRaisesRegex(ValueError, 'frame/allocation'): m.cmi_bound(raw + b'extra')

    def test_full_raw_batch_bound_is_not_a_claimed_count(self):
        raw, crc = f.cmi('Fixture'); limit = m.MAX_CMI_TOTAL
        try:
            m.MAX_CMI_TOTAL = len(raw) - 1
            with self.assertRaisesRegex(ValueError, 'batch byte bound'):
                m.prepare_cmi_stream({'artifacts/f': raw})
        finally: m.MAX_CMI_TOTAL = limit

    def test_duplicate_or_extra_child_rows_refuse(self):
        raw, crc = f.cmi('Fixture'); chunks, expected = m.prepare_cmi_stream({'artifacts/f': raw})
        response = fake_child([], {}, '', chunks); document = json.loads(response['stdout'])
        document['rows'].append(document['rows'][0])
        with self.assertRaisesRegex(ValueError, 'missing/extra'):
            m.join_cmi_stdout(m.canonical_json(document), expected)

    def test_malformed_child_stdout_retained_after_successful_exit(self):
        fs, argv, python, context, catalog, review = fixture()
        raw = b'{malformed actual child stdout\n'
        def malformed(*args):
            return {'stdout': raw, 'stderr': b'', 'returncode': 0, 'input_complete': True}
        with self.assertRaises(m.HelperFailure) as caught:
            m._metadata_with_ops(argv, python, fs, malformed)
        self.assertEqual(caught.exception.stdout, raw)
        self.assertEqual(caught.exception.returncode, 0)

    def test_none_crc_child_stdout_retained_without_invented_crc(self):
        fs, argv, python, context, catalog, review = fixture(); retained = []
        def missing_crc(*args):
            result = fake_child(*args); document = json.loads(result['stdout'])
            document['rows'][0]['interface_imports'].append(['Unobserved', None])
            result['stdout'] = m.canonical_json(document); retained.append(result['stdout']); return result
        with self.assertRaisesRegex(m.HelperFailure, 'None') as caught:
            m._metadata_with_ops(argv, python, fs, missing_crc)
        self.assertEqual(caught.exception.stdout, retained[0])
        self.assertEqual(caught.exception.returncode, 0)

    def test_later_artifact_failure_retains_completed_child_stdout(self):
        fs, argv, python, context, catalog, review = fixture(); retained = []
        def change_after(*args):
            response = fake_child(*args); retained.append(response['stdout'])
            fs.change('/fixture/build/stage2-baseline.byte', b'changed bytecode'); return response
        with self.assertRaises(m.HelperFailure) as caught:
            m._metadata_with_ops(argv, python, fs, change_after)
        self.assertEqual(caught.exception.stdout, retained[0])


if __name__ == '__main__': unittest.main()
