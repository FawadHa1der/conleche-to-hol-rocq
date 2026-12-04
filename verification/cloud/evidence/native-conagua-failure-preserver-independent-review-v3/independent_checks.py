"""Independent V3 fake-tree scope probes and in-memory archive parser checks."""
import sys
sys.dont_write_bytecode = True
import gzip
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import tarfile
import types
import unittest
from unittest.mock import patch

BASE = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
SOURCE = BASE/'preserve_native_conagua_failure_v3.py'
TEST = BASE/'test_preserve_native_conagua_failure_v3.py'
PINS = {SOURCE.name:'e10a93f12535f3f973e645160496e8ed407f636b4ab80cbb0e6d01b80b1fc2d0',
        TEST.name:'397296cacaded041fd5e70b2b577ff64cba4a83c4169d52fa429ff878b965b3a'}
raws = {}
for name, sha in PINS.items():
    raw = (BASE/name).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == sha
    raws[name] = raw
T = types.ModuleType('independent_failure_fixture')
T.__file__ = str(TEST)
sys.modules[T.__name__] = T
exec(compile(raws[TEST.name], str(TEST), 'exec'), T.__dict__)
p = T.p
RESULTS = []


def tar_bytes():
    buf = io.BytesIO()
    with tarfile.open(mode='w', fileobj=buf, format=tarfile.PAX_FORMAT) as tar:
        entry = tarfile.TarInfo('x')
        entry.size = 700
        entry.mtime = 0.5
        tar.addfile(entry, io.BytesIO(b'a'*700))
    return buf.getvalue()


def gz(raw):
    out = io.BytesIO()
    with gzip.GzipFile(filename='', mode='wb', fileobj=out, compresslevel=1, mtime=0) as stream:
        stream.write(raw)
    return out.getvalue()


class Independent(unittest.TestCase):
    save = T.ArchiveTests.save
    ref = T.ArchiveTests.ref
    make_fixture = T.ArchiveTests.make_fixture
    run_fixture = T.ArchiveTests.run_fixture

    def setUp(self):
        T.ArchiveTests.setUp(self)
        import builtins
        for target, original in (('builtins.open', builtins.open), ('io.open', io.open)):
            def guarded(file, *args, _original=original, **kwargs):
                if not isinstance(file, int):
                    path = Path(file)
                    assert path.is_relative_to(self.tmp) or path == SOURCE, 'nonfixture byte access'
                return _original(file, *args, **kwargs)
            self.stack.enter_context(patch(target, guarded))

    def test_positive_unicode_long_paths_links_and_failure_scope(self):
        parent = self.project/('alpha-' + '\u03b1'*65)
        parent.mkdir()
        data = parent/'payload'
        data.write_bytes(b'long-path synthetic payload')
        (parent/'hardlink').hardlink_to(data)
        (self.project/'long-target-alias').symlink_to(str(data.relative_to(self.project)))
        result = p.read(self.run_fixture()['path'])
        for flag in p.FAILURE_FLAGS:
            self.assertIs(result[flag], False)
        self.assertEqual(result['original_runner_status'], 'command_failed')
        self.assertEqual(result['original_outer_exit_code'], 1)
        self.assertTrue(result['readback']['gzip_crc_isize_and_physical_eof_verified'])
        self.assertTrue(result['readback']['end_blocks_and_exact_writer_padding_verified'])
        RESULTS.append({'case':'long_utf8_pax_paths_internal_hardlinks_and_symlink', 'passed':True})

    def test_small_chunk_boundaries_and_complete_single_member(self):
        original = tar_bytes()
        maxima = []
        with patch.object(p.StrictGzipReader, 'CHUNK', 17):
            reader = p.StrictGzipReader(io.BytesIO(gz(original)))
            answer = bytearray()
            for size in ([1, 3, 7, 17, 0]*10000):
                value = reader.read(size)
                answer.extend(value)
                maxima.append(len(reader.buffer))
                if reader.done and not reader.buffer:
                    break
            self.assertEqual(bytes(answer), original)
            result = reader.finish()
        self.assertLessEqual(max(maxima), 34)
        self.assertEqual(result['physical_payload_members'], 1)
        self.assertEqual(result['gzip_members'], 1)
        RESULTS.append({'case':'small_chunk_streaming_boundaries', 'passed':True, 'maximum_remaining_buffer':max(maxima)})

    def test_zero_compressed_suffix_and_empty_second_member_rejected(self):
        for suffix in (b'\0', b'\0'*10, gz(b'')):
            with self.assertRaisesRegex(ValueError, 'trailing compressed'):
                p.StrictGzipReader(io.BytesIO(gz(tar_bytes())+suffix)).finish()
        RESULTS.append({'case':'all_compressed_suffixes_rejected', 'passed':True})

    def test_physical_tar_header_checksum_and_missing_end_rejected(self):
        original = tar_bytes()
        damaged = bytearray(original); damaged[0] ^= 1
        with self.assertRaises((ValueError, tarfile.HeaderError)):
            p.StrictGzipReader(io.BytesIO(gz(bytes(damaged)))).finish()
        with self.assertRaises(ValueError):
            p.StrictGzipReader(io.BytesIO(gz(original[:512]))).finish()
        RESULTS.append({'case':'physical_header_checksum_and_partial_tar_refused', 'passed':True})

    def test_pax_duplicate_unsupported_and_nonfinite_records_rejected(self):
        def record(key, value):
            content = key.encode()+b'='+value.encode()+b'\n'
            size = len(content)+2
            while len(str(size))+1+len(content) != size:
                size = len(str(size))+1+len(content)
            return str(size).encode()+b' '+content
        for raw in (record('mtime','1')+record('mtime','2'), record('uname','owner'),
                    record('mtime','1e999'), record('size','-1'), record('path','bad\0path')):
            with self.assertRaises(ValueError):
                p.TarEnvelope.pax_records(raw)
        self.assertEqual(p.TarEnvelope.pax_records(record('path','long/value')), {'path':'long/value'})
        RESULTS.append({'case':'strict_pax_data_records', 'passed':True})

    def test_success_authority_flags_rejected_in_failure_request(self):
        for flag in p.FAILURE_FLAGS:
            request = dict(self.request)
            request[flag] = True
            with patch.object(self, 'request', request):
                with self.assertRaisesRegex(ValueError, 'cannot accept build/audit'):
                    self.run_fixture()
        RESULTS.append({'case':'every_failure_only_authority_flag_rejected', 'passed':True})

    def test_scope_extra_native_tools_file_is_copied(self):
        target = p.PROOF/'native-tools/lean/example/bin/lean'
        target.parent.mkdir(parents=True)
        target.write_bytes(b'FAKE SELECTED TOOL BINARY')
        self.request['extra_controls'][str(target)] = p.sha(target)
        result = p.read(self.run_fixture()['path'])
        name = 'controls/'+str(target).lstrip('/')
        with tarfile.open(result['archive']['path'], 'r:gz') as tar:
            self.assertEqual(tar.extractfile(name).read(), b'FAKE SELECTED TOOL BINARY')
        self.assertIs(result['selected_distribution_or_unrelated_generations_copied'], False)
        RESULTS.append({'case':'extra_controls_native_tools_scope_escape', 'undesired_behavior_reproduced':True,
                        'selected_tool_file_copied_despite_false_scope_flag':True})

    def test_scope_extra_unrelated_generation_file_is_copied(self):
        target = p.PROOF/'native-core-attempts/unrelated-generation/artifact.bin'
        target.parent.mkdir(parents=True)
        target.write_bytes(b'FAKE UNRELATED GENERATION')
        self.request['extra_controls'][str(target)] = p.sha(target)
        result = p.read(self.run_fixture()['path'])
        with tarfile.open(result['archive']['path'], 'r:gz') as tar:
            self.assertEqual(tar.extractfile('controls/'+str(target).lstrip('/')).read(), b'FAKE UNRELATED GENERATION')
        self.assertIs(result['selected_distribution_or_unrelated_generations_copied'], False)
        RESULTS.append({'case':'extra_controls_unrelated_generation_scope_escape', 'undesired_behavior_reproduced':True,
                        'unrelated_generation_file_copied_despite_false_scope_flag':True})


if __name__ == '__main__':
    result = unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(Independent))
    print(json.dumps({'schema':'native_conagua_failure_preserver_v3_independent_checks',
        'source_pins':PINS, 'cases':RESULTS, 'checks_complete':result.wasSuccessful(),
        'actual_native_tool_proc_or_terminal_reads':False, 'actual_archive_or_process_or_lock':False,
        'temporary_synthetic_trees_only':True, 'build_integrity_accepted':False,
        'successful_native_audit_run':False,'proof_acceptance':False,'full_port_complete':False}, sort_keys=True, indent=2))
    raise SystemExit(0 if result.wasSuccessful() else 1)
