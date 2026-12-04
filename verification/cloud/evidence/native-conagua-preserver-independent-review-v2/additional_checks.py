"""Independent V2 compatibility and archive-envelope probes; fake temporary files only."""
import sys
sys.dont_write_bytecode = True
import ast
import gzip
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import tarfile
import types
import unittest
from unittest.mock import patch

BASE = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
SOURCE = BASE / 'preserve_native_conagua_v2.py'
TEST = BASE / 'test_preserve_native_conagua_v2.py'
PINS = {'preserve_native_conagua_v2.py': '17412a583fabfa7261f8991d1025b6bcfc661dcc1f50405b9701b4881337454e',
        'test_preserve_native_conagua_v2.py': 'c2be3c50f5279ac676368fc73b0e74396f7fb1e9e9e2b806484adf61c8596cc2',
        'linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'}
BUFFERS = {}
for name, sha in PINS.items():
    raw = (BASE / name).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == sha
    BUFFERS[name] = raw
T = types.ModuleType('independent_v2_fixture')
T.__file__ = str(TEST)
sys.modules[T.__name__] = T
exec(compile(BUFFERS[TEST.name], str(TEST), 'exec'), T.__dict__)
p = T.p
RESULTS = []


class Additional(unittest.TestCase):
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

    def record(self, name, **kwargs):
        RESULTS.append({'case': name, **kwargs})

    def test_real_runner_leader_schema_is_rejected(self):
        tree = ast.parse(BUFFERS['linux_job.py'])
        function = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'process_info')
        returned = next(n.value for n in function.body if isinstance(n, ast.Return))
        actual_fields = {ast.literal_eval(k) for k in returned.keys}
        leader = {'pid': 123, 'state': 'S', 'ppid': 100, 'pgrp': 123, 'start_ticks': 456, 'rss_bytes': 4096}
        self.assertEqual(set(leader), actual_fields)
        receipt = p.read(self.refs['receipt']['path']); receipt['leader'] = leader
        self.ref('receipt', receipt)
        scan = p.read(self.refs['group_absence']['path']); scan.update(leader=leader, receipt=self.refs['receipt'])
        self.ref('group_absence', scan)
        audit = p.read(self.refs['strict_audit']['path']); audit['receipt_sha256'] = self.refs['receipt']['sha256']
        self.ref('strict_audit', audit)
        collection = p.read(self.refs['strict_audit_collection']['path'])
        collection['command_argv'][7] = self.refs['receipt']['sha256']
        collection['tool_result']['output'] = json.dumps(self.refs['strict_audit'])
        self.ref('strict_audit_collection', collection)
        with self.assertRaisesRegex(ValueError, 'leader fields differ'):
            self.run_fixture()
        self.assertFalse(Path(self.request['output_directory']).exists())
        self.record('exact_frozen_runner_six_field_leader_rejected', fields=sorted(actual_fields), unwanted_refusal=True)

    def test_embedded_inventory_metadata_is_not_checked(self):
        original = tarfile.TarFile.gettarinfo
        def altered(tar, name=None, arcname=None, fileobj=None):
            info = original(tar, name, arcname, fileobj)
            if arcname == 'preservation/inventory-before.json':
                info.mode, info.uid, info.gid, info.mtime = 0o777, info.uid + 1, info.gid + 1, 1
            return info
        with patch.object(tarfile.TarFile, 'gettarinfo', altered):
            result = p.read(self.run_fixture()['path'])
        with tarfile.open(result['archive']['path'], 'r:gz') as tar:
            member = tar.getmember('preservation/inventory-before.json')
            self.assertEqual(member.mode, 0o777)
            self.assertEqual(member.mtime, 1)
        self.assertEqual(Path(result['inventory_before']['path']).stat().st_mode & 0o777, 0o444)
        self.record('embedded_inventory_wrong_mode_owner_mtime_accepted', unvalidated_metadata_accepted=True)

    def test_appended_gzip_tar_payload_is_not_checked(self):
        buffer = io.BytesIO()
        with tarfile.open(fileobj=buffer, mode='w') as tar:
            info = tarfile.TarInfo('UNLISTED-TRAILING-PAYLOAD')
            body = b'synthetic excluded trailing payload'
            info.size = len(body)
            tar.addfile(info, io.BytesIO(body))
        extra = buffer.getvalue()
        compressed = gzip.compress(extra, mtime=0)
        original = p.write_archive
        def altered(path, before, before_ref, output_stream=None):
            original(path, before, before_ref, output_stream)
            output_stream.write(compressed)
        with patch.object(p, 'write_archive', altered):
            result = p.read(self.run_fixture()['path'])
        raw = Path(result['archive']['path']).read_bytes()
        self.assertTrue(gzip.decompress(raw).endswith(extra))
        self.assertEqual(result['status'], 'complete_archive_readback_and_original_inventory_equality_verified')
        self.record('second_gzip_member_with_unlisted_tar_payload_accepted', unread_trailing_payload_accepted=True)

    def test_truncated_gzip_trailer_is_not_checked(self):
        original = p.write_archive
        def altered(path, before, before_ref, output_stream=None):
            original(path, before, before_ref, output_stream)
            output_stream.seek(-8, os.SEEK_END)
            output_stream.truncate()
        with patch.object(p, 'write_archive', altered):
            result = p.read(self.run_fixture()['path'])
        with self.assertRaises(EOFError):
            gzip.decompress(Path(result['archive']['path']).read_bytes())
        self.record('truncated_gzip_trailer_published_as_verified', invalid_gzip_accepted=True)

    def test_corrupt_gzip_checksum_is_not_checked(self):
        original = p.write_archive
        def altered(path, before, before_ref, output_stream=None):
            original(path, before, before_ref, output_stream)
            output_stream.seek(-8, os.SEEK_END)
            output_stream.write(b'BAD!')
            output_stream.seek(0, os.SEEK_END)
        with patch.object(p, 'write_archive', altered):
            result = p.read(self.run_fixture()['path'])
        with self.assertRaises(gzip.BadGzipFile):
            gzip.decompress(Path(result['archive']['path']).read_bytes())
        self.record('corrupt_gzip_checksum_published_as_verified', invalid_gzip_accepted=True)


if __name__ == '__main__':
    tests = unittest.defaultTestLoader.loadTestsFromTestCase(Additional)
    result = unittest.TextTestRunner(verbosity=2).run(tests)
    print(json.dumps({'schema': 'native_conagua_preserver_v2_additional_source_counterexamples',
        'source_pins': PINS, 'cases': RESULTS, 'all_reproduced': result.wasSuccessful(),
        'actual_native_paths_read': False, 'actual_process_lock_or_archive': False,
        'temporary_fixture_archives_only': True, 'proof_acceptance': False, 'full_port_complete': False},
        sort_keys=True, indent=2))
    raise SystemExit(0 if result.wasSuccessful() else 1)
