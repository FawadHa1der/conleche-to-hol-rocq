"""Independent V4 scope regressions. All archives and inputs are synthetic."""
import sys
sys.dont_write_bytecode = True
import builtins
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import tarfile
import types
import unittest
from unittest.mock import patch

BASE = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
SOURCE = BASE/'preserve_native_conagua_failure_v4.py'
TEST = BASE/'test_preserve_native_conagua_failure_v4.py'
PINS = {
    SOURCE.name: '1df64db44e02dbdcc1623926e10e109823126c3371ceaf89cd0c08d75639dc5b',
    TEST.name: '0dcb934c1a27f90915486fcdd3c8eac4994e9eb04b909874d030ec7953439b1e',
}
buffers = {}
for name, expected in PINS.items():
    raw = (BASE/name).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected
    buffers[name] = raw
T = types.ModuleType('independent_v4_fixtures')
T.__file__ = str(TEST)
sys.modules[T.__name__] = T
exec(compile(buffers[TEST.name], str(TEST), 'exec'), T.__dict__)
p = T.p
RESULTS = []


class Independent(unittest.TestCase):
    save = T.ArchiveTests.save
    ref = T.ArchiveTests.ref
    make_fixture = T.ArchiveTests.make_fixture
    run_fixture = T.ArchiveTests.run_fixture

    def setUp(self):
        T.ArchiveTests.setUp(self)
        for target, original in (('builtins.open', builtins.open), ('io.open', io.open)):
            def guarded(file, *args, _original=original, **kwargs):
                if not isinstance(file, int):
                    path = Path(file)
                    assert path.is_relative_to(self.tmp) or path == SOURCE, 'nonfixture byte access'
                return _original(file, *args, **kwargs)
            self.stack.enter_context(patch(target, guarded))

    def blocked_control(self, relative, raw):
        target = p.PROOF/relative
        target.parent.mkdir(parents=True)
        target.write_bytes(raw)
        self.request['extra_controls'][str(target)] = hashlib.sha256(raw).hexdigest()
        touched = []
        original_meta = p.metadata
        original_open = os.open
        original_resolve = Path.resolve
        def meta(path):
            if Path(path).is_relative_to(target.parent):
                touched.append(('metadata', str(path)))
                raise AssertionError('forbidden metadata')
            return original_meta(path)
        def opened(path, *args, **kwargs):
            if not isinstance(path, int) and Path(path).is_absolute() and Path(path).is_relative_to(target.parent):
                touched.append(('open', str(path)))
                raise AssertionError('forbidden bytes')
            return original_open(path, *args, **kwargs)
        def resolve(path, *args, **kwargs):
            if Path(path).is_relative_to(target.parent):
                touched.append(('resolve', str(path)))
                raise AssertionError('forbidden resolution')
            return original_resolve(path, *args, **kwargs)
        with patch.object(p, 'metadata', meta), patch('os.open', opened), patch.object(Path, 'resolve', resolve):
            with self.assertRaisesRegex(ValueError, 'source-scope refusal before read'):
                self.run_fixture()
        self.assertEqual(touched, [])
        self.assertFalse(Path(self.request['output_directory']).exists())
        RESULTS.append({'case': relative, 'v3_scope_escape_now_refused_before_metadata_open_resolve': True,
                        'output_directory_created': False})

    def test_original_selected_tool_escape_refused(self):
        self.blocked_control('native-tools/lean/example/bin/lean', b'FAKE SELECTED TOOL BINARY')

    def test_original_unrelated_generation_escape_refused(self):
        self.blocked_control('native-core-attempts/unrelated-generation/artifact.bin', b'FAKE UNRELATED GENERATION')

    def test_pure_lexical_policy_approved_families_and_near_misses(self):
        good = [self.project, self.project/'source.lean', self.output/'build.log', self.attempt/'receipt.json',
                p.PYTHON_ALIAS, p.PYTHON_TARGET, p.SELF_SOURCE,
                p.PROOF/'cloud-bootstrap/native-conagua-default-v1.log',
                p.ROOT/'verification/CLOUD_HANDOFF.json', p.ROOT/'verification/STATUS.md',
                self.cloud/'evidence/launch-native-conagua-default-actual-v1.py',
                self.cloud/'evidence/native-staging-v1/con-agua-source-inventory.json',
                self.cloud/'evidence/native-staging-v1/kraken-source-inventory.json',
                self.cloud/'evidence/native-toolchain-v1/install-20261203T230454Z-ud4m4adg/receipt.json',
                self.cloud/'evidence/native-toolchain-v1/install-20261203T230454Z-ud4m4adg/conagua-inventory.json.gz',
                self.cloud/'evidence/native-conagua-default-failure-v1/artifacts.json.gz',
                self.cloud/'evidence/native-conagua-default-failure-v1/samples.jsonl.gz']
        good += [self.cloud/('control'+suffix) for suffix in sorted(p.CONTROL_SUFFIXES)]
        good += [self.cloud/'evidence'/name/'nested/review.json' for name in sorted(p.EVIDENCE_CONTROL_DIRECTORIES)]
        bad = [self.project.with_name(self.project.name+'-other')/'source.lean',
               self.output.with_name(self.output.name+'-other')/'build.log',
               self.attempt.with_name(self.attempt.name+'-other')/'receipt.json',
               p.PYTHON_ALIAS.with_name('python3-other'), p.PYTHON_TARGET.with_name('python3.13'),
               p.PROOF/'cloud-bootstrap', p.PROOF/'cloud-bootstrap/native-conagua-other.log',
               self.cloud/'arbitrary.bin', self.cloud/'evidence/unlisted/review.json',
               self.cloud/'evidence/native-conagua-default-failure-v1/other.json.gz',
               self.cloud/'evidence/native-conagua-default-failure-v1/nested/artifacts.json.gz',
               self.cloud/'evidence/native-toolchain-v1/install-other/conagua-inventory.json.gz',
               self.cloud/'evidence/native-toolchain-v1/install-20261203T230454Z-ud4m4adg/bin/lean',
               self.project/'.git/config', self.cloud/'evidence/native-conagua-default-failure-v1/.git/config']
        bad += [self.cloud/'evidence'/name/'payload.olean' for name in sorted(p.EVIDENCE_CONTROL_DIRECTORIES)]
        guards = ('metadata', 'file_record', 'ancestry', 'identity')
        with contextlib.ExitStack() as stack:
            for name in guards:
                stack.enter_context(patch.object(p, name, side_effect=AssertionError('policy must be pure')))
            for name in ('lstat', 'stat', 'resolve', 'open', 'read_bytes'):
                stack.enter_context(patch.object(Path, name, side_effect=AssertionError('policy must be pure')))
            stack.enter_context(patch('os.open', side_effect=AssertionError('policy must be pure')))
            for path in good:
                self.assertEqual(p.source_scope(path), path)
            for path in bad:
                with self.assertRaises(ValueError):
                    p.source_scope(path)
            self.assertEqual(p.source_scope(self.project/'.git/config', git_metadata=True), self.project/'.git/config')
            with self.assertRaises(ValueError):
                p.source_scope(p.PROOF/'other/.git/config', git_metadata=True)
        RESULTS.append({'case':'pure_lexical_scope_matrix', 'allowed':len(good), 'refused':len(bad),
                        'metadata_or_byte_access_permitted':False})

    def test_recheck_rejects_injected_out_of_scope_anchor_before_metadata(self):
        target = p.PROOF/'native-tools/lean/bin/lean'
        observer = p.Observer()
        observer.files[target] = {'sha256':'0'*64}
        with patch.object(p, 'metadata', side_effect=AssertionError('injected input touched')):
            with self.assertRaisesRegex(ValueError, 'source-scope refusal'):
                observer.recheck()
        RESULTS.append({'case':'retained_input_recheck_scope', 'refused_before_metadata':True})

    def test_archive_payload_gate_refuses_injected_forbidden_original(self):
        target = p.PROOF/'native-core-attempts/unrelated/artifact.bin'
        before = {'entries':{'controls/injected':{'archive_payload':True, 'original_path':str(target)}}}
        with patch.object(tarfile.TarFile, 'add', side_effect=AssertionError('original tar read reached')):
            with self.assertRaisesRegex(ValueError, 'source-scope refusal'):
                p.write_archive(self.tmp/'synthetic-partial.tar.gz', before, {'path':str(self.tmp/'unused')})
        RESULTS.append({'case':'original_archive_payload_scope', 'refused_before_tar_add':True})

    def test_git_metadata_is_not_external_control(self):
        target = self.project/'.git/config'
        with patch.object(p, 'metadata', side_effect=AssertionError('Git control touched')):
            with self.assertRaisesRegex(ValueError, 'Git metadata is not a caller control'):
                p.Observer().file(target, '0'*64)
        RESULTS.append({'case':'git_metadata_caller_control', 'refused_before_metadata':True})

    def test_deep_approved_alias_ancestry_refused_at_first_alias(self):
        directory = self.cloud/'evidence/native-conagua-failure-preserver-source-v4'
        directory.mkdir()
        target = self.tmp/'forbidden-existing'
        (target/'deep').mkdir(parents=True)
        (target/'deep/review.json').write_text('{}')
        alias = directory/'bridge'
        alias.symlink_to(target, target_is_directory=True)
        attempted = alias/'deep/review.json'
        original = p.metadata
        visits = []
        def checked(path):
            visits.append(str(path))
            if Path(path).is_relative_to(alias) and Path(path) != alias:
                raise AssertionError('aliased descendant metadata accessed')
            return original(path)
        with patch.object(p, 'metadata', checked):
            with self.assertRaisesRegex(ValueError, 'real directory ancestry required'):
                p.Observer().file(attempted, hashlib.sha256(b'{}').hexdigest())
        self.assertEqual(visits[-1], str(alias))
        RESULTS.append({'case':'root_first_deep_alias_guard', 'last_metadata_was_alias_itself':True})

    def test_approved_metadata_python_and_outer_log_full_roundtrip(self):
        files = [self.cloud/'review.json', p.ROOT/'verification/STATUS.md',
                 self.cloud/'evidence/native-staging-v1/con-agua-source-inventory.json',
                 self.cloud/'evidence/native-toolchain-v1/install-20261203T230454Z-ud4m4adg/conagua-inventory.json.gz',
                 self.cloud/'evidence/native-conagua-default-failure-v1/artifacts.json.gz',
                 self.cloud/'evidence/native-conagua-failure-preserver-independent-review-v4/peer.json']
        for path in files[1:]:
            path.parent.mkdir(parents=True, exist_ok=True)
            raw = b'SYNTHETIC CONTROL BYTES'
            path.write_bytes(raw)
            self.request['extra_controls'][str(path)] = hashlib.sha256(raw).hexdigest()
        old = Path(self.refs['outer_log']['path'])
        outer = p.PROOF/'cloud-bootstrap/native-conagua-default-v1.log'
        outer.parent.mkdir()
        outer.write_bytes(old.read_bytes())
        self.refs['outer_log']['path'] = str(outer)
        outcome = p.read(self.refs['outer_outcome']['path'])
        outcome['outer_log'] = str(outer)
        self.ref('outer_outcome', outcome)
        collection = p.read(self.refs['outer_collection']['path'])
        collection['tool_result']['output'] = json.dumps(outcome)
        self.ref('outer_collection', collection)
        result = p.read(self.run_fixture()['path'])
        before = p.read(result['inventory_before']['path'])
        retained = {row['original_path'] for row in before['entries'].values()}
        for path in files + [outer, p.PYTHON_ALIAS, p.PYTHON_TARGET]:
            self.assertIn(str(path), retained)
        for flag in p.FAILURE_FLAGS:
            self.assertIs(result[flag], False)
        self.assertIs(result['selected_distribution_or_unrelated_generations_copied'], False)
        self.assertTrue(result['readback']['gzip_crc_isize_and_physical_eof_verified'])
        RESULTS.append({'case':'approved_path_families_complete_synthetic_roundtrip',
                        'python_alias_and_target_retained':True, 'all_acceptance_flags':False})


if __name__ == '__main__':
    result = unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(Independent))
    print(json.dumps({'schema':'native_conagua_failure_preserver_v4_independent_checks',
        'source_pins':PINS, 'cases':RESULTS, 'checks_complete':result.wasSuccessful(),
        'tests_run':result.testsRun, 'actual_native_tool_proc_or_terminal_reads':False,
        'actual_archive_or_process_or_lock':False, 'temporary_synthetic_trees_only':True,
        'build_integrity_accepted':False, 'successful_native_audit_run':False,
        'proof_acceptance':False, 'full_port_complete':False}, indent=2, sort_keys=True))
    raise SystemExit(0 if result.wasSuccessful() else 1)
