"""Isolated archival fixtures only; no actual native path, process or proof lock."""
import sys
sys.dont_write_bytecode = True
import contextlib
import copy
import gzip
import hashlib
import io
import importlib.util
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

SOURCE = Path(__file__).with_name('preserve_native_conagua_failure_v4.py')
spec = importlib.util.spec_from_file_location('preserver_fixture', SOURCE)
p = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p)


class ArchiveTests(unittest.TestCase):
    def setUp(self):
        self.stack = contextlib.ExitStack()
        self.addCleanup(self.stack.close)
        self.tmp = Path(self.stack.enter_context(tempfile.TemporaryDirectory()))
        self.cloud = self.tmp/'repo/verification/cloud'; (self.cloud/'evidence').mkdir(parents=True)
        self.project = self.tmp/'native/project'; self.output = self.tmp/'native/output'; self.attempt = self.tmp/'native/attempt'
        for root in (self.project, self.output, self.attempt):
            root.mkdir(parents=True)
        self.launch = self.cloud/'launch.json'; self.auditor = self.cloud/'auditor.py'; self.auditor.write_text('fake auditor bytes')
        for name, value in {'CLOUD': self.cloud, 'PROJECT': self.project, 'OUTPUT': self.output,
                            'ATTEMPT': self.attempt, 'LAUNCH': self.launch, 'AUDITOR': self.auditor,
                            'AUDITOR_SHA': p.sha(self.auditor), 'FIXED_CONTROLS': {}}.items():
            self.stack.enter_context(patch.object(p, name, value))
        self.stack.enter_context(patch('subprocess.Popen', side_effect=AssertionError('process forbidden')))
        self.stack.enter_context(patch('os.system', side_effect=AssertionError('process forbidden')))
        self.stack.enter_context(patch('fcntl.flock', side_effect=AssertionError('lock forbidden')))
        for name in ('subprocess.run', 'subprocess.call', 'subprocess.check_call', 'subprocess.check_output',
                     'os.fork', 'os.forkpty', 'os.posix_spawn', 'os.posix_spawnp', 'os.execv', 'os.execve',
                     'os.kill', 'os.killpg', 'os.waitpid', 'fcntl.lockf', 'socket.socket', 'socket.create_connection'):
            self.stack.enter_context(patch(name, side_effect=AssertionError('process/network/lock forbidden')))
        original_open = Path.open
        def guarded_open(path, *args, **kwargs):
            # Root-source digest and temporary synthetic files are the only byte reads.
            if not path.is_relative_to(self.tmp) and path != SOURCE:
                raise AssertionError('nonfixture path access: ' + str(path))
            return original_open(path, *args, **kwargs)
        self.stack.enter_context(patch.object(Path, 'open', guarded_open))
        raw_open = os.open
        def guarded_fd(path, flags, *args, **kwargs):
            if kwargs.get('dir_fd') is None:
                q = Path(path)
                if not q.is_relative_to(self.tmp) and q != SOURCE:
                    raise AssertionError('nonfixture fd read: ' + str(q))
            else:
                if Path(path).name != str(path):
                    raise AssertionError('unsafe fixture relative write')
            return raw_open(path, flags, *args, **kwargs)
        self.stack.enter_context(patch('os.open', guarded_fd))
        self.make_fixture()

    def save(self, path, row):
        path.write_text(json.dumps(row, sort_keys=True)+'\n')
        return {'path': str(path), 'sha256': p.sha(path)}

    def ref(self, key, row):
        old = self.refs[key]
        self.refs[key] = self.save(Path(old['path']), row)
        p.FAILURE_ANCHORS[key] = self.refs[key]['sha256']

    def make_fixture(self):
        root = self.cloud.parents[1]
        self.stack.enter_context(patch.object(p, 'ROOT', root))
        self.stack.enter_context(patch.object(p, 'PROOF', self.tmp/'native'))
        (self.project/'source.lean').write_text('def x := 1')
        (self.project/'artifact.olean').write_bytes(b'fake native artifact')
        (self.project/'.git').mkdir(); (self.project/'.git/config').write_text('TOKEN_VALUE_MUST_NOT_BE_ARCHIVED')
        (self.output/'build.log').write_text('fake build')
        (self.output/'freshness.log').write_text('fake freshness')
        (self.attempt/'command.log').write_text('RuntimeError: Compiler reported an admitted declaration')
        (self.attempt/'admission.json').write_text('{}')
        (self.attempt/'samples.jsonl').write_text('{}\n')
        target = self.tmp/'python3.12'; target.write_bytes(b'fake Python binary')
        alias = self.tmp/'python3'; alias.symlink_to('python3.12'); python_sha = p.sha(target)
        for name, value in {'PYTHON_ALIAS':alias, 'PYTHON_TARGET':target, 'PYTHON_SHA':python_sha}.items():
            self.stack.enter_context(patch.object(p, name, value))
        runner = self.cloud/'linux_job.py'; runner.write_text('fake runner bytes')
        worker = self.cloud/'evidence/native-core-worker-source-v1/build_native_lean_core-frozen-v1.py'; worker.parent.mkdir(); worker.write_text('fake worker bytes')
        input_map = {str(alias):python_sha, str(runner):p.sha(runner), str(worker):p.sha(worker)}
        child = [str(alias), '-I', '-B', str(worker), '--phase', 'conagua', '--repository', str(root), '--proof-root', str(self.tmp/'native'), '--output', str(self.output)]
        outputs = [str(self.output/'phase.json'), str(self.output/'artifacts.json')]
        argv = [str(alias), '-I', str(runner), '--cwd', str(root), '--evidence', str(self.attempt.parent), '--timeout', '43200', '--rss-gib', '16', '--reserve-gib', '7', '--lock', str(self.tmp/'unused-lock')]
        for name in input_map:argv += ['--input', name]
        for name in outputs:argv += ['--output', name]
        argv += ['--', *child]
        self.synthetic_argv = argv
        leader = {'pid':123, 'ppid':100, 'pgrp':123, 'start_ticks':456, 'state':'R', 'rss_bytes':0}
        artifact_data = {'files':{'project':{}, 'Kraken':{}, 'warning_log_store':{}}, 'missing_expected_files':[], 'warnings_and_errors':copy.deepcopy(p.EXPECTED_WARNINGS)}
        artifacts = self.save(self.output/'artifacts.json', artifact_data)
        targets = ['ConAgua','ConAguaAsm','ConLeche','ConRonArena','ConRonBridge']
        commands = []
        for name, flags in [('build.log',['--no-cache','--rehash','--verbose']), ('freshness.log',['--no-cache','--no-build','--rehash'])]:
            commands.append({'argv':[str(alias),'-I','-B',str(self.project/'scripts/lake'),*flags,'build',*targets], 'cwd':str(self.project), 'exit_code':0, 'log':name, 'log_sha256':p.sha(self.output/name)})
        phase = self.save(self.output/'phase.json', {'schema':1, 'phase':'conagua', 'status':'failed', 'error':p.FAILURE_ERROR,
            'artifact_inventory_sha256':artifacts['sha256'], 'commands':commands, 'expected_targets':targets,
            'worker_sha256':p.sha(worker), 'runner':{'parent_pid':100, 'runner_sha256':p.sha(runner), 'reserve_gib':7.0, 'rss_gib':16.0, 'timeout_seconds':43200.0}, **p.FLAGS})
        inputs = {str(target if Path(name)==alias else Path(name)):value for name,value in input_map.items()}
        base = {'schema':1, 'started_utc':'2026-12-04T09:00:00Z', 'status':'not_started', 'exit_code':None, 'failure':None,
                'command':child, 'cwd':str(root), 'expected_outputs':outputs, 'inputs':inputs, 'runner_sha256':p.sha(runner),
                'executable':{'path':str(target), 'sha256':python_sha}, 'policy':{'rss_cap_bytes':16*1024**3, 'reserve_bytes':7*1024**3, 'timeout_seconds':43200.0, 'sampling_seconds':0.1}, **p.FLAGS}
        self.save(self.attempt/'request.json', base)
        receipt = self.save(self.attempt/'receipt.json', {**base, 'status':'command_failed', 'exit_code':1, 'failure':'RuntimeError: nonzero command exit',
            'finished_utc':'2026-12-04T10:00:00Z', 'leader':leader,
            'evidence_files':{name:p.sha(self.attempt/name) for name in ('request.json','admission.json','samples.jsonl','command.log')}})
        plan = self.save(self.cloud/'plan.json', {'synthetic':True}); review = self.save(self.cloud/'review.json', {'synthetic':True})
        launch = self.save(self.launch, {'command_argv':argv, 'original_plan':plan, 'source_review':review, 'review_refs':{}, 'command_inputs_sha256':input_map})
        self.stack.enter_context(patch.object(p, 'LAUNCH_SHA', launch['sha256']))
        outer_log = self.cloud/'outer.log'; outer_log.write_text('fake failed outer log')
        outcome = {'schema':'native_conagua_default_actual_outer_outcome_v1', 'started_utc':'2026-12-04T09:00:00Z',
                   'finished_utc':'2026-12-04T10:00:00Z', 'outer_exit_code':1, 'command_argv':argv, 'outer_log':str(outer_log), **p.FLAGS}
        diagnosis = {'schema':'native_conagua_default_failure_root_observation_v1', 'status':'failed_on_upstream_admitted_declarations',
            'outer_exit_code':1, 'outer_session_id':2970, 'phase_error':p.FAILURE_ERROR, 'receipt_path':receipt['path'], 'receipt':{'sha256':receipt['sha256']},
            'build_and_no_build_freshness_exit_codes':[0,0], 'missing_expected_files':[], 'warnings':copy.deepcopy(p.EXPECTED_WARNINGS),
            'artifact_inventory_file_counts':{'project':0,'Kraken':0,'warning_log_store':0}, 'artifact_inventory_bytes':{'project':0,'Kraken':0,'warning_log_store':0},
            'references':{}, 'snapshots':{}, **p.FAILURE_FLAGS}
        self.refs = {'receipt':receipt,'phase':phase,'artifacts':artifacts,
            'root_failure_observation':self.save(self.cloud/'failure-diagnosis.json',diagnosis),
            'outer_log':{'path':str(outer_log),'sha256':p.sha(outer_log)},
            'build_log':{'path':str(self.output/'build.log'),'sha256':p.sha(self.output/'build.log')},
            'freshness_log':{'path':str(self.output/'freshness.log'),'sha256':p.sha(self.output/'freshness.log')},
            'worker_command_log':{'path':str(self.attempt/'command.log'),'sha256':p.sha(self.attempt/'command.log')},
            'outer_outcome':self.save(self.cloud/'outcome.json',outcome),
            'outer_collection':self.save(self.cloud/'collection.json',{'schema':'native_conagua_default_actual_outer_session_collection_v1',
                'session_id':2970,'recorded_utc':'2026-12-04T10:00:01Z','tool':'write_stdin','arguments':{'session_id':2970},
                'tool_result':{'exit_code':1,'output':json.dumps(outcome)},**p.FLAGS}),
            'preflight':self.save(self.cloud/'preflight.json',{'schema':'native_conagua_default_actual_launch_preflight_v1',
                'recorded_utc':'2026-12-04T08:59:00Z','command_argv':argv,**p.FLAGS}),
            'group_absence':self.save(self.cloud/'absence.json',{'schema':'native_conagua_post_terminal_group_absence_v1','receipt':receipt,'leader':leader,
                'started_utc':'2026-12-04T10:01:00Z','finished_utc':'2026-12-04T10:02:00Z','members':[],'errors':[],'observations':[],'disappeared':[],**p.FLAGS})}
        self.stack.enter_context(patch.object(p,'FAILURE_ANCHORS',{k:r['sha256'] for k,r in self.refs.items()}))
        self.request = {'schema':'native_conagua_failed_attempt_preservation_request_v4',
            'authorization':'root_authorized_readonly_failed_attempt_after_collected_exit1_and_group_absence',
            'preserver_sha256':p.sha(SOURCE),'references':self.refs,'extra_controls':{},
            'output_directory':str(self.cloud/'evidence/native-conagua-default-failure-preservation-v4'),**p.FAILURE_FLAGS}

    def run_fixture(self):
        ref = self.save(self.cloud/'request.json', self.request)
        return p.run(Path(ref['path']), ref['sha256'])

    def test_complete_roundtrip_git_exclusion_and_no_resume(self):
        ref = self.run_fixture(); record = p.read(ref['path'])
        self.assertFalse(record['byte_complete_Git_archive_claimed'])
        self.assertEqual(record['git_metadata_nodes_hashed_not_copied'], 2)
        before = p.read(record['inventory_before']['path']); after = p.read(record['inventory_after']['path'])
        self.assertEqual(before, after)
        with tarfile.open(record['archive']['path'], 'r:gz') as tar:
            for member in tar:
                self.assertNotIn('.git', Path(member.name).parts)
                if member.isfile():
                    self.assertNotIn(b'TOKEN_VALUE_MUST_NOT_BE_ARCHIVED', tar.extractfile(member).read())
        with self.assertRaisesRegex(ValueError, 'no resume'):
            self.run_fixture()

    def test_missing_authorization_refuses_before_tree_read(self):
        self.request['authorization'] = 'active'
        with patch.object(p, 'inventory', side_effect=AssertionError('tree read too early')):
            with self.assertRaisesRegex(ValueError, 'failed-attempt'):
                self.run_fixture()

    def test_unanchored_spec_refuses(self):
        with self.assertRaises(ValueError):
            p.run(self.cloud/'missing', None)

    def test_nonzero_outer_exit_refuses(self):
        row = p.read(self.refs['outer_collection']['path']); row['tool_result']['exit_code'] = 0
        self.ref('outer_collection', row)
        with self.assertRaisesRegex(ValueError, 'exit differs'):
            self.run_fixture()

    def test_wrong_session_refuses(self):
        row = p.read(self.refs['outer_collection']['path']); row['arguments']['session_id'] = 1
        self.ref('outer_collection', row)
        with self.assertRaises(ValueError):
            self.run_fixture()

    def test_group_observation_refuses(self):
        row = p.read(self.refs['group_absence']['path']); row['observations'] = [{'pgrp': 123}]
        self.ref('group_absence', row)
        with self.assertRaisesRegex(ValueError, 'observation fields'):
            self.run_fixture()

    def test_timezone_order_checked(self):
        row = p.read(self.refs['group_absence']['path']); row['started_utc'] = '2026-12-04T11:01:00+02:00'
        self.ref('group_absence', row)
        with self.assertRaisesRegex(ValueError, 'UTC timestamp'):
            self.run_fixture()

    def test_root_failure_diagnosis_wrong_anchor_refuses(self):
        row = p.read(self.refs['root_failure_observation']['path']); row['receipt']['sha256'] = '0'*64
        self.ref('root_failure_observation',row)
        with self.assertRaisesRegex(ValueError,'root diagnostic'):
            self.run_fixture()

    def test_changed_raw_log_refuses(self):
        (self.attempt/'command.log').write_text('modified')
        with self.assertRaisesRegex(ValueError, 'anchored bytes'):
            self.run_fixture()

    def test_unlisted_attempt_file_refuses(self):
        (self.attempt/'unlisted').write_text('x')
        with self.assertRaisesRegex(ValueError, 'attempt membership'):
            self.run_fixture()

    def test_changed_worker_log_refuses(self):
        (self.output/'build.log').write_text('modified')
        with self.assertRaisesRegex(ValueError, 'anchored bytes'):
            self.run_fixture()

    def test_external_tree_alias_refuses(self):
        outside = self.tmp/'outside'; outside.write_text('x')
        (self.project/'alias').symlink_to(outside)
        with self.assertRaisesRegex(ValueError, 'alias escapes'):
            self.run_fixture()

    def test_internal_alias_and_hardlink_roundtrip(self):
        (self.project/'alias').symlink_to('source.lean')
        (self.project/'hardlink').hardlink_to(self.project/'source.lean')
        self.assertTrue(self.run_fixture())

    def test_special_node_refuses_without_open(self):
        os.mkfifo(self.project/'fifo')
        with self.assertRaisesRegex(ValueError, 'special node'):
            self.run_fixture()

    def test_late_original_mutation_refuses(self):
        original = p.readback
        def changed(*args):
            out = original(*args); (self.project/'source.lean').write_text('changed after archive'); return out
        with patch.object(p, 'readback', changed):
            with self.assertRaisesRegex(ValueError, 'identities changed'):
                self.run_fixture()

    def test_late_new_entry_refuses(self):
        original = p.readback
        def changed(*args):
            out = original(*args); (self.project/'new').write_text('late'); return out
        with patch.object(p, 'readback', changed):
            with self.assertRaisesRegex(ValueError, 'identities changed'):
                self.run_fixture()

    def test_split_stream_roundtrip_and_unchanged_original(self):
        directory = self.tmp/'split-out'
        outputs = p.Outputs(directory, p.ancestry([directory]))
        target = directory/'archive'; outputs.bytes(target, bytes(range(256))*20)
        before = p.identity(target)
        ref = p.split_archive(target, outputs, limit=1024)
        record = p.read(ref['path'])
        self.assertEqual(len(record['parts_in_concatenation_order']), 5)
        self.assertEqual(record['concatenation_sha256'], p.sha(target))
        self.assertEqual(p.identity(target), before)

    def test_large_archive_split_keeps_original_and_specific_ignore(self):
        with patch.object(p, 'SPLIT_THRESHOLD', 1):
            ref = self.run_fixture()
        record = p.read(ref['path'])
        self.assertIsNotNone(record['transport_parts'])
        self.assertTrue(Path(record['archive']['path']).is_file())
        self.assertEqual((Path(ref['path']).parent/'.gitignore').read_text(), '/whole-native-generation.tar.gz\n')


class PeerRegressionTests(unittest.TestCase):
    setUp = ArchiveTests.setUp
    save = ArchiveTests.save
    ref = ArchiveTests.ref
    make_fixture = ArchiveTests.make_fixture
    run_fixture = ArchiveTests.run_fixture

    def test_01_git_payload_hardlink_rejected_before_write(self):
        (self.project/'leaked-config').hardlink_to(self.project/'.git/config')
        with self.assertRaisesRegex(ValueError, 'Git/payload inode sharing'):
            self.run_fixture()
        self.assertFalse(Path(self.request['output_directory']).exists())

    def test_02_external_hardlink_owner_rejected(self):
        outside = self.tmp/'outside-owner'; outside.write_bytes(b'synthetic external bytes')
        (self.project/'external-hardlink').hardlink_to(outside)
        with self.assertRaisesRegex(ValueError, 'external hardlink'):
            self.run_fixture()

    def test_03_alias_into_excluded_git_rejected(self):
        (self.project/'required-artifact-alias').symlink_to('.git/config')
        with self.assertRaisesRegex(ValueError, 'excluded Git'):
            self.run_fixture()

    def test_04_equal_bytes_false_tar_hardlink_rejected(self):
        (self.project/'zz-independent').write_bytes((self.project/'source.lean').read_bytes())
        original = tarfile.TarFile.gettarinfo
        def changed(tar, name=None, arcname=None, fileobj=None):
            info = original(tar, name, arcname, fileobj)
            if arcname == 'native/source-and-build/zz-independent':
                info.type, info.size, info.linkname = tarfile.LNKTYPE, 0, 'native/source-and-build/source.lean'
            return info
        with patch.object(tarfile.TarFile, 'gettarinfo', changed):
            with self.assertRaisesRegex(ValueError, 'false archive hardlink'):
                self.run_fixture()

    def test_05_output_ancestor_alias_refuses_without_original_write(self):
        evidence = self.cloud/'evidence'; evidence.rename(self.tmp/'preserved-fixture-evidence'); evidence.symlink_to(self.project, target_is_directory=True)
        before = set(self.project.rglob('*'))
        with self.assertRaisesRegex(ValueError, 'real directory ancestry'):
            self.run_fixture()
        self.assertEqual(set(self.project.rglob('*')), before)

    def test_06_input_ancestor_alias_rejected(self):
        alias = self.tmp/'input-alias'; alias.symlink_to(self.tmp/'native', target_is_directory=True)
        with patch.object(p, 'PROJECT', alias/'project'):
            phase = p.read(self.refs['phase']['path'])
            for command in phase['commands']:
                command['argv'][3] = str(p.PROJECT/'scripts/lake'); command['cwd'] = str(p.PROJECT)
            self.ref('phase',phase)
            with self.assertRaisesRegex(ValueError, 'real directory ancestry'):
                self.run_fixture()

    def test_07_archive_changed_after_readback_rejected(self):
        original = p.readback
        def corrupt(path, *args):
            answer = original(path, *args); path.chmod(0o644); path.write_bytes(b'NOT A GZIP OR TAR ARCHIVE'); return answer
        with patch.object(p, 'readback', corrupt):
            with self.assertRaisesRegex(ValueError, 'retained output changed'):
                self.run_fixture()
        self.assertFalse((Path(self.request['output_directory'])/'archive-manifest.json').exists())

    def test_08_inventory_sidecar_changed_after_readback_rejected(self):
        original = p.readback
        def corrupt(path, before, before_ref):
            answer = original(path, before, before_ref)
            target = Path(before_ref['path']); target.chmod(0o644); target.write_text('{}\n'); return answer
        with patch.object(p, 'readback', corrupt):
            with self.assertRaisesRegex(ValueError, 'retained output changed'):
                self.run_fixture()

    def test_09_malformed_scan_identities_rejected(self):
        scan = p.read(self.refs['group_absence']['path']); scan['observations'] = [{'pgrp': '123'}]
        scan['disappeared'] = [False, {'not': 'a pid'}]; self.ref('group_absence', scan)
        with self.assertRaises(ValueError):
            self.run_fixture()

    def test_10_raw_stat_identity_disagreement_rejected(self):
        fields = ['S', '100', '123'] + ['0']*17; fields[19] = '456'
        scan = p.read(self.refs['group_absence']['path'])
        scan['observations'] = [{'pid': 123, 'pgrp': 999, 'start_ticks': 456, 'state': 'S',
                                 'raw_stat': '123 (synthetic) '+' '.join(fields)}]
        self.ref('group_absence', scan)
        with self.assertRaisesRegex(ValueError, 'raw stat identity'):
            self.run_fixture()

    def test_11_outer_schema_flags_bool_exit_rejected(self):
        outcome = p.read(self.refs['outer_outcome']['path'])
        outcome.update(schema='WRONG_SCHEMA', outer_exit_code=False, proof_acceptance=True, full_port_complete=True)
        self.ref('outer_outcome', outcome)
        collection = p.read(self.refs['outer_collection']['path']); collection['tool_result']['output'] = json.dumps(outcome)
        self.ref('outer_collection', collection)
        with self.assertRaisesRegex(ValueError, 'outer/preflight schema'):
            self.run_fixture()

    def test_12_exponent_overflow_rejected(self):
        with self.assertRaisesRegex(ValueError, 'nonfinite JSON float'):
            p.strict_json('{"unused":1e999}')

    def test_13_hash_bound_scan_cannot_be_parsed_from_other_buffer(self):
        scan_path = Path(self.refs['group_absence']['path']); bad = p.read(scan_path)
        bad['members'] = [{'pgrp': 123}]; bad['observations'] = [{'pgrp': 123}]
        self.ref('group_absence', bad)
        original_read, used = p.read, []
        def transient(path):
            if Path(path) == scan_path and not used:
                used.append(True); anchored = scan_path.read_bytes(); good = copy.deepcopy(bad)
                good['members'] = good['observations'] = []; scan_path.write_text(json.dumps(good))
                value = original_read(path); scan_path.write_bytes(anchored); return value
            return original_read(path)
        with patch.object(p, 'read', transient):
            with self.assertRaisesRegex(ValueError, 'members/errors'):
                self.run_fixture()
        self.assertEqual(used, [])

    def test_known_python_alias_retains_target_and_identity(self):
        result = p.read(self.run_fixture()['path'])
        before = p.read(result['inventory_before']['path']); entries = {row['original_path']:row for row in before['entries'].values()}
        self.assertEqual(entries[str(p.PYTHON_ALIAS)]['kind'],'symlink')
        self.assertEqual(entries[str(p.PYTHON_TARGET)]['sha256'],p.PYTHON_SHA)

    def test_unknown_control_alias_rejected(self):
        target = self.tmp/'target'; target.write_bytes(b'fake')
        alias = self.cloud/'alias.json'; alias.symlink_to(target)
        self.request['extra_controls'][str(alias)] = p.sha(target)
        with self.assertRaisesRegex(ValueError, 'unknown control'):
            self.run_fixture()

    def test_late_output_added_rejected(self):
        original = p.readback
        def changed(path, *args):
            answer = original(path, *args); (path.parent/'unlisted').write_bytes(b'late'); return answer
        with patch.object(p, 'readback', changed):
            with self.assertRaisesRegex(ValueError, 'output membership'):
                self.run_fixture()

    def test_late_archive_hardlink_rejected(self):
        original = p.readback
        def changed(path, *args):
            answer = original(path, *args); (self.tmp/'outside-archive-link').hardlink_to(path); return answer
        with patch.object(p, 'readback', changed):
            with self.assertRaisesRegex(ValueError, 'exclusive output'):
                self.run_fixture()

    def test_late_same_byte_output_inode_replacement_rejected(self):
        original = p.readback
        def changed(path, *args):
            answer = original(path, *args); raw = path.read_bytes(); path.unlink(); path.write_bytes(raw); path.chmod(0o444); return answer
        with patch.object(p, 'readback', changed):
            with self.assertRaisesRegex(ValueError, 'retained output'):
                self.run_fixture()

    def test_native_collection_keeps_incidental_tool_fields(self):
        row = p.read(self.refs['outer_collection']['path']); row['arguments'].update(chars='',yield_time_ms=1000)
        row['tool_result'].update(chunk_id='synthetic',wall_time_seconds=0.01)
        self.ref('outer_collection',row)
        self.assertTrue(self.run_fixture())

    def test_duplicate_control_path_not_duplicate_inode_owner(self):
        original = self.project/'source.lean'; self.request['extra_controls'][str(original)] = p.sha(original)
        result = p.read(self.run_fixture()['path']); before = p.read(result['inventory_before']['path'])
        self.assertEqual(sum(row['original_path'] == str(original) for row in before['entries'].values()), 1)

    def test_part_changed_after_verified_concatenation_rejected(self):
        original = p.split_archive
        def changed(*args, **kwargs):
            answer = original(*args, **kwargs); row = p.read(answer['path'])['parts_in_concatenation_order'][0]
            target = Path(row['path']); target.chmod(0o644); target.write_bytes(b'changed'); return answer
        with patch.object(p, 'SPLIT_THRESHOLD', 1), patch.object(p, 'split_archive', changed):
            with self.assertRaisesRegex(ValueError, 'retained output'):
                self.run_fixture()

    def test_output_changed_at_manifest_save_boundary_rejected(self):
        original = p.Outputs.save
        def changed(outputs, path, row):
            answer = original(outputs, path, row)
            if path.name == 'archive-manifest.json':
                target = outputs.destination/'inventory-after.json'; target.chmod(0o644); target.write_text('{}')
            return answer
        with patch.object(p.Outputs, 'save', changed):
            with self.assertRaisesRegex(ValueError, 'retained output'):
                self.run_fixture()

    def test_original_changed_at_manifest_save_boundary_rejected(self):
        original = p.Outputs.save
        def changed(outputs, path, row):
            answer = original(outputs, path, row)
            if path.name == 'archive-manifest.json':
                (self.project/'source.lean').write_text('late original change')
            return answer
        with patch.object(p.Outputs, 'save', changed):
            with self.assertRaisesRegex(ValueError, 'originals changed at publication'):
                self.run_fixture()

    def test_preserved_hardlink_cannot_be_silently_expanded(self):
        (self.project/'z-last').hardlink_to(self.project/'source.lean')
        original = tarfile.TarFile.gettarinfo
        def changed(tar, name=None, arcname=None, fileobj=None):
            info = original(tar, name, arcname, fileobj)
            if arcname == 'native/source-and-build/z-last':
                info.type, info.size, info.linkname = tarfile.REGTYPE, (self.project/'source.lean').stat().st_size, ''
            return info
        with patch.object(tarfile.TarFile, 'gettarinfo', changed):
            with self.assertRaisesRegex(ValueError, 'hardlink topology'):
                self.run_fixture()

    def test_same_byte_control_inode_replacement_rejected(self):
        original = p.readback
        def changed(path, *args):
            answer = original(path, *args)
            target = Path(self.refs['group_absence']['path']); raw = target.read_bytes(); target.unlink(); target.write_bytes(raw)
            return answer
        with patch.object(p, 'readback', changed):
            with self.assertRaises(ValueError):
                self.run_fixture()


class ArchiveEnvelopeTests(unittest.TestCase):
    setUp = ArchiveTests.setUp
    save = ArchiveTests.save
    ref = ArchiveTests.ref
    make_fixture = ArchiveTests.make_fixture
    run_fixture = ArchiveTests.run_fixture

    def mutate_writer(self, callback):
        original = p.write_archive
        def changed(path, before, before_ref, output_stream=None):
            original(path,before,before_ref,output_stream)
            callback(path,output_stream)
        return patch.object(p,'write_archive',changed)

    def rewrite_tar(self, transform):
        def change(path, stream):
            stream.flush(); original = gzip.decompress(path.read_bytes())
            stream.seek(0); stream.truncate()
            with gzip.GzipFile(filename='',mode='wb',fileobj=stream,compresslevel=1,mtime=0) as zipped:
                zipped.write(transform(original))
            stream.flush()
        return self.mutate_writer(change)

    def test_actual_six_field_leader_positive(self):
        receipt = p.read(self.refs['receipt']['path'])
        self.assertEqual(set(receipt['leader']), {'pid','state','ppid','pgrp','start_ticks','rss_bytes'})
        result = p.read(self.run_fixture()['path'])
        self.assertEqual(result['original_outer_exit_code'],1)
        for name in p.FAILURE_FLAGS:self.assertIs(result[name],False)
        self.assertTrue(result['readback']['gzip_crc_isize_and_physical_eof_verified'])

    def test_missing_runner_leader_fields_refused(self):
        leader = p.read(self.refs['receipt']['path'])['leader']; leader.pop('state'); leader.pop('rss_bytes')
        with self.assertRaisesRegex(ValueError,'leader fields'):
            p.leader_gate(leader)

    def test_gzip_truncated_trailer_refused(self):
        def change(path, stream):stream.seek(-8,os.SEEK_END);stream.truncate()
        with self.mutate_writer(change):
            with self.assertRaisesRegex(ValueError,'truncated gzip'):
                self.run_fixture()

    def test_gzip_corrupt_crc_refused(self):
        def change(path, stream):stream.seek(-8,os.SEEK_END);stream.write(b'BAD!');stream.seek(0,os.SEEK_END)
        with self.mutate_writer(change):
            with self.assertRaisesRegex(ValueError,'gzip checksum'):
                self.run_fixture()

    def test_appended_second_gzip_member_refused(self):
        extra = io.BytesIO()
        with tarfile.open(fileobj=extra,mode='w') as tar:
            info = tarfile.TarInfo('UNLISTED-TRAILING-PAYLOAD');body=b'synthetic trailing payload';info.size=len(body);tar.addfile(info,io.BytesIO(body))
        def change(path, stream):stream.write(gzip.compress(extra.getvalue(),mtime=0))
        with self.mutate_writer(change):
            with self.assertRaisesRegex(ValueError,'additional gzip member'):
                self.run_fixture()

    def test_embedded_inventory_metadata_refused(self):
        original = tarfile.TarFile.gettarinfo
        def change(tar,name=None,arcname=None,fileobj=None):
            info = original(tar,name,arcname,fileobj)
            if arcname=='preservation/inventory-before.json':info.mode,info.uid,info.gid,info.mtime=0o777,info.uid+1,info.gid+1,1
            return info
        with patch.object(tarfile.TarFile,'gettarinfo',change):
            with self.assertRaisesRegex(ValueError,'embedded inventory metadata'):
                self.run_fixture()

    def test_gzip_corrupt_isize_refused(self):
        def change(path,stream):stream.seek(-4,os.SEEK_END);stream.write(b'BAD!');stream.seek(0,os.SEEK_END)
        with self.mutate_writer(change):
            with self.assertRaisesRegex(ValueError,'gzip checksum'):
                self.run_fixture()

    def test_nonzero_compressed_trailer_refused(self):
        with self.mutate_writer(lambda path,stream:stream.write(b'EXTRA')):
            with self.assertRaisesRegex(ValueError,'trailing compressed'):
                self.run_fixture()

    def test_uncompressed_trailing_payload_refused(self):
        with self.rewrite_tar(lambda raw:raw+b'UNLISTED'):
            with self.assertRaisesRegex(ValueError,'trailing tar payload'):
                self.run_fixture()

    def test_extra_zero_tar_records_refused(self):
        with self.rewrite_tar(lambda raw:raw+bytes(10240)):
            with self.assertRaisesRegex(ValueError,'padding length'):
                self.run_fixture()

    def test_truncated_tar_padding_refused(self):
        with self.rewrite_tar(lambda raw:raw[:-1]):
            with self.assertRaisesRegex(ValueError,'padding length'):
                self.run_fixture()

    def test_nonzero_member_padding_refused(self):
        def change(raw):
            with tarfile.open(fileobj=io.BytesIO(raw),mode='r:') as tar:
                item=tar.getmember('native/source-and-build/source.lean');position=item.offset_data+item.size
            return raw[:position]+b'X'+raw[position+1:]
        with self.rewrite_tar(change):
            with self.assertRaisesRegex(ValueError,'member padding'):
                self.run_fixture()

    def test_bounded_reader_on_compressible_payload(self):
        with (self.project/'large-zeros').open('wb') as out:
            for _ in range(8):out.write(bytes(1024**2))
        maxima=[]; original=p.StrictGzipReader.pump
        def tracked(reader):
            answer=original(reader);maxima.append(len(reader.buffer));return answer
        with patch.object(p.StrictGzipReader,'pump',tracked):
            self.run_fixture()
        self.assertLessEqual(max(maxima),2*p.StrictGzipReader.CHUNK)

    def test_success_receipt_cannot_replace_failure(self):
        row=p.read(self.refs['receipt']['path']);row.update(status='command_passed_not_proof_accepted',exit_code=0,failure=None)
        self.ref('receipt',row)
        scan=p.read(self.refs['group_absence']['path']);scan['receipt']=self.refs['receipt'];self.ref('group_absence',scan)
        with self.assertRaisesRegex(ValueError,'exact recorded failure'):
            self.run_fixture()

    def test_failed_receipt_cannot_claim_output_hashes(self):
        row=p.read(self.refs['receipt']['path']);row['outputs']={self.refs[k]['path']:self.refs[k]['sha256'] for k in ('phase','artifacts')}
        self.ref('receipt',row);scan=p.read(self.refs['group_absence']['path']);scan['receipt']=self.refs['receipt'];self.ref('group_absence',scan)
        with self.assertRaisesRegex(ValueError,'does not attest'):
            self.run_fixture()

    def test_fabricated_final_memory_refused(self):
        (self.attempt/'final-memory.json').write_text('{}')
        with self.assertRaisesRegex(ValueError,'attempt membership'):
            self.run_fixture()

    def test_boolean_child_exit_not_integer_zero(self):
        row=p.read(self.refs['phase']['path']);row['commands'][0]['exit_code']=False;self.ref('phase',row)
        with self.assertRaisesRegex(ValueError,'primitive integer'):
            self.run_fixture()

    def test_success_audit_reference_not_allowed(self):
        self.refs['strict_audit']={'path':str(self.cloud/'fake-report.json'),'sha256':'0'*64}
        with self.assertRaisesRegex(ValueError,'failure packet incomplete'):
            self.run_fixture()

    def add_artifact_claim(self, wrong_inode=False):
        path=self.project/'.lake/build/ir/Claimed.c';path.parent.mkdir(parents=True);path.write_bytes(b'fake compiled artifact')
        meta=p.metadata(path)
        record={'bytes':meta['size'],'sha256':p.sha(path),'stat':[meta[k] for k in ('dev','ino','mode','size','mtime_ns','ctime_ns')]}
        if wrong_inode:record['stat'][1]+=1
        artifacts=p.read(self.refs['artifacts']['path']);artifacts['files']['project']['ir/Claimed.c']=record;self.ref('artifacts',artifacts)
        phase=p.read(self.refs['phase']['path']);phase['artifact_inventory_sha256']=self.refs['artifacts']['sha256'];self.ref('phase',phase)
        diagnosis=p.read(self.refs['root_failure_observation']['path']);diagnosis['artifact_inventory_file_counts']['project']=1
        diagnosis['artifact_inventory_bytes']['project']=meta['size'];self.ref('root_failure_observation',diagnosis)

    def test_recorded_artifact_claim_matches_original_bytes_identity(self):
        self.add_artifact_claim()
        self.assertTrue(self.run_fixture())

    def test_recorded_artifact_wrong_inode_refused_before_write(self):
        self.add_artifact_claim(wrong_inode=True)
        with self.assertRaisesRegex(ValueError,'recorded artifact bytes/identity'):
            self.run_fixture()
        self.assertFalse(Path(self.request['output_directory']).exists())

    def test_archive_owner_name_cannot_override_numeric_owner(self):
        original=tarfile.TarInfo.tobuf
        def changed(info,*args,**kwargs):
            old=info.uname
            try:
                if info.name=='native/source-and-build/source.lean':info.uname='unlisted-owner'
                return original(info,*args,**kwargs)
            finally:info.uname=old
        with patch.object(tarfile.TarInfo,'tobuf',changed):
            with self.assertRaisesRegex(ValueError,'owner names'):
                self.run_fixture()


class SourceScopeTests(unittest.TestCase):
    setUp = ArchiveTests.setUp
    save = ArchiveTests.save
    ref = ArchiveTests.ref
    make_fixture = ArchiveTests.make_fixture
    run_fixture = ArchiveTests.run_fixture

    def forbidden(self, relative='native-tools/lean/lib/forbidden.json'):
        path=p.PROOF/relative;path.parent.mkdir(parents=True,exist_ok=True)
        raw=b'{"forbidden_synthetic_payload":true}\n';path.write_bytes(raw)
        return path,hashlib.sha256(raw).hexdigest()

    def expect_before_read(self,path,operation):
        touched=[]; original_meta=p.metadata; original_open=os.open
        def meta(target):
            if Path(target).is_relative_to(path.parent):
                touched.append(('metadata',str(target)));raise AssertionError('forbidden metadata touched')
            return original_meta(target)
        def opened(target,*args,**kwargs):
            if not isinstance(target,int) and Path(target).is_absolute() and Path(target).is_relative_to(path.parent):
                touched.append(('open',str(target)));raise AssertionError('forbidden input opened')
            return original_open(target,*args,**kwargs)
        with patch.object(p,'metadata',meta),patch('os.open',opened):
            with self.assertRaisesRegex(ValueError,'source-scope refusal|unsupported payload'):
                operation()
        self.assertEqual(touched,[])
        self.assertFalse(Path(self.request['output_directory']).exists())

    def test_extra_control_native_tool_refused_before_read(self):
        path,digest=self.forbidden();self.request['extra_controls'][str(path)]=digest
        self.expect_before_read(path,self.run_fixture)

    def test_extra_control_unrelated_generation_refused_before_read(self):
        path,digest=self.forbidden('native-core-attempts/other-generation/phase.json')
        self.request['extra_controls'][str(path)]=digest
        self.expect_before_read(path,self.run_fixture)

    def test_diagnostic_reference_refused_before_read(self):
        path,digest=self.forbidden();row=p.read(self.refs['root_failure_observation']['path'])
        row['references'][str(path)]={'sha256':digest,'bytes':path.stat().st_size};self.ref('root_failure_observation',row)
        self.expect_before_read(path,self.run_fixture)

    def test_diagnostic_snapshot_unknown_repo_directory_refused_before_read(self):
        path=self.cloud/'evidence/unrelated-generation/data.json';path.parent.mkdir();raw=b'{}';path.write_bytes(raw)
        row=p.read(self.refs['root_failure_observation']['path'])
        row['snapshots'][str(path.relative_to(p.ROOT))]={'sha256':hashlib.sha256(raw).hexdigest()};self.ref('root_failure_observation',row)
        self.expect_before_read(path,self.run_fixture)

    def update_launch(self,row):
        ref=self.save(self.launch,row)
        self.stack.enter_context(patch.object(p,'LAUNCH_SHA',ref['sha256']))

    def test_launch_review_map_refused_before_read(self):
        path,digest=self.forbidden();row=p.read(self.launch);row['review_refs'][str(path)]=digest;self.update_launch(row)
        self.expect_before_read(path,self.run_fixture)

    def test_launch_original_plan_refused_before_read(self):
        path,digest=self.forbidden('unrelated-build/original-plan.json');row=p.read(self.launch)
        row['original_plan']={'path':str(path),'sha256':digest};self.update_launch(row)
        self.expect_before_read(path,self.run_fixture)

    def test_launch_source_review_refused_before_read(self):
        path,digest=self.forbidden('unrelated-build/review.json');row=p.read(self.launch)
        row['source_review']={'path':str(path),'sha256':digest};self.update_launch(row)
        self.expect_before_read(path,self.run_fixture)

    def test_consistent_launch_and_receipt_input_maps_refused_before_read(self):
        path,digest=self.forbidden();launch=p.read(self.launch);launch['command_inputs_sha256'][str(path)]=digest
        divider=launch['command_argv'].index('--');launch['command_argv'][divider:divider]=['--input',str(path)];self.update_launch(launch)
        outcome=p.read(self.refs['outer_outcome']['path']);outcome['command_argv']=launch['command_argv'];self.ref('outer_outcome',outcome)
        collection=p.read(self.refs['outer_collection']['path']);collection['tool_result']['output']=json.dumps(outcome);self.ref('outer_collection',collection)
        preflight=p.read(self.refs['preflight']['path']);preflight['command_argv']=launch['command_argv'];self.ref('preflight',preflight)
        receipt=p.read(self.refs['receipt']['path']);receipt['inputs'][str(path)]=digest
        request=p.read(self.attempt/'request.json');request['inputs'][str(path)]=digest;request_ref=self.save(self.attempt/'request.json',request)
        receipt['evidence_files']['request.json']=request_ref['sha256'];self.ref('receipt',receipt)
        scan=p.read(self.refs['group_absence']['path']);scan['receipt']=self.refs['receipt'];self.ref('group_absence',scan)
        diagnosis=p.read(self.refs['root_failure_observation']['path']);diagnosis['receipt']['sha256']=self.refs['receipt']['sha256'];self.ref('root_failure_observation',diagnosis)
        self.expect_before_read(path,self.run_fixture)

    def test_top_level_reference_refused_before_read(self):
        path,digest=self.forbidden();self.refs['group_absence']={'path':str(path),'sha256':digest};p.FAILURE_ANCHORS['group_absence']=digest
        self.expect_before_read(path,self.run_fixture)

    def test_request_path_refused_before_read(self):
        path,digest=self.forbidden('unrelated-build/request.json')
        raw=json.dumps(self.request).encode();path.write_bytes(raw);digest=hashlib.sha256(raw).hexdigest()
        self.expect_before_read(path,lambda:p.run(path,digest))

    def test_fixed_control_map_refused_before_read(self):
        path,digest=self.forbidden()
        with patch.object(p,'FIXED_CONTROLS',{path:digest}):
            self.expect_before_read(path,self.run_fixture)

    def test_inventory_control_map_refused_before_read(self):
        path,digest=self.forbidden()
        roots={'native/source-and-build':self.project,'native/worker-output':self.output,'native/runner-attempt':self.attempt}
        self.expect_before_read(path,lambda:p.inventory(roots,{path:digest}))

    def test_known_scope_controls_and_diagnostic_snapshot_allowed(self):
        path=self.cloud/'evidence/native-conagua-failure-preserver-source-v4/additive-review.json';path.parent.mkdir()
        ref=self.save(path,{'fake_source_review':True});self.request['extra_controls'][str(path)]=ref['sha256']
        diagnostic=self.cloud/'evidence/native-conagua-default-failure-v1/artifacts.json.gz';diagnostic.parent.mkdir()
        raw=gzip.compress(b'{"fixture":true}');diagnostic.write_bytes(raw)
        row=p.read(self.refs['root_failure_observation']['path']);row['snapshots'][str(diagnostic.relative_to(p.ROOT))]={'sha256':hashlib.sha256(raw).hexdigest()}
        self.ref('root_failure_observation',row)
        self.assertTrue(self.run_fixture())

    def test_binary_payload_in_control_directory_refused_before_read(self):
        path=self.cloud/'evidence/native-conagua-failure-preserver-source-v4/unrelated.olean';path.parent.mkdir();raw=b'fake binary';path.write_bytes(raw)
        self.request['extra_controls'][str(path)]=hashlib.sha256(raw).hexdigest()
        self.expect_before_read(path,self.run_fixture)

    def test_selected_outer_log_exception_is_exact(self):
        good=p.PROOF/'cloud-bootstrap/native-conagua-default-v1.log'
        self.assertEqual(p.source_scope(good),good)
        with self.assertRaisesRegex(ValueError,'source-scope refusal'):
            p.source_scope(good.with_name('other-generation.log'))

    def test_allowed_repository_directory_alias_cannot_reach_forbidden_metadata(self):
        target,digest=self.forbidden();directory=self.cloud/'evidence/native-conagua-failure-preserver-source-v4';directory.mkdir()
        alias=directory/'redirect';alias.symlink_to(target.parent,target_is_directory=True)
        request=alias/target.name;touched=[];original=p.metadata
        def checked(path):
            if Path(path).is_relative_to(request):touched.append(str(path));raise AssertionError('descendant was inspected')
            return original(path)
        with patch.object(p,'metadata',checked):
            with self.assertRaisesRegex(ValueError,'real directory ancestry'):
                p.Observer().file(request,digest)
        self.assertEqual(touched,[])


if __name__ == '__main__':
    unittest.main()
