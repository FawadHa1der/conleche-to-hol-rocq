#!/usr/bin/env python3
"""Isolated fake failed-Main evidence for source tests, never real proof data.

The inherited helpers and producer execute Python logic only, under blocked
process creation/locks and an explicit fake runner. All new artifacts reside
under a caller-owned temporary directory. The synthetic archived generation
contains A reused from a fake partial certificate, B fake-compiled, C failed,
and D unattempted. No actual Main/native build or prefix is read.
"""
import sys
sys.dont_write_bytecode = True

import builtins
import copy
from contextlib import ExitStack, contextmanager, redirect_stdout
import hashlib
import io
import json
import os
from pathlib import Path
import stat
import tarfile
import tempfile
from unittest.mock import patch

import review_rocq_main_extension as main_review
from test_rocq_extend import GOOD_SUMMARY, put, sha
from test_review_rocq_extension_v4 import SyntheticFixture, readonly as legacy_readonly


@contextmanager
def fake_only():
    """Forbid real jobs/locks and any live native/build/resource input read."""
    original_builtin, original_io, original_os_open = builtins.open, io.open, os.open

    def allowed(file):
        if isinstance(file, (str, bytes, os.PathLike)):
            path = os.fsdecode(file)
            path = os.path.abspath(path)
            forbidden = ('/workspace/.proof-native', '/workspace/.proof-linux',
                         '/proc', '/sys/fs/cgroup')
            if any(path == root or path.startswith(root + '/') for root in forbidden):
                raise AssertionError('actual proof/resource path forbidden in fixture: ' + path)

    def opened(original):
        def guarded(file, *args, **kwargs):
            allowed(file)
            return original(file, *args, **kwargs)
        return guarded

    with ExitStack() as stack:
        stack.enter_context(patch('builtins.open', side_effect=opened(original_builtin)))
        stack.enter_context(patch('io.open', side_effect=opened(original_io)))
        stack.enter_context(patch('os.open', side_effect=opened(original_os_open)))
        for target in ('subprocess.Popen', 'subprocess.run', 'subprocess.call',
                       'subprocess.check_call', 'subprocess.check_output',
                       'os.system', 'os.fork', 'os.posix_spawn', 'os.posix_spawnp',
                       'fcntl.flock', 'linux_job.run'):
            stack.enter_context(patch(target, side_effect=AssertionError(
                'real process/proof/lock forbidden by failed-Main fixture: ' + target)))
        yield


@contextmanager
def readonly():
    """Retain old write blockers, allowing tarfile's genuinely read-only fd."""
    previous_open = os.open
    write_flags = os.O_WRONLY | os.O_RDWR | os.O_APPEND | os.O_CREAT | os.O_TRUNC | os.O_EXCL

    def open_readonly(path, flags, *args, **kwargs):
        if flags & write_flags:
            raise AssertionError('verifier descriptor write forbidden')
        return previous_open(path, flags, *args, **kwargs)

    with legacy_readonly(), patch('os.open', side_effect=open_readonly):
        yield


class DetailedSyntheticFixture(SyntheticFixture):
    """Same original source/provenance fixture, with meaningful fake raw data."""
    def receipt(self, command, cwd, inputs, outputs, log):
        if not getattr(self, '_fake_tools_initialized', False):
            # These are deliberately invalid ELF programs, only a recognizable
            # format prefix for pure classification tests. Process creation is
            # blocked; they cannot be treated as proof executables.
            for name, path in self.tools.items():
                path.write_bytes(b'\x7fELF\x02\x01\x01\x00' + b'\x00' * 8 +
                                 b'SYNTHETIC NONEXECUTABLE TEST DATA: ' + name.encode())
                path.chmod(0o755)
            self.identity['tool_sha256'] = {name: sha(path) for name, path in self.tools.items()}
            self.identity['library_sha256'] = main_review.full.fresh.libraries(self.prefix)
            put(self.origin / 'identity.json', self.identity)
            self.identitysha = sha(self.origin / 'identity.json')
            self._fake_tools_initialized = True
        return super().receipt(command, cwd, inputs, outputs, log)

    def set_policy(self, attempt, policy):
        row = main_review.full.read(attempt / 'receipt.json')
        row.update(schema=1, started_utc='2026-01-01T00:00:00+00:00',
                   finished_utc='2026-01-01T00:00:01+00:00', elapsed_seconds=1.0,
                   policy=policy, scope='command execution evidence only',
                   minimum_headroom_bytes=32 * main_review.GIB,
                   sampled_peak_group_rss_bytes=64 * 1024 ** 2,
                   children_peak_rss_kib=64 * 1024,
                   children_peak_scope='Linux cumulative child rusage for this runner process')
        pid = 900000 + self.number
        leader = {'pid': pid, 'state': 'R', 'ppid': 899999, 'pgrp': pid,
                  'start_ticks': 1000 + self.number, 'rss_bytes': 64 * 1024 ** 2}
        row['leader'] = leader
        initial_keys = ('schema', 'started_utc', 'command', 'cwd', 'runner_sha256',
                        'full_port_complete', 'proof_acceptance', 'scope', 'policy',
                        'executable', 'inputs', 'expected_outputs')
        request = {key: copy.deepcopy(row[key]) for key in initial_keys}
        request.update(status='not_started', exit_code=None, failure=None)
        put(attempt / 'request.json', request)
        memory = {'utc': '2026-01-01T00:00:00+00:00',
                  'host_total_bytes': 64 * main_review.GIB,
                  'host_available_bytes': 32 * main_review.GIB,
                  'cgroups': [{'path': '/SYNTHETIC_CGROUP_NOT_REAL',
                               'usage_bytes': 32 * main_review.GIB,
                               'limits_bytes': {'memory.max': 64 * main_review.GIB,
                                                'memory.high': None},
                               'events': {'oom': 0, 'oom_kill': 0}}],
                  'effective_headroom_bytes': 32 * main_review.GIB,
                  'scope': 'visible cgroup v2 ancestors; host ancestors outside namespace are unobservable'}
        put(attempt / 'admission.json', memory)
        put(attempt / 'final-memory.json', memory)
        (attempt / 'samples.jsonl').write_text(json.dumps(
            {'memory': memory, 'members': [leader], 'elapsed_seconds': 0.1}) + '\n')
        row['evidence_files'] = {name: sha(attempt / name) for name in
                                 ('request.json', 'command.log', 'admission.json',
                                  'final-memory.json', 'samples.jsonl')}
        put(attempt / 'receipt.json', row)

    def failed_receipt(self, command, cwd, inputs, outputs, limits):
        log = 'SYNTHETIC ONLY: first failed compiler; no proof was executed.\n'
        attempt, _ = self.receipt(command, cwd, inputs, [], log)
        self.set_policy(attempt, main_review.policy(*limits))
        request = main_review.full.read(attempt / 'request.json')
        request['expected_outputs'] = [str(path.resolve()) for path in outputs]
        put(attempt / 'request.json', request)
        row = main_review.full.read(attempt / 'receipt.json')
        row.update(status='command_failed', exit_code=1,
                   failure='RuntimeError: nonzero command exit',
                   expected_outputs=request['expected_outputs'])
        row.pop('outputs')
        (attempt / 'final-memory.json').unlink()
        row['evidence_files'] = {name: sha(attempt / name) for name in
                                 ('request.json', 'command.log', 'admission.json', 'samples.jsonl')}
        put(attempt / 'receipt.json', row)
        return attempt, row


class FailedMainFixture:
    """A complete fake two-history failed origin, plus a sealed tiny archive."""
    def __init__(self, base):
        self.base = Path(base).resolve()
        temp_root = Path(tempfile.gettempdir()).resolve()
        if not self.base.is_relative_to(temp_root) or self.base == temp_root:
            raise AssertionError('failed-Main fixtures require a distinct temporary directory')
        with fake_only():
            self._construct()

    def _construct(self):
        self.fixture = DetailedSyntheticFixture(self.base)
        self.prefix = self.fixture.prefix
        (self.fixture.origin / 'compiled/FixtureB.json').unlink()
        self.fixture.resultpath.unlink()
        self.partial_build = self.base / 'partial'
        main_review.partial.partial.prepare(self.fixture.origin, self.fixture.identitysha,
                                            self.prefix, self.partial_build, 1)

        def partial_kernel(command, cwd, evidence, inputs, outputs, *limits):
            assert Path(command[0]).name == 'coqchk'
            attempt, _ = self.fixture.receipt(command, cwd, inputs, outputs, GOOD_SUMMARY)
            self.fixture.set_policy(attempt, main_review.policy(*limits))
            return attempt, main_review.full.read(attempt / 'receipt.json')

        with patch('linux_job.run', side_effect=partial_kernel), patch.dict(os.environ, {}, clear=True):
            main_review.partial.partial.execute(self.partial_build, sha(self.partial_build / 'preflight.json'), self.prefix)
        self.partial_result = self.partial_build / 'partial-result.json'
        self.plan = copy.deepcopy(self.fixture.plan)
        self.plan.update(proof_acceptance=False, full_port_complete=False)
        for name, dependency in (('FixtureC', 'FixtureB'), ('FixtureD', 'FixtureC')):
            source = self.base / (name + '.v')
            source.write_text('(* synthetic historical source; never compiled: ' + name + ' *)\n')
            self.plan['order'].append(name)
            self.plan['modules'][name] = {'path': str(source), 'sha256': sha(source), 'imports': [dependency]}
        self.plan['targets'] = ['FixtureD']
        self.plan_path, self.pins_path = self.base / 'main-plan.json', self.base / 'main-pins.json'
        put(self.plan_path, self.plan)
        put(self.pins_path, {name: row['sha256'] for name, row in self.plan['modules'].items()})
        self.build = self.base / 'failed-main'
        self.argv = ['python3', str(main_review.CLOUD / 'rocq_extend_main_partial.py'),
                     '--partial-result', str(self.partial_result),
                     '--partial-result-sha256', sha(self.partial_result),
                     '--plan', str(self.plan_path), '--source-pins', str(self.pins_path),
                     '--prefix', str(self.prefix), '--build', str(self.build),
                     '--source-root', str(self.base)]
        self.calls = []

        def main_command(command, cwd, evidence, inputs, outputs, *limits):
            self.calls.append(list(command))
            tool = Path(command[0]).name
            if tool == 'coqdep':
                log = (' '.join(name + '.v' for name in self.plan['order']) + '\n') if '-sort' in command else \
                    ''.join(name + '.vo: ' + name + '.v ' + ' '.join(dep + '.vo' for dep in
                            self.plan['modules'][name]['imports']) + '\n' for name in self.plan['order'])
            elif tool == 'coqc' and command[-1] == 'FixtureB.v':
                log = ''
                for output in outputs:
                    output.write_text('SYNTHETIC OBJECT; NO PROOF: ' + output.name)
            elif tool == 'coqc' and command[-1] == 'FixtureC.v':
                return self.fixture.failed_receipt(command, cwd, inputs, outputs, limits)
            else:
                raise AssertionError('unexpected command after failed prefix: ' + repr(command))
            attempt, _ = self.fixture.receipt(command, cwd, inputs, outputs, log)
            self.fixture.set_policy(attempt, main_review.policy(*limits))
            return attempt, main_review.full.read(attempt / 'receipt.json')

        with patch('linux_job.run', side_effect=main_command), patch.object(sys, 'argv', self.argv[1:]), \
                patch.dict(os.environ, {}, clear=True), redirect_stdout(io.StringIO()):
            try:
                main_review.partial.main()
            except RuntimeError as exc:
                if not str(exc).startswith('compile_FixtureC failed:'):
                    raise
            else:
                raise AssertionError('fake first compiler failure was not retained')
        self.result_path = self.build / 'main-partial-extension-result.json'
        self.identity_path, self.request_path = self.build / 'identity.json', self.build / 'request.json'
        self.result = main_review.full.read(self.result_path)
        assert self.result['status'] == 'not_passed' and 'kernel_receipt' not in self.result
        assert [row['label'] for row in self.result['commands']] == [
            'coqdep_sort', 'coqdep_adjacency', 'compile_FixtureB', 'compile_FixtureC']
        self.failed_receipt = Path(self.result['commands'][-1]['receipt'])
        identity = main_review.full.read(self.identity_path)
        self.launch_path = self.base / 'reviewed-main-launch.json'
        put(self.launch_path, {'command_argv': self.argv,
            'driver_sha256': identity['driver_sha256'], 'plan_sha256': identity['plan_sha256'],
            'source_pins_sha256': identity['source_pins_sha256'],
            'partial_certificate_sha256': identity['partial_certificate_sha256'],
            'proof_acceptance': False, 'full_port_complete': False})
        self.outer_log = self.base / 'outer-main.log'
        self.outer_log.write_text('SYNTHETIC ROOT COLLECTION; NOT AN ACTUAL PROCESS\n')
        self.outer_path = self.base / 'outer-main-collection.json'
        put(self.outer_path, {'schema': 'actual_outer_session_collection_v1',
            'collected_utc': '2026-01-01T00:00:02+00:00',
            'result': {'exit_code': 1, 'output': json.dumps({
                'outer_exit_code': 1, 'request_sha256': sha(self.request_path),
                'expected_request_matches': True, 'full_port_complete': False,
                'finished_utc': '2026-01-01T00:00:01+00:00',
                'log': str(self.outer_log)})}})
        self.completed, self.failed, self.suffix, self.reused, self.frontier = (
            ['FixtureA', 'FixtureB'], 'FixtureC', ['FixtureC', 'FixtureD'], ['FixtureA'], ['FixtureB'])
        self._archive()

    @staticmethod
    def _entry(path):
        value = path.lstat()
        row = {'original_path': str(path), 'mode': value.st_mode, 'uid': value.st_uid,
               'gid': value.st_gid, 'device': value.st_dev, 'inode': value.st_ino,
               'nlink': value.st_nlink, 'mtime_ns': value.st_mtime_ns, 'ctime_ns': value.st_ctime_ns}
        if stat.S_ISDIR(value.st_mode):
            row['kind'] = 'directory'
        elif stat.S_ISREG(value.st_mode):
            row.update(kind='file', size=value.st_size, sha256=sha(path))
        else:
            raise AssertionError('base fake archive supports regular files/directories only: ' + str(path))
        return row

    def _archive(self):
        self._archive_number = getattr(self, '_archive_number', 0) + 1
        name = 'failure-preservation' if self._archive_number == 1 else 'failure-preservation-v' + str(self._archive_number)
        self.archive_root = self.base / name
        self.archive_root.mkdir()
        members = {'generation': self.build}
        members.update({'generation/' + str(path.relative_to(self.build)): path for path in self.build.rglob('*')})
        external = {Path(path) for row in self.result['commands']
                    for path in main_review.full.read(row['receipt'])['inputs']
                    if not Path(path).is_relative_to(self.build)}
        external.update(Path(row['path']) for row in self.plan['modules'].values())
        external.update((self.launch_path, self.outer_path, self.outer_log))
        members.update({'external/' + str(path).lstrip('/'): path for path in external})
        self.inventory = {'entries': {name: self._entry(path) for name, path in sorted(members.items())},
                          'synthetic_fixture_only': True}
        self.inventory_before = self.archive_root / 'inventory-before.json'
        self.inventory_after = self.archive_root / 'inventory-after.json'
        put(self.inventory_before, self.inventory)
        put(self.inventory_after, self.inventory)
        self.archive_path = self.archive_root / 'whole-failed-generation.tar.gz'
        with tarfile.open(self.archive_path, 'w:gz', format=tarfile.PAX_FORMAT, dereference=False) as archive:
            for name, path in sorted(members.items()):
                archive.add(path, arcname=name, recursive=False)
            archive.add(self.inventory_before, arcname='preservation/inventory-before.json', recursive=False)
        checked = set()
        with tarfile.open(self.archive_path, 'r:gz') as archive:
            for member in archive:
                assert member.name not in checked, member.name
                checked.add(member.name)
                if member.name == 'preservation/inventory-before.json':
                    assert member.isfile() and member.size == self.inventory_before.stat().st_size
                    with archive.extractfile(member) as stream:
                        assert hashlib.file_digest(stream, 'sha256').hexdigest() == sha(self.inventory_before)
                    continue
                expected = self.inventory['entries'][member.name]
                if expected['kind'] == 'file':
                    assert member.isfile() and member.size == expected['size'], member.name
                    with archive.extractfile(member) as stream:
                        assert hashlib.file_digest(stream, 'sha256').hexdigest() == expected['sha256'], member.name
                else:
                    assert member.isdir(), member.name
        assert checked == set(members) | {'preservation/inventory-before.json'}
        self.archive_manifest = self.archive_root / 'archive-manifest.json'
        put(self.archive_manifest, {'schema': 'whole_failed_main_generation_archive_manifest_v1',
            'archive': {'path': str(self.archive_path), 'sha256': sha(self.archive_path),
                        'bytes': self.archive_path.stat().st_size,
                        'format': 'gzip synthetic fixture, POSIX PAX tar, no symlink dereference'},
            'inventory_before': self.binding(self.inventory_before),
            'inventory_after': self.binding(self.inventory_after),
            'whole_generation_included': True, 'archive_all_regular_file_bytes_rehashed': True,
            'archive_complete_member_set_equal': True, 'before_after_byte_and_identity_inventory_equal': True,
            'proof_acceptance': False, 'full_port_complete': False,
            'certificate_issued': False, 'compiler_or_kernel_executed': False,
            'proof_lock_acquired': False, 'synthetic_fixture_only': True})
        self.spec = self.make_spec()

    def rearchive(self):
        """For adversarial tests: preserve old archive, bind a new fake archive."""
        self.result = main_review.full.read(self.result_path)
        self._archive()
        return self.spec

    @staticmethod
    def binding(path):
        return {'path': str(path), 'sha256': sha(path)}

    def make_spec(self):
        paths = {'result': self.result_path, 'identity': self.identity_path,
                 'request': self.request_path, 'launch': self.launch_path, 'outer': self.outer_path,
                 'archive_manifest': self.archive_manifest, 'inventory_before': self.inventory_before,
                 'inventory_after': self.inventory_after, 'archive': self.archive_path}
        return {'schema': 'rocq_failed_main_prefix_origin_v2', 'prefix': str(self.prefix),
                'bindings': {name: self.binding(path) for name, path in paths.items()},
                'boundary': {'completed': self.completed, 'failed': self.failed, 'suffix': self.suffix,
                             'reused': self.reused, 'frontier': self.frontier},
                'proof_acceptance': False, 'full_port_complete': False, 'usable_as_origin': False}

    def repair_working_source(self):
        """A different current C is intentional; archive and staged C stay old."""
        source = Path(self.plan['modules'][self.failed]['path'])
        source.write_text('(* SYNTHETIC REPAIR: unchanged archived/staged history *)\n')
        return source

    def put(self, path, value):
        if path.exists():
            path.chmod(0o644)
        put(path, value)

    def mutate_json(self, path, change):
        value = main_review.full.read(path)
        change(value)
        self.put(path, value)

