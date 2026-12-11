"""G04 generation-clock producer candidate; never imported by production code.

One dedicated process brackets exactly 37 ordinary compile/link requests,
then the metadata reader, then the artifact observer. Actual use needs an
externally pinned concrete plan and source review. It does not replay HOL,
activate the runtime, accept proofs, or manufacture outer tool terminals.
The unchanged linux_job runner owns all command admission and cleanup.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import signal
import stat
import sys
import time
import types

RUNNER_SHA = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
BINDER_SHA = '683c90c04d50e564ed7b0855d470ee28ed6993f763eab45bb251ba8fa1ede1f2'
CONTRACT_SHA = '2d59cd998eb5f2449b3a5aded8e559fdf41d4bd478cfadccad82928102cae084'
OBSERVER_SHA = '59f45d85893f1a9ab38194224b92a840b089b331eefcd231954a16df6eeaeb8c'
LOCK = '/workspace/.proof-linux/proof.lock'
SCOPE = 'finite_before_after_content_identity_alias_membership'
MAX_JSON = 8 * 2**20
MAX_FILE = 2 * 2**30
MAX_INPUT_OBSERVATION_BYTES = 32 * 2**20
GENERATION_SECONDS = 7200
GIB = 2**30
FALSE_FLAGS = {'execution_authorized': False, 'proof_acceptance': False,
               'full_port_complete': False}
REQUIRED_OBSERVATIONS = [
    'same_boot_id_before_after_every_job', 'same_producer_pid_start_executable',
    'CLOCK_MONOTONIC_before_first_compile', 'serial_before_after_all_39_jobs',
    'exact_complete_terminal_receipt_hashes', 'no_hidden_generation_gaps']
EVIDENCE_NAMES = ('request.json', 'admission.json', 'samples.jsonl',
                  'final-memory.json', 'command.log')
LATE_EVIDENCE_NAMES = {'receipt': 'receipt.json', 'request': 'request.json',
    'admission': 'admission.json', 'samples': 'samples.jsonl',
    'final_memory': 'final-memory.json', 'log': 'command.log'}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    require(type(raw) is bytes, 'bytes required')
    return hashlib.sha256(raw).hexdigest()


def digest(value):
    require(type(value) is str and re.fullmatch('[0-9a-f]{64}', value), 'invalid SHA256')
    return value


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=True, allow_nan=False).encode() + b'\n'


def strict_json(raw):
    require(type(raw) is bytes and 0 < len(raw) <= MAX_JSON, 'bounded JSON bytes required')
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def invalid(value):
        raise ValueError('nonfinite JSON number')
    def finite(value):
        number = float(value)
        require(math.isfinite(number), 'overflow JSON number')
        return number
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=invalid,
                      parse_float=finite)


def fields(value, names):
    require(type(value) is dict and set(value) == set(names), 'wrong closed fields')
    return value


def path_text(value):
    require(type(value) is str and value.isascii() and 0 < len(value) <= 4096,
            'bounded ASCII path required')
    path = PurePosixPath(value)
    require(value.startswith('/') and not value.startswith('//') and
            str(path) == value and '..' not in path.parts and
            not any(ord(c) < 32 or ord(c) == 127 for c in value), 'noncanonical path text')
    require(not any(PurePosixPath(root) == path or PurePosixPath(root) in path.parents
                    for root in ('/proc', '/sys', '/dev')), 'artifact in special filesystem')
    return path


def finite_time(value):
    require(type(value) in (int, float) and math.isfinite(value) and value >= 0,
            'invalid monotonic time')
    return value


def identity_fields(value):
    fields(value, ('pid', 'start_ticks', 'executable_sha256'))
    require(all(type(value[k]) is int and value[k] > 0 for k in ('pid', 'start_ticks')),
            'invalid positive producer identity')
    digest(value['executable_sha256'])
    return value


class ClockLedger:
    """Pure transition ledger. Production observations come only from _identity()."""
    def __init__(self, started, boot, identity, review_sha):
        self.started = finite_time(started)
        require(type(boot) is str and re.fullmatch(
            '[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}', boot), 'invalid boot UUID')
        self.boot = boot
        self.identity = dict(identity_fields(identity))
        self.review_sha = digest(review_sha)
        self.jobs = []
        self.pending = None
        self.failed = False
        self.last = started

    def _observation(self, now, boot, identity):
        require(not self.failed, 'generation is permanently failed')
        finite_time(now)
        require(self.last <= now and now - self.started <= GENERATION_SECONDS,
                'clock reversed or generation deadline exceeded')
        require(boot == self.boot and identity_fields(identity) == self.identity,
                'producer or boot identity changed')
        self.last = now

    def begin(self, index, now, boot, identity):
        try:
            self._observation(now, boot, identity)
            require(type(index) is int and index == len(self.jobs) < 39 and self.pending is None,
                    'nonserial, duplicate, skipped or extra job')
            self.pending = now
        except BaseException:
            self.failed = True
            raise

    def finish(self, index, now, boot, identity, receipt_raw):
        try:
            self._observation(now, boot, identity)
            require(type(index) is int and index == len(self.jobs) and self.pending is not None,
                    'job finish without exact pending start')
            receipt = strict_json(receipt_raw)
            require(receipt['status'] == 'command_passed_not_proof_accepted' and
                    type(receipt['exit_code']) is int and receipt['exit_code'] == 0 and
                    receipt['failure'] is None, 'ordinary job did not pass')
            elapsed = finite_time(receipt['elapsed_seconds'])
            require(elapsed <= now - self.pending, 'clock interval shorter than actual receipt')
            require(receipt['runner_sha256'] == RUNNER_SHA and
                    receipt['proof_acceptance'] is False and receipt['full_port_complete'] is False,
                    'wrong runner or overclaimed receipt')
            self.jobs.append({'receipt_sha256': sha(receipt_raw),
                              'started_monotonic': self.pending, 'finished_monotonic': now})
            self.pending = None
        except BaseException:
            self.failed = True
            raise

    def complete(self, now, boot, identity):
        try:
            self._observation(now, boot, identity)
            require(self.pending is None and len(self.jobs) == 39, 'incomplete full39 window')
            return {'schema': 'hol_stage2_complete_generation_clock_v1',
                    'clock': 'CLOCK_MONOTONIC', 'generation_started_monotonic': self.started,
                    'boot_id': self.boot, 'producer_identity': self.identity,
                    'source_review_sha256': self.review_sha, 'jobs': list(self.jobs)}
        except BaseException:
            self.failed = True
            raise


def _stat_key(row):
    return (row.st_dev, row.st_ino, row.st_mode, row.st_nlink,
            row.st_size, row.st_mtime_ns, row.st_ctime_ns)


def _directory_key(row):
    require(stat.S_ISDIR(row.st_mode), 'canonical directory required')
    return row.st_dev, row.st_ino, row.st_mode


def _open_parent(path):
    """Canonical anchored walk. Actual artifact aliases are deliberately refused."""
    path = path_text(path)
    require(path != PurePosixPath('/'), 'file path required')
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    parent = os.open('/', flags)
    try:
        identities = [_directory_key(os.fstat(parent))]
        for component in path.parts[1:-1]:
            before = _directory_key(os.stat(component, dir_fd=parent, follow_symlinks=False))
            child = os.open(component, flags, dir_fd=parent)
            try:
                require(_directory_key(os.fstat(child)) == before, 'directory changed during descriptor walk')
            except BaseException:
                os.close(child)
                raise
            old, parent = parent, child
            os.close(old)
            identities.append(before)
        result, parent = parent, None
        return result, path.name, identities
    finally:
        if parent is not None:
            os.close(parent)


def _recheck_parent(path, identities):
    parent, leaf, observed = _open_parent(path)
    try:
        require(observed == identities, 'canonical parent chain changed during operation')
    finally:
        os.close(parent)


def _read_file(path, maximum=MAX_FILE, retain=False):
    parent, leaf, parents = _open_parent(path)
    fd = None
    try:
        fd = os.open(leaf, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW | os.O_CLOEXEC,
                     dir_fd=parent)
        before = os.fstat(fd)
        require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and
                0 <= before.st_size <= maximum, 'bounded single-link regular artifact required')
        digestor = hashlib.sha256()
        data, count = [], 0
        while True:
            chunk = os.read(fd, min(2**20, maximum - count + 1))
            if not chunk:
                break
            count += len(chunk)
            require(count <= before.st_size, 'artifact grew during read')
            digestor.update(chunk)
            if retain:
                data.append(chunk)
        require(count == before.st_size and _stat_key(os.fstat(fd)) == _stat_key(before) and
                _stat_key(os.stat(leaf, dir_fd=parent, follow_symlinks=False)) == _stat_key(before),
                'artifact changed during read')
        _recheck_parent(path, parents)
        return (b''.join(data) if retain else digestor.hexdigest()), _stat_key(before)
    finally:
        if fd is not None:
            os.close(fd)
        os.close(parent)


def _raw_file(path, maximum=MAX_JSON):
    return _read_file(path, maximum, True)[0]


def _pin_file(path, expected):
    observed, identity = _read_file(path)
    require(observed == digest(expected), 'artifact hash changed: ' + path)
    return identity


def _exclusive(path, raw):
    parent, leaf, parents = _open_parent(path)
    fd = None
    try:
        fd = os.open(leaf, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC,
                     0o444, dir_fd=parent)
        remaining = memoryview(raw)
        while remaining:
            count = os.write(fd, remaining)
            require(count > 0, 'short output write')
            remaining = remaining[count:]
        os.fsync(fd)
        os.fsync(parent)
        _recheck_parent(path, parents)
    finally:
        if fd is not None:
            os.close(fd)
        os.close(parent)


def _fixed_proc(path, limit):
    # Only these two fixed kernel pseudo-files are read. No process enumeration.
    require(path in ('/proc/sys/kernel/random/boot_id', '/proc/self/stat'), 'unexpected proc path')
    with open(path, 'rb', buffering=0) as stream:
        raw = stream.read(limit + 1)
    require(0 < len(raw) <= limit, 'unbounded kernel identity record')
    return raw


def _identity(executable, executable_sha):
    """Observed boot + current process identity; no caller-supplied observations."""
    boot_raw = _fixed_proc('/proc/sys/kernel/random/boot_id', 64)
    require(re.fullmatch(b'[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}\n', boot_raw),
            'noncanonical kernel boot UUID')
    before = _fixed_proc('/proc/self/stat', 65536)
    pid = os.getpid()
    require(before.startswith(str(pid).encode() + b' ('), 'self stat PID mismatch')
    close = before.rfind(b') ')
    require(close > 0, 'malformed self stat')
    words = before[close + 2:].split()
    require(len(words) >= 20, 'truncated self stat')
    start_ticks = int(words[19])
    target = os.readlink('/proc/self/exe')
    require(target == executable, 'producer executable path/identity changed')
    file_identity = _pin_file(executable, executable_sha)
    mapped = os.stat('/proc/self/exe')
    require(_stat_key(mapped) == file_identity, 'mapped producer executable differs from supplied path')
    after = _fixed_proc('/proc/self/stat', 65536)
    end = after.rfind(b') ')
    require(after.startswith(str(pid).encode() + b' (') and end > 0 and
            int(after[end + 2:].split()[19]) == start_ticks, 'producer identity changed during capture')
    require(_fixed_proc('/proc/sys/kernel/random/boot_id', 64) == boot_raw, 'boot changed during capture')
    identity = {'pid': pid, 'start_ticks': start_ticks, 'executable_sha256': executable_sha}
    identity_fields(identity)
    return boot_raw[:-1].decode('ascii'), identity


def validate_late_evidence_layout(plan, produced):
    """Exactly the six complete raw records of jobs1--38, created after38.

    These artifacts are evidence only. They never enter the pre38 metadata
    provider catalog or initial context, and observer39's own evidence stays
    outside the artifact roots as the binder's separate BASE_MEMBERS.
    """
    rows = plan['late_job_evidence']
    require(type(rows) is list and len(rows) == 38, 'exact38 late job evidence maps required')
    forbidden = set(plan['initial_inputs']) | set(produced) | {
        plan['metadata_catalog'], plan['observer_catalog']}
    paths, members = set(), set()
    for row in rows:
        fields(row, LATE_EVIDENCE_NAMES)
        for key, member in row.items():
            require(type(member) is str and member in plan['artifacts'] and member not in members,
                    'missing/repeated late evidence artifact')
            artifact = plan['artifacts'][member]
            path = str(path_text(artifact['path']))
            require(artifact['kind'] == 'evidence' and path not in forbidden and path not in paths,
                    'late evidence must be separate unseeded non-provider artifacts')
            members.add(member); paths.add(path)
    require(len(paths) == 228, 'incomplete raw evidence partition')
    return paths


def late_evidence_records(plan, completed_jobs, receipt_bytes):
    """Pure exact mapping from genuine completed receipt bytes to copy records."""
    produced = {path for job in plan['jobs'][:37] for path in job['outputs']}
    validate_late_evidence_layout(plan, produced)
    require(type(completed_jobs) is list and type(receipt_bytes) is list and
            len(completed_jobs) == len(receipt_bytes) == 38, 'late evidence requires all38 completed jobs')
    records = []
    for index, (completed, raw) in enumerate(zip(completed_jobs, receipt_bytes)):
        fields(completed, ('label', 'attempt', 'receipt_sha256'))
        expected = plan['jobs'][index]
        require(completed['label'] == expected['label'] and
                sha(raw) == digest(completed['receipt_sha256']), 'late evidence detached from completed job')
        attempt = path_text(completed['attempt'])
        receipt = strict_json(raw)
        require(receipt['status'] == 'command_passed_not_proof_accepted' and
                type(receipt['exit_code']) is int and receipt['exit_code'] == 0 and
                receipt['failure'] is None and receipt['runner_sha256'] == RUNNER_SHA and
                receipt['proof_acceptance'] is False and receipt['full_port_complete'] is False,
                'late evidence is not successful unchanged ordinary evidence')
        for key in ('command', 'cwd', 'executable'):
            require(receipt[key] == expected[key], 'late receipt command binding differs')
        require(receipt['expected_outputs'] == expected['outputs'] and
                set(receipt['outputs']) == set(expected['outputs']), 'late receipt output partition differs')
        require(set(receipt['evidence_files']) == set(EVIDENCE_NAMES), 'late receipt omits complete raw evidence')
        pins = {'receipt.json': sha(raw), **receipt['evidence_files']}
        for key, filename in LATE_EVIDENCE_NAMES.items():
            member = plan['late_job_evidence'][index][key]
            records.append({'job_index': index, 'member': member,
                'source': str(attempt / filename), 'path': plan['artifacts'][member]['path'],
                'sha256': digest(pins[filename])})
    return records


def validate_plan(raw):
    plan = fields(strict_json(raw), ('schema', 'runner', 'binder', 'audit_contract', 'source',
        'source_review', 'executable', 'artifacts', 'initial_inputs', 'jobs', 'roots',
        'metadata_catalog', 'observer_catalog', 'late_job_evidence'))
    require(plan['schema'] == 'hol_stage2_generation_clock_plan_v2', 'wrong clock plan')
    for key in ('runner', 'binder', 'audit_contract', 'source', 'source_review', 'executable'):
        fields(plan[key], ('path', 'sha256'))
        path_text(plan[key]['path']); digest(plan[key]['sha256'])
    require(plan['runner']['sha256'] == RUNNER_SHA and plan['binder']['sha256'] == BINDER_SHA and
            plan['audit_contract']['sha256'] == CONTRACT_SHA, 'changed immutable contract or runner')
    artifacts = plan['artifacts']
    require(type(artifacts) is dict and 0 < len(artifacts) <= 50000, 'invalid artifact closure')
    paths = {}
    for member, row in artifacts.items():
        require(type(member) is str and re.fullmatch(r'artifacts/[A-Za-z0-9_.-]+', member),
                'invalid logical artifact member')
        fields(row, ('path', 'kind'))
        path_text(row['path'])
        require(row['kind'] in ('cmi', 'cmo', 'cma', 'bytecode', 'elf', 'ml', 'source',
                                'toolchain_file', 'evidence'), 'invalid artifact kind')
        require(row['path'] not in paths, 'duplicate artifact path')
        paths[row['path']] = row
    initial = plan['initial_inputs']
    require(type(initial) is dict and initial, 'missing initial input hashes')
    for path, pin in initial.items():
        path_text(path); digest(pin)
        require(path in paths, 'initial input outside artifact closure')
    for key in ('runner', 'binder', 'audit_contract', 'source', 'source_review', 'executable'):
        row = plan[key]
        require(initial.get(row['path']) == row['sha256'], 'clock/contract input not fixed before compile1')
    require(paths[plan['executable']['path']]['kind'] == 'elf', 'producer must have initial native executable')
    roots = plan['roots']
    require(type(roots) is list and 0 < len(roots) <= 256 and roots == sorted(set(roots)),
            'invalid complete inventory roots')
    for root in roots:
        require(path_text(root) != PurePosixPath('/'), 'unbounded inventory root')
    require(all(any(path_text(root) in path_text(path).parents for root in roots) for path in paths),
            'artifact outside bounded roots')
    for key in ('metadata_catalog', 'observer_catalog'):
        path = plan[key]; path_text(path)
        require(path in paths and paths[path]['kind'] == 'evidence' and path not in initial,
                'catalog must be separate late artifact')
    require(plan['metadata_catalog'] != plan['observer_catalog'], 'catalog collision')
    jobs = plan['jobs']
    require(type(jobs) is list and len(jobs) == 39, 'exact39 jobs required')
    produced = set()
    for index, job in enumerate(jobs):
        fields(job, ('label', 'command', 'cwd', 'outputs', 'seconds', 'executable'))
        require(type(job['label']) is str, 'invalid job label')
        require(type(job['command']) is list and job['command'] and
                all(type(arg) is str and '\x00' not in arg for arg in job['command']), 'invalid exact argv')
        path_text(job['command'][0]); path_text(job['cwd'])
        fields(job['executable'], ('path', 'sha256'))
        path_text(job['executable']['path']); digest(job['executable']['sha256'])
        require(initial.get(job['command'][0]) == job['executable']['sha256'] and
                job['command'][0] == job['executable']['path'], 'canonical initial executable required')
        require(type(job['seconds']) is int and job['seconds'] == (90 if index < 37 else 30),
                'changed exact timeout')
        outputs = job['outputs']
        require(type(outputs) is list and len(outputs) == len(set(outputs)) == (2 if index < 36 else 1 if index == 36 else 0),
                'wrong exact fresh output count')
        for path in outputs:
            path_text(path)
            require(path in paths and path not in initial and path not in produced and
                    path not in (plan['metadata_catalog'], plan['observer_catalog']), 'output partition collision')
            produced.add(path)
        if index >= 37:
            argv = job['command']
            require(len(argv) == 6 and argv[1:3] == ['-I', '-B'] and argv[4] == '--catalog' and
                    argv[3] in initial and argv[5] == plan['metadata_catalog' if index == 37 else 'observer_catalog'],
                    'wrong isolated reader command')
            require(job['label'] == ('metadata' if index == 37 else 'observer'), 'wrong final job ordering')
    require(jobs[36]['label'] == 'link' and all(j['label'].startswith('compile_') for j in jobs[:36]),
            'wrong compile/link ordering')
    require(len({j['label'] for j in jobs}) == 39, 'duplicate job labels')
    require(initial[jobs[38]['command'][3]] == OBSERVER_SHA, 'changed cleared observer CLI')
    late = validate_late_evidence_layout(plan, produced)
    require(set(initial) | produced | {plan['metadata_catalog'], plan['observer_catalog']} | late == set(paths),
            'unclassified artifact or missing final artifact')
    return plan


def validate_review(raw, plan):
    review = fields(strict_json(raw), ('schema', 'producer_source_member', 'producer_source_sha256',
        'producer_executable_member', 'required_observations', 'source_review_passed',
        'execution_authorized', 'proof_acceptance', 'full_port_complete'))
    require(review['schema'] == 'hol_stage2_generation_clock_source_review_v1' and
            review['source_review_passed'] is True and
            all(review[k] is False for k in FALSE_FLAGS), 'missing source-only review')
    require(review['required_observations'] == REQUIRED_OBSERVATIONS, 'incomplete clock review')
    for key, expected in (('producer_source_member', 'source'), ('producer_executable_member', 'executable')):
        require(review[key] in plan['artifacts'] and
                plan['artifacts'][review[key]]['path'] == plan[expected]['path'], 'wrong reviewed source/executable member')
    require(review['producer_source_sha256'] == plan['source']['sha256'], 'wrong reviewed producer source')
    return review


def validate_contract_plan(contract_raw, plan):
    require(sha(contract_raw) == CONTRACT_SHA, 'changed exact146/37/46/R0+35 contract')
    contract = strict_json(contract_raw)
    order = contract['exact_load_order']
    require(type(order) is list and len(order) == len(set(order)) == 35,
            'wrong frozen35 load order')
    units = ['Native_dynamic_restore_stage2_linux_baseline', *order]
    require([j['label'] for j in plan['jobs'][:36]] == ['compile_' + unit for unit in units],
            'compile order differs from exact bootstrap plus35')
    cwd = plan['jobs'][0]['cwd']
    environments = []
    compilers = []
    for index, job in enumerate(plan['jobs'][:37]):
        argv = job['command']
        require(job['cwd'] == cwd and argv[:2] == ['/usr/bin/env', '-i'],
                'compile/link lost exact isolated environment wrapper')
        cursor = 2
        environment = {}
        while cursor < len(argv) and '=' in argv[cursor]:
            key, value = argv[cursor].split('=', 1)
            require(key not in environment, 'duplicate environment variable')
            environment[key] = value
            cursor += 1
        require(set(environment) == {'PATH', 'OCAMLLIB', 'OCAMLPATH', 'CAML_LD_LIBRARY_PATH',
            'HOLLIGHT_DIR', 'HOME', 'TMPDIR', 'LANG', 'LC_ALL', 'TZ'}, 'changed environment domain')
        require(argv[2:cursor] == [key + '=' + value for key, value in sorted(environment.items())],
                'environment is not frozen sorted argv form')
        require(environment['HOME'] == cwd + '/runtime-home' and environment['TMPDIR'] == cwd + '/runtime-tmp' and
                environment['LANG'] == environment['LC_ALL'] == 'C' and environment['TZ'] == 'UTC',
                'changed exact environment values')
        require(cursor < len(argv) and path_text(argv[cursor]).name == 'ocamlc' and
                argv[cursor] in plan['initial_inputs'], 'unbound exact compiler executable')
        environments.append(environment); compilers.append(argv[cursor])
        if index < 36:
            name = units[index].lower()
            require(job['outputs'] == [cwd + '/' + name + '.cmo', cwd + '/' + name + '.cmi'] and
                    argv[-4:] == ['-c', name + '.ml', '-o', name + '.cmo'] and
                    cwd + '/' + name + '.ml' in plan['initial_inputs'], 'changed fresh unit/source/outputs')
        else:
            require(job['outputs'] == [cwd + '/stage2-baseline.byte'] and
                    argv[-2:] == ['-o', 'stage2-baseline.byte'], 'changed baseline link output')
    require(all(env == environments[0] for env in environments) and len(set(compilers)) == 1,
            'compile/link environment or compiler drift')
    # Full -I, -open, -pp and old link-object provenance are independently bound
    # by the unchanged binder. This producer does not approve a recipe origin.


def _validate_terminal(attempt, returned, expected, growing, paths):
    """Retain exact complete raw receipt/log bytes; binder separately audits samples."""
    raw = _raw_file(str(attempt / 'receipt.json'))
    receipt = strict_json(raw)
    common = {'schema', 'started_utc', 'command', 'cwd', 'runner_sha256', 'full_port_complete',
              'proof_acceptance', 'scope', 'policy', 'status', 'exit_code', 'failure', 'executable',
              'inputs', 'expected_outputs'}
    fields(receipt, common | {'outputs', 'leader', 'elapsed_seconds', 'minimum_headroom_bytes',
        'sampled_peak_group_rss_bytes', 'children_peak_rss_kib', 'children_peak_scope',
        'finished_utc', 'evidence_files'})
    require(receipt == returned, 'returned runner record differs from durable terminal receipt')
    require(receipt['status'] == 'command_passed_not_proof_accepted' and
            type(receipt['exit_code']) is int and receipt['exit_code'] == 0 and receipt['failure'] is None,
            'ordinary command failed or refused')
    for key in ('command', 'cwd', 'executable'):
        require(receipt[key] == expected[key], 'ordinary command differs from pinned request')
    require(receipt['inputs'] == canonical_runner_inputs(growing, paths) and receipt['expected_outputs'] == expected['outputs'] and
            set(receipt['outputs']) == set(expected['outputs']), 'incomplete exact ordinary input/output map')
    require(receipt['runner_sha256'] == RUNNER_SHA and receipt['schema'] == 1 and
            receipt['proof_acceptance'] is False and receipt['full_port_complete'] is False,
            'wrong runner or acceptance flags')
    policy = {'timeout_seconds': expected['seconds'], 'rss_cap_bytes': GIB,
        'reserve_bytes': 7 * GIB, 'sampling_seconds': 0.1,
        'admission': 'headroom >= RSS cap + reserve',
        'live': 'headroom >= reserve; summed process-group RSS <= cap',
        'warning': 'sampling is not an allocation reservation or hard cgroup limit'}
    require(receipt['policy'] == policy and finite_time(receipt['elapsed_seconds']) <= expected['seconds'],
            'changed ordinary resource policy or exceeded deadline')
    require(set(receipt['evidence_files']) == set(EVIDENCE_NAMES), 'missing/extra terminal evidence')
    for name in EVIDENCE_NAMES:
        _pin_file(str(attempt / name), receipt['evidence_files'][name])
    request = strict_json(_raw_file(str(attempt / 'request.json')))
    fields(request, common)
    require(request['status'] == 'not_started' and request['exit_code'] is None and request['failure'] is None,
            'invalid original request')
    require(all(request[key] == receipt[key] for key in request if key not in ('status', 'exit_code', 'failure')),
            'request/terminal drift')
    for path, pin in receipt['outputs'].items():
        _pin_file(path, pin)
    return raw, receipt


def _copy_pinned_file(source, destination, expected, deadline):
    """Exclusive bounded streaming copy of an actual ordinary evidence file.

    No normalization, truncation or synthetic record replaces the original.
    Anchored source/destination descriptors and complete source/destination
    hash/identity checks are required; a partial failed copy remains evidence.
    """
    digest(expected); finite_time(deadline)
    require(path_text(source) != path_text(destination), 'evidence copy aliases source path')
    source_parent = target_parent = source_fd = target_fd = None
    try:
        source_parent, source_leaf, source_parents = _open_parent(source)
        source_fd = os.open(source_leaf, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW | os.O_CLOEXEC,
                            dir_fd=source_parent)
        before = os.fstat(source_fd)
        require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and
                0 <= before.st_size <= MAX_FILE, 'bounded ordinary evidence source required')
        target_parent, target_leaf, target_parents = _open_parent(destination)
        target_fd = os.open(target_leaf, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC,
                            0o444, dir_fd=target_parent)
        count, digestor = 0, hashlib.sha256()
        while True:
            require(time.clock_gettime(time.CLOCK_MONOTONIC) <= deadline,
                    'generation deadline while copying ordinary evidence')
            chunk = os.read(source_fd, min(2**20, MAX_FILE - count + 1))
            if not chunk:
                break
            count += len(chunk)
            require(count <= before.st_size, 'ordinary evidence grew during copy')
            digestor.update(chunk)
            remaining = memoryview(chunk)
            while remaining:
                written = os.write(target_fd, remaining)
                require(type(written) is int and 0 < written <= len(remaining), 'evidence copy made no progress')
                remaining = remaining[written:]
        require(count == before.st_size and digestor.hexdigest() == expected,
                'complete ordinary evidence hash differs during copy')
        require(_stat_key(os.fstat(source_fd)) == _stat_key(before) and
                _stat_key(os.stat(source_leaf, dir_fd=source_parent, follow_symlinks=False)) == _stat_key(before),
                'ordinary evidence identity changed during copy')
        os.fsync(target_fd); os.fsync(target_parent)
        after = os.fstat(target_fd)
        require(stat.S_ISREG(after.st_mode) and after.st_nlink == 1 and after.st_size == count and
                _stat_key(os.stat(target_leaf, dir_fd=target_parent, follow_symlinks=False)) == _stat_key(after),
                'exclusive evidence copy identity differs')
        _recheck_parent(source, source_parents); _recheck_parent(destination, target_parents)
    finally:
        for descriptor in (target_fd, source_fd, target_parent, source_parent):
            if descriptor is not None:
                os.close(descriptor)
    _pin_file(destination, expected)
    _pin_file(source, expected)


def _materialize_job_evidence(plan, completed_jobs, generation_started):
    """Copy completed jobs1--38 before observer39, inside the full generation window."""
    require(len(completed_jobs) == 38, 'cannot materialize incomplete generation evidence')
    receipts = [_raw_file(str(path_text(row['attempt']) / 'receipt.json')) for row in completed_jobs]
    records = late_evidence_records(plan, completed_jobs, receipts)
    deadline = finite_time(generation_started) + GENERATION_SECONDS - plan['jobs'][38]['seconds']
    result = {}
    for row in records:
        require(time.clock_gettime(time.CLOCK_MONOTONIC) <= deadline,
                'insufficient generation time for complete evidence closure and observer39')
        _copy_pinned_file(row['source'], row['path'], row['sha256'], deadline)
        result[row['path']] = row['sha256']
    require(time.clock_gettime(time.CLOCK_MONOTONIC) <= deadline,
            'late evidence closure exhausted observer39 deadline')
    return result


def _load_runner(path):
    raw = _raw_file(path)
    require(sha(raw) == RUNNER_SHA, 'runner source changed')
    module = types.ModuleType('_g04_unchanged_linux_job')
    module.__file__ = path
    exec(compile(raw, path, 'exec'), module.__dict__)
    return module


def canonical_runner_inputs(growing,paths):
    """Project complete authenticated lexical inputs to linux_job's exact map.

    No alias evidence is removed from the artifact bundle or observation. Each
    canonical target must itself be an explicit input with the same bytes.
    Unknown, nonregular, inconsistent or unbound resolutions refuse.
    """
    require(type(growing)is dict and type(paths)is dict,'missing complete input/path map')
    canonical={}
    for path,pin in growing.items():
        path_text(path);digest(pin)
        require(path in paths and paths[path]['kind']in('regular','symlink'),'unobserved or non-file lexical input')
        target=paths[path]['canonical_path'];path_text(target)
        require(target in paths and paths[target]['canonical_path']==target and paths[target]['kind']=='regular','invalid canonical input target')
        require(growing.get(target)==pin,'canonical target absent or byte-inconsistent in complete input closure')
        require(target not in canonical or canonical[target]==pin,'conflicting aliases for one canonical input')
        canonical[target]=pin
    return canonical


def _load_observer(path):
    raw = _raw_file(path)
    require(sha(raw) == OBSERVER_SHA, 'cleared observer source changed')
    module = types.ModuleType('_g04_cleared_artifact_observer')
    module.__file__ = path
    exec(compile(raw, path, 'exec'), module.__dict__)
    return module


def _pin_inputs(inputs, observer):
    """Hash the complete lexical input closure using the cleared anchored core.

    This is not job39's complete recursive membership observation. That entire
    two-pass command remains required later. These finite per-job observations
    retain every lexical/canonical/intermediate identity without alias collapse.
    """
    capture = observer._Capture(observer._OS())
    for path, pin in sorted(inputs.items()):
        capture.hash_file(path)
        require(capture.files[path] == digest(pin), 'input artifact bytes changed: ' + path)
    capture.complete_paths()
    for path, expected in list(capture.paths.items()):
        capture.bind(path)
        require(capture.paths[path] == expected, 'input identity changed after hashing')
    capture.complete_paths()
    require(set(capture.paths) == set(capture.raw), 'incomplete input alias/ancestor identity closure')
    require(set(capture.files) == set(inputs), 'incomplete lexical input hashing')
    canonical_runner_inputs(inputs, capture.paths)
    return {'files': dict(capture.files), 'paths': dict(capture.paths)}


def _write_input_observation(path, observation):
    raw = canonical(observation)
    require(len(raw) <= MAX_INPUT_OBSERVATION_BYTES, 'complete input observation exceeds source bound')
    _exclusive(path, raw)
    return sha(raw)


def produce(plan_path, plan_sha, output_directory):
    """Concrete OS path. Never called by source fixtures. No runtime launch."""
    require(sys.flags.isolated == 1 and sys.flags.dont_write_bytecode == 1,
            'producer requires isolated -I -B invocation')
    raw_plan = _raw_file(plan_path)
    require(sha(raw_plan) == digest(plan_sha), 'plan differs from external exact pin')
    plan = validate_plan(raw_plan)
    require(os.path.abspath(__file__) == plan['source']['path'], 'invoked source path differs from plan')
    review_raw = _raw_file(plan['source_review']['path'])
    require(sha(review_raw) == plan['source_review']['sha256'], 'source review changed')
    validate_review(review_raw, plan)
    validate_contract_plan(_raw_file(plan['audit_contract']['path']), plan)
    require(plan_path not in plan['initial_inputs'], 'self-hashed plan is not an artifact input')
    output = Path(str(path_text(output_directory)))
    require(output != Path('/') and
            all(output != Path(root) and output not in Path(root).parents and
                Path(root) not in output.parents for root in plan['roots']),
            'producer evidence must be disjoint from complete artifact inventory roots')
    require(plan_path not in {row['path'] for row in plan['artifacts'].values()},
            'externally pinned plan must stay outside artifact hash map')
    # Caller selects one new canonical parent; no existing output directory is reused.
    parent, leaf, parents = _open_parent(str(output))
    try:
        os.mkdir(leaf, mode=0o700, dir_fd=parent)
        os.fsync(parent)
        _recheck_parent(str(output), parents)
    finally:
        os.close(parent)
    journal = []
    ledger = None
    job_rows = []
    try:
        observer = _load_observer(plan['jobs'][38]['command'][3])
        initial_observation = _pin_inputs(plan['initial_inputs'], observer)
        _write_input_observation(str(output / 'initial-inputs.json'), initial_observation)
        executable = plan['executable']
        boot, identity = _identity(executable['path'], executable['sha256'])
        started = time.clock_gettime(time.CLOCK_MONOTONIC)
        ledger = ClockLedger(started, boot, identity, sha(review_raw))
        _exclusive(str(output / 'producer-start.json'), canonical({
            'schema': 'hol_stage2_generation_clock_producer_start_v1', 'plan_sha256': plan_sha,
            'plan_path': plan_path, 'source_review_sha256': sha(review_raw),
            'boot_id': boot, 'producer_identity': identity, 'started_monotonic': started, **FALSE_FLAGS}))
        runner = _load_runner(plan['runner']['path'])
        growing = dict(plan['initial_inputs'])
        for index, job in enumerate(plan['jobs']):
            require(time.clock_gettime(time.CLOCK_MONOTONIC) - started + job['seconds'] <= GENERATION_SECONDS,
                    'insufficient remaining full-generation deadline for unchanged job timeout')
            if index == 37:
                catalog = {'schema': 'hol_stage2_metadata_catalog_v1',
                    'artifacts': {member: {'path': row['path'], 'sha256': growing[row['path']], 'kind': row['kind']}
                                  for member, row in plan['artifacts'].items()
                                  if row['kind'] in ('cmi', 'cmo', 'cma', 'bytecode', 'elf')},
                    'baseline_link_command': plan['jobs'][36]['command']}
                raw = canonical(catalog)
                require(len(raw) <= MAX_JSON, 'metadata catalog too large')
                _exclusive(plan['metadata_catalog'], raw)
                growing[plan['metadata_catalog']] = sha(raw)
            if index == 38:
                late_pins = _materialize_job_evidence(plan, job_rows, started)
                require(not set(late_pins) & set(growing), 'late evidence overwrites growing input')
                growing.update(late_pins)
                raw = canonical({'schema': 'hol_stage2_artifact_observation_catalog_v1',
                    'files': sorted(row['path'] for row in plan['artifacts'].values()),
                    'roots': plan['roots'], 'scope': SCOPE})
                require(len(raw) <= MAX_JSON, 'observer catalog too large')
                _exclusive(plan['observer_catalog'], raw)
                growing[plan['observer_catalog']] = sha(raw)
                require(set(growing) == {row['path'] for row in plan['artifacts'].values()},
                        'observer is not job39 complete final artifact closure')
            before_inputs = _pin_inputs(growing, observer)
            before_input_sha = _write_input_observation(str(output / ('job-%02d-input-before.json' % (index + 1))), before_inputs)
            boot, identity = _identity(executable['path'], executable['sha256'])
            before = time.clock_gettime(time.CLOCK_MONOTONIC)
            ledger.begin(index, before, boot, identity)
            begin = {'index': index, 'label': job['label'], 'started_monotonic': before,
                     'boot_id': boot, 'producer_identity': identity,
                     'input_map_sha256': sha(canonical(growing)), 'input_observation_sha256': before_input_sha,
                     'canonical_runner_input_sha256': sha(canonical(canonical_runner_inputs(growing, before_inputs['paths']))),
                     'command': job['command']}
            _exclusive(str(output / ('job-%02d-start.json' % (index + 1))), canonical(begin))
            attempt, returned = runner.run(job['command'], Path(job['cwd']),
                output / ('job-%02d' % (index + 1)), [Path(p) for p in sorted(growing)],
                [Path(p) for p in job['outputs']], job['seconds'], GIB, 7 * GIB,
                lock=Path(LOCK), interval=0.1)
            receipt_raw, receipt = _validate_terminal(attempt, returned, job, growing, before_inputs['paths'])
            after_inputs = _pin_inputs(growing, observer)
            require(after_inputs == before_inputs, 'complete input bytes or alias identities changed during ordinary job')
            after_input_sha = _write_input_observation(str(output / ('job-%02d-input-after.json' % (index + 1))), after_inputs)
            _pin_file(plan['source']['path'], plan['source']['sha256'])
            require(_raw_file(plan_path) == raw_plan, 'external plan changed during generation')
            boot, identity = _identity(executable['path'], executable['sha256'])
            after = time.clock_gettime(time.CLOCK_MONOTONIC)
            ledger.finish(index, after, boot, identity, receipt_raw)
            end = {'index': index, 'label': job['label'], 'finished_monotonic': after,
                   'boot_id': boot, 'producer_identity': identity,
                   'receipt_path': str(attempt / 'receipt.json'), 'receipt_sha256': sha(receipt_raw),
                   'input_observation_sha256': after_input_sha,
                   'evidence_files': receipt['evidence_files'], **FALSE_FLAGS}
            _exclusive(str(output / ('job-%02d-finish.json' % (index + 1))), canonical(end))
            journal.append({'before': begin, 'after': end})
            job_rows.append({'label': job['label'], 'attempt': str(attempt),
                             'receipt_sha256': sha(receipt_raw)})
            growing.update(receipt['outputs'])
        boot, identity = _identity(executable['path'], executable['sha256'])
        clock = ledger.complete(time.clock_gettime(time.CLOCK_MONOTONIC), boot, identity)
        _exclusive(str(output / 'producer-journal.json'), canonical(journal))
        # Written last among clock evidence: a partial or failed run has no complete clock.
        _exclusive(str(output / 'generation-clock.json'), canonical(clock))
        result = {'schema': 'hol_stage2_generation_clock_producer_result_v1',
            'status': 'full39_clock_collected_not_proof_accepted', 'jobs': job_rows,
            'clock_sha256': sha(canonical(clock)), 'plan_sha256': plan_sha,
            'scope': 'actual same-process serial generation clock; binder and outer terminal review remain separate',
            'actual_outer_tool_terminal': None, 'runtime_activated': False, **FALSE_FLAGS}
        _exclusive(str(output / 'producer-result.json'), canonical(result))
        return result
    except BaseException as exc:
        if ledger is not None:
            ledger.failed = True
        _exclusive(str(output / 'generation-failure.json'), canonical({
            'schema': 'hol_stage2_generation_clock_producer_failure_v1',
            'failure': type(exc).__name__ + ': ' + str(exc), 'completed_jobs': len(job_rows),
            'jobs': job_rows, 'complete_clock_accepted': False, **FALSE_FLAGS}))
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan', required=True)
    parser.add_argument('--plan-sha256', required=True)
    parser.add_argument('--output-directory', required=True)
    args = parser.parse_args()
    def interrupted(signum, frame):
        raise InterruptedError('received signal ' + str(signum))
    signal.signal(signal.SIGINT, interrupted)
    signal.signal(signal.SIGTERM, interrupted)
    result = produce(args.plan, args.plan_sha256, args.output_directory)
    sys.stdout.buffer.write(canonical(result))
    sys.stdout.buffer.flush()


if __name__ == '__main__':
    main()
