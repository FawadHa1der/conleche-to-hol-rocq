#!/usr/bin/env python3
"""Pure, strict failed-1b44 prefix validation; never an accepted Main adapter."""
import sys
sys.dont_write_bytecode = True
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import stat
import tarfile
import threading

CLOUD = Path(__file__).resolve().parent
PINNED = {
    'review_rocq_main_extension.py': '573652ed38905ccb81738244aac410e0e2ecffe7197f6281414ffb1d31becd44',
    'rocq_main_origin_certificate_v5.py': 'f8ecf4fd3143d4e01d5b7872d38a07e70929aadcff08cc906e8fe2f778ae7304',
}
def fail(message):
    raise RuntimeError(message)
def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()
SELF_SHA = sha(__file__)
for _name, _digest in PINNED.items():
    if sha(CLOUD / _name) != _digest:
        fail('frozen failed-prefix import changed: ' + _name)
import review_rocq_main_extension as main
import rocq_main_origin_certificate_v5 as issuer
PINNED = {**main.PINNED, **PINNED}
old, ext, review = main.partial, main.full, main.reviewed
anchor, exact, keys = main.anchor, issuer.exact, issuer.keys
FLAGS = {'proof_acceptance': False, 'full_port_complete': False, 'usable_as_origin': False}
GIB = main.GIB
ORIGIN_SCHEMA = 'rocq_failed_main_prefix_origin_v2'
REF_NAMES = {'result', 'identity', 'request', 'launch', 'outer', 'archive_manifest',
             'inventory_before', 'inventory_after', 'archive'}

def code_guard():
    if sha(__file__) != SELF_SHA:
        fail('failed-prefix common source changed')
    for name, digest in PINNED.items():
        if sha(CLOUD / name) != digest:
            fail('failed-prefix pinned source changed: ' + name)
    main.code_guard()
    issuer.code_guard()

class Audit(main.Audit):
    def __init__(self):
        super().__init__()
        self.private_directories = {}

    def remember(self, path, expected=None, metadata=False):
        if not stat.S_ISREG(Path(path).stat().st_mode):
            fail('refuse nonregular evidence before byte read: ' + str(path))
        return super().remember(path, expected, metadata)

    def private_directory(self, path, build):
        value = private_directory_record(path, build)
        self.bind(path)
        old = self.private_directories.get(str(path))
        if old is not None:
            exact(value, old, 'private directory identity')
        self.private_directories[str(path)] = value

    def check_bindings(self):
        super().check_bindings()
        for path, expected in self.private_directories.items():
            exact(private_directory_record(Path(path), Path(path).parent), expected, 'retained private directory identity')

def private_directory_record(path, build):
    path, build = Path(path).absolute(), Path(build).absolute()
    if path.parent != build or path.name not in ('runtime-home', 'runtime-tmp'):
        fail('only literal build-local private runtime directories supported')
    row = path.lstat()
    if (not stat.S_ISDIR(row.st_mode) or path.resolve(strict=True) != path or
            row.st_uid != os.getuid() or stat.S_IMODE(row.st_mode) != 0o700 or any(path.iterdir())):
        fail('private runtime directory must be real canonical build-local owned0700 and empty')
    # Temp creation/removal legitimately changes timestamps; leaf identity,
    # permissions, owner and exact empty topology remain anchored instead.
    return {'path': str(path), 'device': row.st_dev, 'inode': row.st_ino,
            'mode': row.st_mode, 'uid': row.st_uid, 'gid': row.st_gid, 'nlink': row.st_nlink}

def flags(row):
    main.false_flags(row)
    if row.get('usable_as_origin') is not False:
        fail('primitive false origin-usability required')

def ref(row, audit, metadata=True):
    keys(row, {'path', 'sha256'}, 'reference')
    anchor(row['sha256'])
    if type(row['path']) is not str or not Path(row['path']).is_absolute():
        fail('absolute original reference path required')
    audit.remember(row['path'], row['sha256'], metadata)
    return audit.bind(row['path'])

def record(row, audit):
    return audit.json(ref(row, audit), row['sha256'])

def pin(path):
    return {'path': str(Path(path).absolute()), 'sha256': sha(path)}

def policy(seconds, rss):
    return main.policy(seconds, rss, 7 * GIB)

def uint(value, label):
    if type(value) is not int or value < 0:
        fail('nonnegative primitive integer required: ' + label)
    return value

def memory_headroom(row):
    headroom = uint(row['host_available_bytes'], 'host availability')
    uint(row['host_total_bytes'], 'host total')
    if type(row['cgroups']) is not list or not row['cgroups']:
        fail('visible cgroup ancestor samples required')
    paths = []
    for group in row['cgroups']:
        if type(group['path']) is not str or not Path(group['path']).is_absolute() or group['path'] in paths:
            fail('distinct absolute recorded cgroup paths required')
        paths.append(group['path'])
        usage = uint(group['usage_bytes'], 'cgroup usage')
        keys(group['limits_bytes'], {'memory.max', 'memory.high'}, 'recorded cgroup limits')
        for limit in group['limits_bytes'].values():
            if limit is not None:
                headroom = min(headroom, max(0, uint(limit, 'cgroup limit') - usage))
        for counter in group['events'].values():
            uint(counter, 'cgroup counter')
    if uint(row['effective_headroom_bytes'], 'effective headroom') != headroom:
        fail('recorded memory headroom arithmetic differs')
    return headroom

def verify_new_resources(audit, receipt, attempt, limits):
    """Recompute recorded sampled bounds; no live /proc/cgroup observation."""
    admission = audit.json(attempt / 'admission.json')
    initial = memory_headroom(admission)
    if initial < limits['rss_cap_bytes'] + limits['reserve_bytes']:
        fail('recorded admission below cap plus reserve')
    leader = receipt.get('leader')
    if type(leader) is not dict or uint(leader.get('pid'), 'leader PID') == 0 or uint(leader.get('pgrp'), 'leader PGRP') != leader['pid'] or uint(leader.get('start_ticks'), 'leader start ticks') == 0:
        fail('exact new kernel/tool process-group leader required')
    peak, minimum, elapsed = 0, initial, 0.0
    for line in (attempt / 'samples.jsonl').read_text().splitlines():
        row = main.strict_json(line)
        value = row['elapsed_seconds']
        if type(value) not in (int, float) or not math.isfinite(value) or value < elapsed or value > limits['timeout_seconds']:
            fail('recorded sampled command time violates policy')
        elapsed = value
        minimum = min(minimum, memory_headroom(row['memory']))
        if type(row['members']) is not list:
            fail('recorded process members must be a list')
        pids, rss = set(), 0
        for member in row['members']:
            pid = uint(member['pid'], 'member PID')
            if not pid or pid in pids or uint(member['pgrp'], 'member PGRP') != leader['pid'] or uint(member['start_ticks'], 'member start ticks') == 0:
                fail('recorded process escaped or duplicates owned group')
            if pid == leader['pid'] and member['start_ticks'] != leader['start_ticks']:
                fail('recorded leader identity changed')
            pids.add(pid); rss += uint(member['rss_bytes'], 'member RSS')
        peak = max(peak, rss)
    if minimum < limits['reserve_bytes'] or peak > limits['rss_cap_bytes']:
        fail('recorded sampled RSS/reserve violates policy')
    if receipt.get('minimum_headroom_bytes') != minimum or receipt.get('sampled_peak_group_rss_bytes') != peak:
        fail('recorded aggregate sample measurements differ')
    uint(receipt['minimum_headroom_bytes'], 'recorded minimum'); uint(receipt['sampled_peak_group_rss_bytes'], 'recorded peak')
    duration = receipt.get('elapsed_seconds')
    if type(duration) not in (int, float) or not math.isfinite(duration) or duration < elapsed:
        fail('terminal duration predates a sample')
    # This is a conservative NEW-certificate condition. The frozen runner's
    # terminal duration also includes post-loop verification and cleanup.
    if duration > limits['timeout_seconds']:
        fail('new certificate terminal elapsed cap exceeded')
    final = audit.json(attempt / 'final-memory.json')
    memory_headroom(final)
    if [g['path'] for g in final['cgroups']] != [g['path'] for g in admission['cgroups']]:
        fail('recorded cgroup ancestry changed')
    for before, after in zip(admission['cgroups'], final['cgroups']):
        for key in ('oom', 'oom_kill'):
            if after['events'].get(key, 0) > before['events'].get(key, 0):
                fail('recorded cgroup OOM increment')

def merge_audit(destination, source):
    for path, binding in source.bindings.items():
        destination.bind(path)
        exact(destination.binding(Path(path)), binding, 'retained lexical path binding')
    destination.absorb({'metadata': source.metadata, 'artifacts': source.artifacts})
    destination.file_sets.extend(source.file_sets)
    destination.trees.extend(source.trees)
    destination.topologies.extend(source.topologies)
    for path, expected in getattr(source, 'private_directories', {}).items():
        destination.private_directory(Path(path), Path(path).parent)
        exact(destination.private_directories[path], expected, 'merged private directory identity')

def exact_snapshot_tree(audit, root, files):
    root = Path(root)
    expected_dirs = set()
    for value in files:
        path = Path(value).parent
        while path != root:
            if not path.is_relative_to(root):
                fail('snapshot outside selected tree')
            expected_dirs.add(path)
            path = path.parent
    audit.tree(root, set(files))
    if {p for p in root.rglob('*') if p.is_dir()} != expected_dirs:
        fail('exact snapshot directory inventory differs')
    audit.topology(root)

def owned(path, audit):
    p = Path(path)
    s = p.lstat()
    if not stat.S_ISREG(s.st_mode) or s.st_nlink != 1:
        fail('new evidence must be exclusive single-link regular file: ' + str(p))
    audit.bind(p)
    return p

def env_values(prefix, build):
    for path in (prefix, build):
        if not Path(path).is_absolute() or any(c in str(path) for c in (':', '\x00', '\n', '\r')):
            fail('unrepresentable exact runtime path')
    return {**ext.runtime_paths(prefix), 'PATH': str(prefix / 'bin'), 'LANG': 'C', 'LC_ALL': 'C',
            'TZ': 'UTC', 'HOME': str(build / 'runtime-home'), 'TMPDIR': str(build / 'runtime-tmp')}

def executable_record(path, expected, audit):
    resolved = audit.bind(path)
    audit.remember(path, expected)
    if not resolved.stat().st_mode & 0o111:
        fail('selected proof tool is not executable')
    with resolved.open('rb') as stream:
        header = stream.read(4)
    # Deliberately narrow initial support. No shell/env interpreter or PATH fallback.
    if header != b'\x7fELF':
        fail('only pinned native ELF proof tools supported; unknown interpreter chain')
    return {'path': str(path), 'resolved': str(resolved), 'sha256': expected, 'format': 'ELF', 'interpreter_chain': []}

def environment_manifest(prefix, build, info, producer_sha, interpreter, audit):
    anchor(producer_sha)
    python_path = ref(interpreter, audit, False)
    return {'schema': 'rocq_failed_main_prefix_environment_v4', 'prefix': str(prefix), 'build': str(build),
            'environment': env_values(prefix, build),
            'tools': {n: executable_record(prefix / 'bin' / n, info['tool_sha256'][n], audit) for n in ('coqdep', 'coqchk')},
            'producer': {'path': str(CLOUD / 'rocq_failed_main_prefix_v4.py'), 'sha256': producer_sha},
            'producer_interpreter': {'path': str(python_path), 'sha256': interpreter['sha256'], 'isolated': True},
            'common_sha256': SELF_SHA, 'runner_sha256': ext.FROZEN['linux_job.py'], **FLAGS}

def reject_overrides():
    for name, value in os.environ.items():
        if value and (name in ('COQPATH', 'ROCQPATH', 'OCAMLPARAM', 'OCAMLRUNPARAM', 'GLIBC_TUNABLES') or name.startswith(('LD_', 'DYLD_'))):
            fail('unsupported active runtime override: ' + name)

def check_environment(manifest):
    exact(dict(os.environ), manifest['environment'], 'complete effective environment')
    if threading.active_count() != 1:
        fail('dedicated single-thread producer required')

def copy_record(name, info, build, origin_spec_sha):
    row = info['modules'][name]
    deps = {d: {'source_sha256': info['modules'][d]['source_sha256'],
                'object_sha256': info['modules'][d]['object_sha256'],
                'copy_sha256': sha(build / 'copies' / (d + '.json'))} for d in row['imports']}
    return {'schema': 'rocq_failed_main_prefix_copy_v4', 'module': name, 'kind': 'byte_copy_not_compilation',
            'origin_spec_sha256': origin_spec_sha, 'historical_kind': row['kind'],
            'historical_marker': row['marker'], 'historical_lineage': row['lineage'],
            'source': {'path': str(Path(info['build']) / (name + '.v')), 'sha256': row['source_sha256']},
            'object': {'path': str(Path(info['build']) / (name + '.vo')), 'sha256': row['object_sha256']},
            'destination_source': str(build / (name + '.v')), 'destination_object': str(build / (name + '.vo')),
            'destination_dependencies': deps, **FLAGS}

CONTROL_NAMES = ('request.json', 'origin-spec.json', 'runtime-environment.json', 'origin-info.json',
                 'source-plan.json', 'origin-index.json', 'copy-manifest.json', 'preflight.json')

def controls(build, request):
    return [build / n for n in CONTROL_NAMES] + [Path(request['origin_spec']['path']),
            CLOUD / 'rocq_failed_main_prefix_v4.py', Path(__file__), *[CLOUD / n for n in PINNED]]

def preflight_record(build, request_sha, request, info):
    return {'schema': 'rocq_failed_main_prefix_preflight_v4', 'status': 'prepared_no_kernel_execution',
            'producer_sha256': request['producer_sha256'], 'common_sha256': SELF_SHA,
            'request_sha256': request_sha, 'origin_spec_sha256': request['origin_spec']['sha256'],
            'control_sha256': {n: sha(build / n) for n in CONTROL_NAMES if n != 'preflight.json'},
            'private_directories': {n: private_directory_record(build / n, build) for n in ('runtime-home', 'runtime-tmp')},
            'boundary': info['boundary'], 'module_count': len(info['modules']),
            'original_module_count': len(info['plan']['order']), 'environment_sha256': request['environment_sha256'], **FLAGS}

def verify_prepared(build, request_sha, preflight_sha, producer_sha):
    for digest in (request_sha, preflight_sha, producer_sha):
        anchor(digest)
    code_guard()
    audit = Audit()
    build = audit.bind(build)
    request = audit.json(owned(build / 'request.json', audit), request_sha)
    keys(request, {'schema', 'build', 'origin_spec', 'environment_sha256', 'producer_sha256', 'common_sha256', *FLAGS}, 'new request')
    flags(request)
    if (request['schema'] != 'rocq_failed_main_prefix_request_v4' or request['build'] != str(build) or
            request['producer_sha256'] != producer_sha or request['common_sha256'] != SELF_SHA):
        fail('new prepared request identity differs')
    audit.remember(CLOUD / 'rocq_failed_main_prefix_v4.py', producer_sha, True)
    spec = record(request['origin_spec'], audit)
    exact(audit.json(owned(build / 'origin-spec.json', audit), request['origin_spec']['sha256']), spec, 'copied origin specification')
    info, origin_audit = verify_failed_origin(spec)
    merge_audit(audit, origin_audit)
    prefix = Path(info['prefix'])
    for root in (prefix, Path(info['build']), Path(info['origin']['build']), Path(info['origin']['original_build'])):
        if build.is_relative_to(root) or root.is_relative_to(build):
            fail('new audit generation overlaps origin or prefix')
    exact(audit.json(owned(build / 'origin-info.json', audit)), info, 'complete failed-origin reconstruction')
    exact(audit.json(owned(build / 'source-plan.json', audit)), info['subset_plan'], 'new closed subset plan')
    index = audit.json(owned(build / 'origin-index.json', audit))
    expected_index = main.snapshot_index(info, build)
    exact(index, expected_index, 'complete original snapshot index')
    for source, row in index.items():
        audit.remember(source, row['sha256'], True)
        audit.remember(owned(row['snapshot'], audit), row['sha256'], True)
    exact_snapshot_tree(audit, build / 'origin-evidence', {r['snapshot'] for r in index.values()})
    manifest = audit.json(owned(build / 'copy-manifest.json', audit))
    expected_copies = {}
    for name in info['subset_plan']['order']:
        for suffix, key in (('.v', 'source_sha256'), ('.vo', 'object_sha256')):
            audit.remember(owned(build / (name + suffix), audit), info['modules'][name][key])
        path = owned(build / 'copies' / (name + '.json'), audit)
        exact(audit.json(path), copy_record(name, info, build, request['origin_spec']['sha256']), 'new exact copy lineage')
        expected_copies[name] = sha(path)
    exact(manifest, expected_copies, 'complete new copy manifest')
    for suffix in ('.v', '.vo'):
        audit.files(build, '*' + suffix, [build / (n + suffix) for n in info['modules']])
    audit.files(build / 'copies', '*', [build / 'copies' / (n + '.json') for n in info['modules']])
    environment = audit.json(owned(build / 'runtime-environment.json', audit), request['environment_sha256'])
    interpreter = environment.get('producer_interpreter', {})
    expected_env = environment_manifest(prefix, build, info, producer_sha,
        {'path': interpreter.get('path'), 'sha256': interpreter.get('sha256')}, audit)
    exact(environment, expected_env, 'exact runtime environment manifest')
    for name in ('runtime-home', 'runtime-tmp'):
        audit.private_directory(build / name, build)
        audit.files(build / name, '*', [])
    preflight = audit.json(owned(build / 'preflight.json', audit), preflight_sha)
    exact(preflight, preflight_record(build, request_sha, request, info), 'complete prepared preflight')
    for path in controls(build, request):
        audit.remember(path, metadata=True)
    audit.recheck(); code_guard(); audit.check_bindings()
    issuer.supported_prefix_topology(prefix, info['library_sha256'])
    return {'build': str(build), 'request': request, 'preflight': preflight, 'environment': environment, 'info': info}, audit

def command_spec(label, prepared):
    build = Path(prepared['build'])
    info = prepared['info']
    order = info['subset_plan']['order']
    prefix = Path(info['prefix'])
    if label in ('coqdep_sort', 'coqdep_adjacency'):
        extra = ['-sort'] if label == 'coqdep_sort' else []
        command = [str(prefix / 'bin/coqdep'), *extra, '-R', '.', 'ConLeche', *[n + '.v' for n in order]]
        inputs = [build / (n + '.v') for n in order]
        limits = policy(120, GIB)
    elif label == 'recursive_kernel':
        command = [str(prefix / 'bin/coqchk'), '-silent', '-o', '-R', '.', 'ConLeche', *['ConLeche.' + n for n in info['subset_plan']['targets']]]
        inputs = [build / (n + suffix) for n in order for suffix in ('.v', '.vo')]
        limits = policy(3600, 16 * GIB)
    else:
        fail('unknown new proof command role')
    return command, inputs + controls(build, prepared['request']), limits

ROLES = ('coqdep_sort', 'coqdep_adjacency', 'recursive_kernel')

NEW_REQUEST_KEYS = {'schema', 'started_utc', 'command', 'cwd', 'runner_sha256',
                    'full_port_complete', 'proof_acceptance', 'scope', 'policy',
                    'status', 'exit_code', 'failure', 'executable', 'inputs', 'expected_outputs'}
NEW_RECEIPT_KEYS = NEW_REQUEST_KEYS | {'minimum_headroom_bytes', 'sampled_peak_group_rss_bytes',
                    'leader', 'outputs', 'finished_utc', 'elapsed_seconds', 'children_peak_rss_kib',
                    'children_peak_scope', 'evidence_files'}
NEW_RAW_FILES = {'request.json', 'admission.json', 'command.log', 'samples.jsonl', 'final-memory.json'}

def check_new_receipt(audit, row, command, build, inputs, outputs, tool_hash, limits):
    """Strict reconstruction for NEW runner records; old validators stay frozen."""
    receipt, attempt = main.check_receipt(audit, row, command, build, inputs, outputs, tool_hash, limits)
    request = audit.json(attempt / 'request.json')
    keys(request, NEW_REQUEST_KEYS, 'new runner request')
    keys(receipt, NEW_RECEIPT_KEYS, 'new runner receipt')
    for record in (request, receipt):
        exact(record['schema'], 1, 'new runner primitive schema')
        exact(record['scope'], 'command execution evidence only', 'new runner scope')
        issuer.utc(record['started_utc'])
    # Historical helpers use Python equality (1 == 1.0). NEW requests and
    # policies must match the reconstructed primitive representation exactly.
    for field in NEW_REQUEST_KEYS - {'status', 'exit_code', 'failure'}:
        exact(request[field], receipt[field], 'new exact shared request/receipt field ' + field)
    exact(receipt['policy'], limits, 'new exact independently reconstructed policy')
    exact(request['status'], 'not_started', 'new request startup status')
    if request['exit_code'] is not None or request['failure'] is not None or receipt['failure'] is not None:
        fail('new runner initial exit/failure and passed terminal failure must be null')
    exact(request['started_utc'], receipt['started_utc'], 'new runner shared start timestamp')
    if issuer.utc(receipt['finished_utc']) < issuer.utc(receipt['started_utc']):
        fail('new runner finish precedes its recorded start')
    if set(receipt['evidence_files']) != NEW_RAW_FILES:
        fail('exact five new runner raw files required')
    uint(receipt['children_peak_rss_kib'], 'new cumulative child rusage')
    exact(receipt['children_peak_scope'], 'Linux cumulative child rusage for this runner process', 'new rusage scope')
    def process_shape(record):
        keys(record, {'pid', 'state', 'ppid', 'pgrp', 'start_ticks', 'rss_bytes'}, 'new recorded process')
        for name in ('pid', 'ppid', 'pgrp', 'start_ticks', 'rss_bytes'):
            uint(record[name], 'new process ' + name)
        if type(record['state']) is not str or len(record['state']) != 1:
            fail('new recorded process state must be one character')
    def memory_shape(record):
        keys(record, {'utc', 'host_total_bytes', 'host_available_bytes', 'cgroups', 'effective_headroom_bytes', 'scope'}, 'new memory sample')
        issuer.utc(record['utc'])
        exact(record['scope'], 'visible cgroup v2 ancestors; host ancestors outside namespace are unobservable', 'new memory observation scope')
        if type(record['cgroups']) is not list:
            fail('new cgroup ancestry must be a list')
        for group in record['cgroups']:
            keys(group, {'path', 'usage_bytes', 'limits_bytes', 'events'}, 'new cgroup sample')
            if type(group['events']) is not dict:
                fail('new cgroup events must be a mapping')
    process_shape(receipt['leader'])
    for name in ('admission.json', 'final-memory.json'):
        memory_shape(audit.json(attempt / name))
    for line in (attempt / 'samples.jsonl').read_text().splitlines():
        sample = main.strict_json(line)
        keys(sample, {'memory', 'members', 'elapsed_seconds'}, 'new process-group sample')
        memory_shape(sample['memory'])
        if type(sample['members']) is not list:
            fail('new recorded process members must be a list')
        for member in sample['members']:
            process_shape(member)
    verify_new_resources(audit, receipt, attempt, limits)
    return receipt, attempt

def application_record(label, prepared, request_sha, preflight_sha):
    command, _, _ = command_spec(label, prepared)
    return {'schema': 'rocq_failed_main_prefix_environment_application_v4', 'label': label,
            'ordinal': ROLES.index(label), 'request_sha256': request_sha, 'preflight_sha256': preflight_sha,
            'environment_sha256': prepared['request']['environment_sha256'],
            'environment': prepared['environment']['environment'], 'command': command,
            'cwd': prepared['build'], 'producer_sha256': prepared['request']['producer_sha256'],
            'runner_sha256': ext.FROZEN['linux_job.py'], 'application_checked': True, **FLAGS}

def verify_commands(prepared, request_sha, preflight_sha, commands, audit):
    if type(commands) is not list or len(commands) != 3:
        fail('exactly two fresh dependency commands then new whole kernel required')
    build, info = Path(prepared['build']), prepared['info']
    summary = None
    sort_order = None
    for label, row in zip(ROLES, commands):
        keys(row, {'label', 'receipt', 'receipt_sha256'}, 'new command reference')
        if row['label'] != label:
            fail('new mandatory command order differs')
        app = build / 'environment-applications' / (label + '.json')
        exact(audit.json(owned(app, audit)), application_record(label, prepared, request_sha, preflight_sha), 'applied environment record')
        command, inputs, limits = command_spec(label, prepared)
        tool = 'coqchk' if label == 'recursive_kernel' else 'coqdep'
        receipt, attempt = check_new_receipt(audit, row, command, build, inputs + [app], [], info['tool_sha256'][tool], limits)
        post = {'schema': 'rocq_failed_main_prefix_environment_result_v4', 'label': label,
                'application_sha256': sha(app), 'receipt': row['receipt'], 'receipt_sha256': row['receipt_sha256'],
                'environment_sha256': prepared['request']['environment_sha256'], 'post_environment_unchanged': True, **FLAGS}
        exact(audit.json(owned(build / 'environment-results' / (label + '.json'), audit)), post, 'post-command environment linkage')
        log = (attempt / 'command.log').read_text()
        if label == 'coqdep_sort':
            # Valid topological orders can differ on independent modules.
            # Retain the observed order without changing the historical plan.
            sort_order = ext.parse_sort(log, info['subset_plan'])
        elif label == 'coqdep_adjacency':
            ext.fresh.dependency_adjacency(log, info['subset_plan']['modules'], build, Path(info['prefix']))
        else:
            summary = ext.fresh.kernel_summary(log)
    for directory in ('environment-applications', 'environment-results'):
        audit.files(build / directory, '*', [build / directory / (n + '.json') for n in ROLES])
    audit.files(build / 'evidence', '*', [Path(r['receipt']).parent for r in commands], directories=True)
    return {'assumption_categories': summary, 'coqdep_sort_order': sort_order}

def checked_plan(plan):
    main.false_flags(plan)
    if (type(plan.get('order')) is not list or type(plan.get('targets')) is not list or
            type(plan.get('modules')) is not dict or not all(type(n) is str for n in plan['order'] + plan['targets'])):
        fail('strict source plan container types required')
    order, entries, targets = ext.validate_plan(plan)
    if ('schema' in plan and (type(plan['schema']) is not int or plan['schema'] != 1)) or ('module_count' in plan and (type(plan['module_count']) is not int or plan['module_count'] != len(order))):
        fail('historical source plan schema/count differs')
    for name, entry in entries.items():
        keys(entry, {'path', 'sha256', 'imports'}, 'source entry')
        if type(entry['imports']) is not list or not all(type(x) is str for x in entry['imports']):
            fail('source imports must be string list')
    return order, entries, targets

def verify_archive(spec, build, plan, audit):
    """Hash stream only; never extract, rewrite original paths or read current .v labels."""
    bindings = spec['bindings']
    manifest = record(bindings['archive_manifest'], audit)
    if manifest.get('schema') != 'whole_failed_main_generation_archive_manifest_v1':
        fail('unsupported historical archive manifest')
    main.false_flags(manifest)
    for name in ('whole_generation_included', 'archive_all_regular_file_bytes_rehashed',
                 'archive_complete_member_set_equal', 'before_after_byte_and_identity_inventory_equal'):
        if manifest.get(name) is not True:
            fail('archive preservation claim missing: ' + name)
    before = record(bindings['inventory_before'], audit)
    after = record(bindings['inventory_after'], audit)
    exact(before, after, 'historical before/after inventory')
    for name in ('inventory_before', 'inventory_after'):
        exact(manifest[name], bindings[name], 'archive inventory reference')
    archive = ref(bindings['archive'], audit, False)
    if manifest['archive'].get('sha256') != bindings['archive']['sha256'] or Path(manifest['archive']['path']) != archive:
        fail('archive manifest binding differs')
    if type(manifest['archive'].get('bytes')) is not int or archive.stat().st_size != manifest['archive']['bytes']:
        fail('archive byte count differs')
    entries = before.get('entries')
    if type(entries) is not dict:
        fail('archive entries required')
    # The pinned historical writer adds this inventory after walking the
    # generation and external inputs. It is deliberately not self-inventoried.
    # No other unlisted member or preservation namespace is supported.
    sidecar_name = 'preservation/inventory-before.json'
    if sidecar_name in entries:
        fail('inventory sidecar must not be an ordinary inventory entry')
    sidecar_path = ref(bindings['inventory_before'], audit)
    sidecar_stat = sidecar_path.lstat()
    if not stat.S_ISREG(sidecar_stat.st_mode) or sidecar_stat.st_nlink != 1:
        fail('inventory sidecar source must be a singly linked regular file')
    historical = {str(ext.ROOT / row['path']): row['sha256'] for row in plan['modules'].values()}
    wanted = {'external' + path: digest for path, digest in historical.items()}
    seen, found, generation_files, generation_dirs = set(), set(), set(), set()
    def original_identity(path, row):
        observed = Path(path).lstat()
        fields = {'device': observed.st_dev, 'inode': observed.st_ino, 'mode': observed.st_mode,
                  'nlink': observed.st_nlink, 'mtime_ns': observed.st_mtime_ns, 'ctime_ns': observed.st_ctime_ns}
        for field, value in fields.items():
            if field not in row or type(row[field]) is not int or row[field] != value:
                fail('archived canonical original file identity changed: ' + str(path))
    with tarfile.open(archive, 'r|gz') as stream:
        for member in stream:
            name = member.name.rstrip('/')
            if name in seen or PurePosixPath(name).is_absolute() or '..' in PurePosixPath(name).parts:
                fail('duplicate or unsafe archive member')
            seen.add(name)
            if name == sidecar_name:
                # Match precisely the PAX representation produced by the
                # historical tarfile.add call. Python's writer serializes the
                # stat mtime float as a decimal string; it does not retain all
                # nanoseconds. Do not claim a stronger timestamp precision.
                if (member.name != sidecar_name or member.type != tarfile.REGTYPE or member.linkname or member.sparse is not None or
                        member.size != sidecar_stat.st_size or member.mode != stat.S_IMODE(sidecar_stat.st_mode) or
                        member.uid != sidecar_stat.st_uid or member.gid != sidecar_stat.st_gid or
                        member.mtime != sidecar_stat.st_mtime or
                        member.pax_headers != {'mtime': str(sidecar_stat.st_mtime)}):
                    fail('inventory sidecar archive type/size/metadata differs')
                with stream.extractfile(member) as handle:
                    digest = hashlib.file_digest(handle, 'sha256').hexdigest()
                if digest != bindings['inventory_before']['sha256']:
                    fail('inventory sidecar bytes differ from pinned before inventory')
                continue
            if name == 'generation' and member.isdir() and name not in entries:
                continue
            row = entries.get(name)
            if type(row) is not dict:
                fail('unlisted archive member: ' + name)
            if member.isdir():
                if row.get('kind') != 'directory':
                    fail('archive directory type differs')
                if name.startswith('generation/'):
                    generation_dirs.add(str(build / name.removeprefix('generation/')))
                continue
            if not member.isfile() or row.get('kind') != 'file':
                fail('unsupported nonregular archived entry: ' + name)
            with stream.extractfile(member) as handle:
                digest = hashlib.file_digest(handle, 'sha256').hexdigest()
            if digest != anchor(row.get('sha256')) or type(row.get('size')) is not int or member.size != row['size']:
                fail('archived regular bytes differ: ' + name)
            original = row.get('original_path')
            if type(original) is not str or not Path(original).is_absolute():
                fail('archive original path missing')
            if name.startswith('generation/'):
                if original != str(build / name.removeprefix('generation/')):
                    fail('generation archive original path differs')
                generation_files.add(original)
                original_identity(original, row)
                audit.remember(original, digest, Path(original).suffix not in ('.v', '.vo', '.vos', '.vok', '.glob', '.aux'))
            elif name.startswith('external/'):
                if name != 'external' + original:
                    fail('external archive path differs')
                if original in historical:
                    if digest != historical[original]:
                        fail('historical repository provenance differs')
                    found.add(name)
                else:
                    original_identity(original, row)
                    audit.remember(original, digest, True)
            else:
                fail('unsupported archive namespace')
    if seen - {'generation'} != (set(entries) - {'generation'}) | {sidecar_name} or found != set(wanted):
        fail('complete archive member/provenance set differs')
    # Binding checks retain inode, bytes and nanosecond stat identity across
    # the whole audit, separately from the writer's coarser PAX timestamp.
    audit.bind(sidecar_path)
    audit.tree(build, generation_files)
    if {str(p) for p in build.rglob('*') if p.is_dir()} != generation_dirs:
        fail('complete frozen generation directory set differs')
    audit.topology(build)
    return {'archive_sha256': bindings['archive']['sha256'], 'historical_sources': historical,
            'generation_file_count': len(generation_files)}

def failed_receipt(audit, refrow, command, build, inputs, output, tool_hash, expected_policy):
    path = ref(refrow, audit)
    receipt = audit.json(path, refrow['sha256'])
    attempt = path.parent
    request = audit.json(attempt / 'request.json')
    for row in (receipt, request):
        main.false_flags(row)
    expected = {'command': command, 'cwd': str(build),
                'schema': 1, 'scope': 'command execution evidence only',
                'runner_sha256': ext.FROZEN['linux_job.py'],
                'executable': {'path': str(audit.bind(command[0])), 'sha256': tool_hash},
                'inputs': {str(audit.bind(p)): audit.remember(p) for p in inputs},
                'expected_outputs': [str(output)], 'policy': expected_policy}
    for key, value in expected.items():
        exact(receipt.get(key), value, 'failed receipt ' + key)
        exact(request.get(key), value, 'failed request ' + key)
    if receipt.get('status') != 'command_failed' or type(receipt.get('exit_code')) is not int or receipt['exit_code'] != 1:
        fail('only actual first compiler exit1 failure supported')
    if 'outputs' in receipt or output.exists() or output.is_symlink():
        fail('failed compiler must not supply an object')
    if (receipt.get('failure') != 'RuntimeError: nonzero command exit' or request.get('status') != 'not_started' or
            request.get('exit_code') is not None or request.get('failure') is not None):
        fail('failed receipt/request status differs')
    leader = receipt.get('leader')
    if (type(leader) is not dict or uint(leader.get('pid'), 'failed leader PID') == 0 or
            uint(leader.get('pgrp'), 'failed leader PGRP') != leader['pid'] or uint(leader.get('start_ticks'), 'failed leader start ticks') == 0):
        fail('recorded failed compiler group identity required')
    raw = receipt.get('evidence_files')
    if type(raw) is not dict or set(raw) != {'request.json', 'admission.json', 'command.log', 'samples.jsonl'}:
        fail('exact four raw failure files required')
    for name, digest in raw.items():
        audit.remember(attempt / name, digest, True)
    audit.files(attempt, '*', [attempt / name for name in (*raw, 'receipt.json')])
    main.reviewed.valid_policy(receipt['policy'])
    return receipt

def verify_failed_origin(spec, audit=None):
    """Reconstruct only a closed first-failure prefix; no old success API invoked."""
    code_guard()
    audit = audit or Audit()
    keys(spec, {'schema', 'prefix', 'bindings', 'boundary', *FLAGS}, 'failed origin specification')
    flags(spec)
    if spec['schema'] != ORIGIN_SCHEMA:
        fail('unsupported failed-origin specification')
    keys(spec['bindings'], REF_NAMES, 'failed-origin bindings')
    b = spec['bindings']
    prefix = main.path_arg(spec['prefix'], audit)
    issuer.supported_prefix_topology(prefix)
    for name, digest in {**PINNED, Path(__file__).name: SELF_SHA}.items():
        audit.remember(CLOUD / name, digest, True)
    result_path = ref(b['result'], audit)
    build = result_path.parent
    if result_path.name != 'main-partial-extension-result.json':
        fail('wrong failed Main result name')
    for name in ('identity', 'request'):
        if ref(b[name], audit) != build / (name + '.json'):
            fail('failed Main control path differs')
    result, identity, request = (record(b[name], audit) for name in ('result', 'identity', 'request'))
    main.false_flags(result); main.false_flags(identity)
    keys(result, {'schema', 'status', 'driver_sha256', 'partial_certificate_sha256', 'commands',
                  'resource_contract', 'proof_acceptance', 'full_port_complete', 'scope', 'exception'}, 'failed Main result')
    if (result['schema'] != 'rocq_main_partial_extension_result_v1' or result['status'] != 'not_passed' or
            result['driver_sha256'] != main.PRODUCER_SHA or type(result['exception']) is not str or not result['exception']):
        fail('exact failed1b44 result required; no successful/chained origin')
    main.validate_request(request, build, prefix, audit)
    launch = record(b['launch'], audit)
    main.false_flags(launch)
    parsed = issuer.owned_argv(launch.get('command_argv'), audit)
    # Preserve the literal launch-option spellings before canonical comparison;
    # the actual request alone cannot retain an independently supplied alias.
    main.validate_request(parsed, build, prefix, audit)
    exact(main.reviewed.canonical_request(parsed), main.reviewed.canonical_request(request), 'literal Main launch/request')
    for field in ('driver_sha256', 'plan_sha256', 'source_pins_sha256'):
        exact(launch.get(field), identity[field], 'launch ' + field)
    outer = record(b['outer'], audit)
    if outer.get('schema') != 'actual_outer_session_collection_v1' or type(outer.get('result', {}).get('exit_code')) is not int or outer['result']['exit_code'] != 1:
        fail('independent actual outer exit1 collection required')
    observed = main.strict_json(outer['result']['output'])
    if (type(observed.get('outer_exit_code')) is not int or observed['outer_exit_code'] != 1 or
            observed.get('request_sha256') != b['request']['sha256'] or observed.get('expected_request_matches') is not True or
            observed.get('full_port_complete') is not False):
        fail('outer collection/request linkage differs')
    issuer.utc(outer['collected_utc']); issuer.utc(observed['finished_utc'])
    plan_path, pins_path = (main.path_arg(request[name], audit) for name in ('plan', 'source_pins'))
    plan = audit.json(build / 'source-plan.json', identity['plan_sha256'])
    pins = audit.json(build / 'source-pins.json', identity['source_pins_sha256'])
    exact(audit.json(plan_path, identity['plan_sha256']), plan, 'old full source plan')
    exact(audit.json(pins_path, identity['source_pins_sha256']), pins, 'old complete pins')
    order, entries, targets = checked_plan(plan)
    exact(pins, {n: entries[n]['sha256'] for n in order}, 'complete source pins')
    for name in order:
        audit.remember(build / (name + '.v'), entries[name]['sha256'])
    archive = verify_archive(spec, build, plan, audit)
    # Bind ultimate provenance lexically BEFORE frozen validators canonicalize it.
    origin_result = main.path_arg(request['partial_result'], audit)
    audit.topology(origin_result.parent)
    certificate = audit.json(origin_result, request['partial_result_sha256'])
    preflight = audit.json(origin_result.parent / 'preflight.json', certificate['preflight_sha256'])
    original_build = main.path_arg(preflight['origin_build'], audit)
    audit.topology(original_build)
    original_identity = audit.json(original_build / 'identity.json', certificate['origin_identity_sha256'])
    for path, digest in original_identity['source_provenance']['records'].items():
        audit.remember(path, digest, True)
    origin = old.verify_origin(origin_result, request['partial_result_sha256'], prefix)
    audit.absorb(origin)
    inherited = main.inherited_policies(audit, origin)
    reused = ext.select_reuse(origin['modules'], plan)
    if not reused:
        fail('failed Main must retain certified partial-origin copies')
    snapshots = main.snapshot_index(origin, build)
    for path, row in snapshots.items():
        audit.remember(path, row['sha256'], True)
        audit.remember(row['snapshot'], row['sha256'], True)
    audit.tree(build / 'origin-evidence', {r['snapshot'] for r in snapshots.values()})
    index = {'metadata': snapshots, 'origin_artifacts': origin['artifacts'],
             'partial_certificate': origin['certificate'], 'partial_certificate_sha256': origin['certificate_sha256'],
             'partial_preflight_sha256': origin['preflight_sha256'], 'partial_kernel_receipt': origin['partial_kernel_receipt'],
             'original_build': origin['original_build'], 'original_identity_sha256': origin['original_identity_sha256'],
             'all_origin_generations_must_remain_unchanged': True}
    exact(audit.json(build / 'origin-index.json', identity['origin_index_sha256']), index, 'Main complete origin index')
    expected_identity = {'schema': 'rocq_main_partial_extension_identity_v1', 'driver_sha256': main.PRODUCER_SHA,
        'resource_contract': old.resource_contract(), 'request_sha256': b['request']['sha256'],
        'pinned_helpers': {**old.PINNED, **ext.FROZEN}, 'plan_sha256': sha(plan_path), 'source_pins_sha256': sha(pins_path),
        'partial_certificate_sha256': origin['certificate_sha256'], 'partial_preflight_sha256': origin['preflight_sha256'],
        'original_identity_sha256': origin['original_identity_sha256'], 'origin_index_sha256': sha(build / 'origin-index.json'),
        'runtime': ext.runtime_paths(prefix), 'library_sha256': origin['library_sha256'], 'tool_sha256': origin['tool_sha256'],
        'reused_modules': sorted(reused), 'compile_modules': [n for n in order if n not in reused],
        'proof_acceptance': False, 'full_port_complete': False}
    exact(identity, expected_identity, 'failed Main full identity')
    for field in ('resource_contract', 'partial_certificate_sha256'):
        exact(result[field], identity[field], 'failed result ' + field)
    if result['scope'] != 'fresh Main partial-origin extension execution only; independent source/correspondence acceptance required':
        fail('failed Main scope differs')
    controls = [build / n for n in ('identity.json', 'request.json', 'source-plan.json', 'source-pins.json', 'origin-index.json')]
    controls += [plan_path, pins_path, origin_result, origin_result.parent / 'preflight.json',
                 CLOUD / 'rocq_extend_main_partial.py', *[CLOUD / n for n in [*old.PINNED, *ext.FROZEN]]]
    controls = list(dict.fromkeys(audit.bind(p) for p in controls))
    for p in controls:
        audit.remember(p, metadata=True)
    tools = {n: prefix / 'bin' / n for n in ('coqc', 'coqchk', 'coqdep', 'ocamlc')}
    for n, p in tools.items():
        audit.remember(p, origin['tool_sha256'][n])
    for relative, digest in origin['library_sha256'].items():
        audit.remember(prefix / relative, digest)
    for p in ext.runtime_paths(prefix).values():
        audit.bind(p)
    dep_sort = audit.json(build / 'coqdep.json')
    dep_adj = audit.json(build / 'dependency-adjacency.json')
    commands = []
    for label, row, extra in (('coqdep_sort', dep_sort, ['-sort']), ('coqdep_adjacency', dep_adj, [])):
        command = [str(tools['coqdep']), *extra, '-R', '.', 'ConLeche', *[n + '.v' for n in order]]
        _, attempt = main.check_receipt(audit, row, command, build, [build / (n + '.v') for n in order] + controls,
                                        [], origin['tool_sha256']['coqdep'], policy(120, GIB))
        text = (attempt / 'command.log').read_text()
        if extra:
            exact(row['order'], ext.parse_sort(text, plan), 'actual full sort')
        else:
            exact(row['imports'], ext.fresh.dependency_adjacency(text, entries, build, prefix), 'actual full adjacency')
        commands.append({'label': label, 'receipt': row['receipt'], 'receipt_sha256': row['receipt_sha256']})
    sorted_order = dep_sort['order']
    markers = {p.stem: audit.json(p) for p in (build / 'compiled').glob('*.json')}
    count = len(markers)
    if not count or count >= len(order) or set(markers) != set(sorted_order[:count]) or not reused <= set(markers):
        fail('first failed Main must follow complete contiguous successful prefix including reused copies')
    subset = old.partial.subset_plan(plan, set(markers))
    subset['schema'] = 'rocq_failed_main_prefix_source_plan_v4'
    subset['order'] = sorted_order[:count]
    subset['targets'] = [n for n in subset['order'] if n in subset['targets']]
    boundary = {'completed': subset['order'], 'failed': sorted_order[count], 'suffix': sorted_order[count:],
                'reused': sorted(reused), 'frontier': subset['targets']}
    exact(spec['boundary'], boundary, 'independently anchored completed boundary')
    compiled = [n for n in sorted_order[:count] if n not in reused]
    audit.files(build, '*.v', [build / (n + '.v') for n in order])
    audit.files(build, '*.vo', [build / (n + '.vo') for n in subset['order']])
    audit.files(build / 'compiled', '*.json', [build / 'compiled' / (n + '.json') for n in subset['order']])
    audit.files(build / 'copies', '*.json', [build / 'copies' / (n + '.json') for n in reused])
    modules = {}
    for name in subset['order']:
        marker = markers[name]
        main.false_flags(marker)
        deps = ext.dependencies(name, entries, build)
        objsha = audit.remember(build / (name + '.vo'), marker['object_sha256'])
        base = {'module': name, 'source_sha256': entries[name]['sha256'], 'object_sha256': objsha,
                'dependencies': deps, 'proof_acceptance': False, 'full_port_complete': False}
        if name in reused:
            copy = build / 'copies' / (name + '.json')
            copyrow = audit.json(copy, marker['copy_receipt_sha256'])
            exact(copyrow, old.copy_record(name, origin, build, deps), 'complete ultimate/partial/Main copy lineage')
            exact(objsha, origin['modules'][name]['object_sha256'], 'reused partial object')
            expected_marker = {**base, 'kind': 'reused_partial_certificate', 'copy_receipt': str(copy), 'copy_receipt_sha256': sha(copy)}
        else:
            expected_policy = old.compile_policy(name, entries[name]['sha256'])
            command = [str(tools['coqc']), '-q', '-R', '.', 'ConLeche', name + '.v']
            inputs = [build / (name + '.v')] + [build / (n + '.vo') for n in entries[name]['imports']] + controls
            main.check_receipt(audit, marker, command, build, inputs, [build / (name + '.vo')], origin['tool_sha256']['coqc'], expected_policy)
            expected_marker = {**base, 'kind': 'compiled', 'receipt': marker['receipt'], 'receipt_sha256': marker['receipt_sha256'], 'resource_policy': expected_policy}
            commands.append({'label': 'compile_' + name, 'receipt': marker['receipt'], 'receipt_sha256': marker['receipt_sha256']})
        exact(marker, expected_marker, 'exact Main completion marker')
        modules[name] = {'source_sha256': entries[name]['sha256'], 'object_sha256': objsha, 'imports': entries[name]['imports'],
                         'marker': pin(build / 'compiled' / (name + '.json')), 'kind': marker['kind'],
                         'lineage': copyrow if name in reused else {'receipt': marker['receipt'], 'receipt_sha256': marker['receipt_sha256']}}
    failed = boundary['failed']
    if type(result['commands']) is not list or len(result['commands']) != len(commands) + 1:
        fail('failed Main command list cardinality differs')
    last = result['commands'][-1]
    keys(last, {'label', 'receipt', 'receipt_sha256'}, 'last failed command reference')
    if last['label'] != 'compile_' + failed:
        fail('failed command is not first uncompleted module')
    lastref = {'path': last['receipt'], 'sha256': last['receipt_sha256']}
    inputs = [build / (failed + '.v')] + [build / (n + '.vo') for n in entries[failed]['imports']] + controls
    failed_row = failed_receipt(audit, lastref, [str(tools['coqc']), '-q', '-R', '.', 'ConLeche', failed + '.v'],
                                build, inputs, build / (failed + '.vo'), origin['tool_sha256']['coqc'], old.compile_policy(failed, entries[failed]['sha256']))
    commands.append(last)
    exact(result['commands'], commands, 'entire failed generation command history')
    audit.files(build / 'evidence', '*', [Path(r['receipt']).parent for r in commands], directories=True)
    if old.verify_origin(origin_result, request['partial_result_sha256'], prefix) != origin:
        fail('recursive partial origin changed')
    audit.recheck()
    if ext.fresh.libraries(prefix) != identity['library_sha256']:
        fail('complete historical toolchain inventory changed')
    code_guard(); audit.check_bindings()
    issuer.supported_prefix_topology(prefix, identity['library_sha256'])
    info = {'build': str(build), 'prefix': str(prefix), 'plan': plan, 'subset_plan': subset, 'boundary': boundary,
            'modules': modules, 'library_sha256': identity['library_sha256'], 'tool_sha256': identity['tool_sha256'],
            'runtime': identity['runtime'], 'inherited_resource_policies': inherited, 'archive': archive,
            'failed_receipt': lastref, 'failed_leader': failed_row.get('leader'), 'origin': origin,
            'metadata': dict(audit.metadata), 'artifacts': dict(audit.artifacts)}
    return info, audit

code_guard()
