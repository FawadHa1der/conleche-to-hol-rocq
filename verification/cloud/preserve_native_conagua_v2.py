#!/usr/bin/env python3
"""Source-reviewed terminal-only ConAgua archive, with retained byte/identity guards.

No execution, locks, /proc scans or import-time evidence reads. Actual use needs
root's separately anchored, collected terminal/audit and raw absence records.
"""
import argparse
import collections
import contextlib
import datetime
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import re
import stat
import tarfile

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
PROOF = Path('/workspace/.proof-native')
PROJECT = PROOF / 'native-builds/v1/con-agua'
OUTPUT = PROOF / 'native-core-attempts/conagua-default-v1'
ATTEMPT = PROOF / 'native-core-jobs-v1/conagua/20261204T062720-214457ab7b844ec0a7f93e59cbbafd99'
LAUNCH = CLOUD / 'native-conagua-root-serial-launch-plan-v1.json'
LAUNCH_SHA = '5492e6f44d18e0959b1e969515677b8c9526f3818d791945b12d966fee660de1'
AUDITOR = CLOUD / 'review_native_conagua.py'
AUDITOR_SHA = 'd6822f2384f38d50c82b0cfd4e1c4ac2da865e3a7f455fbb20d65b0cd226798c'
PYTHON_ALIAS = Path('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3')
PYTHON_TARGET = PYTHON_ALIAS.with_name('python3.12')
PYTHON_SHA = 'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
FIXED_CONTROLS = {
    CLOUD/'review_native_conleche_v2.py': 'df7e701cee75170e43471118bd8307778a8b910861f3453c219cb3e6225e62dc',
    CLOUD/'hol_evidence.py': 'd64aff2e146cdeee8f11af1d85c46eb8d8847d69efbf90264862847a4f12efaa',
    CLOUD/'evidence/launch-native-conagua-default-actual-v1.py': '7e5aa09ac5b0602f413d945fe1883b7099c0c7ce611a4c229a63cafc15565c36',
}
FLAGS = {'proof_acceptance': False, 'full_port_complete': False}
REF_KEYS = {'outer_collection', 'outer_outcome', 'preflight', 'group_absence',
            'strict_audit', 'strict_audit_collection', 'receipt', 'phase', 'artifacts', 'outer_log'}
PART_LIMIT = 64 * 1024**2
SPLIT_THRESHOLD = 100_000_000


def require(value, message):
    if not value:
        raise ValueError(message)


def digest(value):
    require(type(value) is str and re.fullmatch('[0-9a-f]{64}', value), 'invalid explicit SHA256')
    return value


def strict_json(text):
    def pairs(rows):
        out = {}
        for key, value in rows:
            require(key not in out, 'duplicate JSON key')
            out[key] = value
        return out
    def floating(value):
        out = float(value)
        require(math.isfinite(out), 'nonfinite JSON float')
        return out
    return json.loads(text, object_pairs_hook=pairs, parse_float=floating,
                      parse_constant=lambda value: require(False, 'nonfinite JSON constant'))


def read(path):
    """Convenience for external fixture readers; terminal code uses Observer.json."""
    return strict_json(Path(path).read_bytes())


def absolute(value):
    require(type(value) is str, 'path must be a string')
    p = Path(value)
    require(p.is_absolute() and '..' not in p.parts and str(p) == value, 'noncanonical lexical path')
    return p


def metadata(path):
    s = path.lstat()
    return {key: getattr(s, 'st_' + key) for key in
            ('mode', 'uid', 'gid', 'dev', 'ino', 'nlink', 'size', 'mtime_ns', 'ctime_ns')}


def dir_identity(path):
    s = metadata(path)
    require(stat.S_ISDIR(s['mode']), 'real directory ancestry required: ' + str(path))
    return {key: s[key] for key in ('mode', 'uid', 'gid', 'dev', 'ino')}


def ancestry(paths):
    rows = {}
    for path in paths:
        for parent in path.parents:
            rows[str(parent)] = dir_identity(parent)
    return rows


def verify_ancestry(rows):
    for name, expected in rows.items():
        require(dir_identity(Path(name)) == expected, 'ancestor identity changed')


def file_record(path, retain=False, exclusive=False):
    """One read supplies both digest and optional JSON bytes, with same-inode checks."""
    ancestry([path])
    before = metadata(path)
    require(stat.S_ISREG(before['mode']), 'regular file leaf required: ' + str(path))
    require(not exclusive or before['nlink'] == 1, 'exclusive output ownership required')
    h, chunks = hashlib.sha256(), []
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    fd = os.open(path, flags)
    with os.fdopen(fd, 'rb') as stream:
        f = os.fstat(stream.fileno())
        require(all(getattr(f, 'st_' + key) == value for key, value in before.items()), 'opened file identity differs')
        while block := stream.read(1024**2):
            h.update(block)
            if retain:
                chunks.append(block)
        f = os.fstat(stream.fileno())
        require(all(getattr(f, 'st_' + key) == value for key, value in before.items()), 'file changed while reading')
    require(metadata(path) == before, 'file identity changed while reading')
    return {**before, 'kind': 'file', 'sha256': h.hexdigest()}, b''.join(chunks) if retain else None


def sha(path):
    return file_record(Path(path))[0]['sha256']


class Observer:
    def __init__(self):
        self.files = {}
        self.aliases = {}
        self.ancestors = {}

    def file(self, path, expected, json_data=False, exclusive=False):
        path = absolute(str(path)); digest(expected)
        current = ancestry([path])
        for name, row in current.items():
            require(name not in self.ancestors or self.ancestors[name] == row, 'ancestor changed between controls')
            self.ancestors[name] = row
        if path.is_symlink():
            require(path == PYTHON_ALIAS and expected == PYTHON_SHA and not json_data and not exclusive,
                    'unknown control leaf alias')
            row = identity(path)
            require(row['resolved'] == str(PYTHON_TARGET) and not PYTHON_TARGET.is_symlink(), 'Python alias target differs')
            require(path not in self.aliases or self.aliases[path] == row, 'Python alias identity changed')
            self.aliases[path] = row
            answer = self.file(PYTHON_TARGET, expected)
            require(identity(path) == row, 'Python alias changed during target read')
            return answer
        row, raw = file_record(path, retain=json_data, exclusive=exclusive)
        require(row['sha256'] == expected, 'anchored bytes differ: ' + str(path))
        require(path not in self.files or self.files[path] == row, 'input identity changed')
        self.files[path] = row
        return strict_json(raw) if json_data else row

    def json(self, ref):
        require(type(ref) is dict and set(ref) == {'path', 'sha256'}, 'invalid reference')
        return self.file(absolute(ref['path']), digest(ref['sha256']), json_data=True)

    def recheck(self):
        verify_ancestry(self.ancestors)
        for path, row in self.aliases.items():
            require(identity(path) == row, 'retained Python alias changed')
        for path, expected in self.files.items():
            require(file_record(path)[0] == expected, 'retained input changed: ' + str(path))
        verify_ancestry(self.ancestors)
        for path, row in self.aliases.items():
            require(identity(path) == row, 'retained Python alias changed')


def primitive_int(value, minimum=0):
    require(type(value) is int and value >= minimum, 'primitive integer required')
    return value


def false_flags(row):
    require(all(row.get(key) is False for key in FLAGS), 'false acceptance flags required')


def stamp(value):
    require(type(value) is str, 'timestamp must be a string')
    t = datetime.datetime.fromisoformat(value.replace('Z', '+00:00'))
    require(t.tzinfo is not None and t.utcoffset() == datetime.timedelta(0), 'UTC timestamp required')
    return t


def leader_gate(row):
    require(type(row) is dict and set(row) == {'pid', 'ppid', 'pgrp', 'start_ticks'}, 'leader fields differ')
    for key in row:
        primitive_int(row[key], 1)
    require(row['pgrp'] == row['pid'], 'leader must own group')


def collection_gate(row, schema, session=None):
    require(row.get('schema') == schema and type(row.get('arguments')) is dict and
            type(row.get('tool_result')) is dict, 'collection schema differs')
    false_flags(row); stamp(row['recorded_utc'])
    result = row['tool_result']
    require(primitive_int(result['exit_code']) == 0 and type(result['output']) is str, 'collection did not exit zero')
    require(row['tool'] in ('write_stdin', 'exec_command'), 'unknown collection tool')
    top, nested = row.get('session_id'), row['arguments'].get('session_id')
    if row['tool'] == 'write_stdin':
        primitive_int(top, 1); require(nested == top and type(nested) is int, 'session identifiers differ')
    else:
        require(top is None and nested is None, 'synchronous collection has a session')
    if session is not None:
        require(row['tool'] == 'write_stdin' and top == session, 'wrong original outer session')
    return strict_json(result['output'])


def group_gate(scan, receipt_ref, outcome):
    require(set(scan) == {'schema', 'receipt', 'leader', 'started_utc', 'finished_utc',
                         'observations', 'members', 'errors', 'disappeared', *FLAGS}, 'group scan fields differ')
    require(scan['schema'] == 'native_conagua_post_terminal_group_absence_v1' and scan['receipt'] == receipt_ref,
            'group scan receipt/schema differs')
    false_flags(scan); leader_gate(scan['leader'])
    require(stamp(outcome['finished_utc']) <= stamp(scan['started_utc']) <= stamp(scan['finished_utc']), 'scan before terminal')
    for key in ('observations', 'members', 'errors', 'disappeared'):
        require(type(scan[key]) is list, 'scan array required')
    require(scan['members'] == [] and scan['errors'] == [], 'group members/errors observed')
    seen, identities = set(), set()
    for row in scan['observations']:
        require(set(row) == {'pid', 'pgrp', 'start_ticks', 'state', 'raw_stat'}, 'observation fields differ')
        for key in ('pid', 'pgrp', 'start_ticks'):
            primitive_int(row[key], 1)
        require(row['state'] in ('R', 'S', 'D', 'Z', 'T', 't', 'X', 'x', 'K', 'W', 'P', 'I'), 'unknown proc state')
        require(type(row['raw_stat']) is str, 'raw stat required')
        match = re.fullmatch(r'([0-9]+) \((.*)\) ([\s\S]+)', row['raw_stat'].rstrip('\n'))
        require(match is not None, 'invalid raw stat')
        fields = match[3].split()
        require(len(fields) >= 20 and fields[0] == row['state'] and int(match[1]) == row['pid'] and
                int(fields[2]) == row['pgrp'] and int(fields[19]) == row['start_ticks'], 'raw stat identity disagrees')
        require(all(re.fullmatch(r'-?[0-9]+', value) for value in fields[1:]), 'raw stat numeric field differs')
        require(row['pid'] not in seen and (row['pid'], row['start_ticks']) not in identities, 'duplicate observation')
        seen.add(row['pid']); identities.add((row['pid'], row['start_ticks']))
        require(row['pgrp'] != scan['leader']['pgrp'], 'owned group member observed')
    disappeared = scan['disappeared']
    for pid in disappeared:
        primitive_int(pid, 1)
    require(len(set(disappeared)) == len(disappeared) and not seen.intersection(disappeared), 'duplicate/disagreed disappeared pid')


def terminal_gate(spec, watch):
    require(set(spec) == {'schema', 'authorization', 'preserver_sha256', 'references',
                         'extra_controls', 'output_directory', *FLAGS}, 'spec keys')
    require(spec['schema'] == 'native_conagua_terminal_preservation_request_v2' and
            spec['authorization'] == 'root_authorized_readonly_after_collected_terminal_group_absent_and_strict_audit',
            'explicit post-terminal coordinator authorization required')
    false_flags(spec); watch.file(Path(__file__).absolute(), digest(spec['preserver_sha256']))
    refs = spec['references']; require(type(refs) is dict and set(refs) == REF_KEYS, 'terminal packet incomplete')
    keys = ['outer_collection', 'outer_outcome', 'preflight', 'group_absence', 'strict_audit', 'strict_audit_collection']
    packet = {k: watch.json(refs[k]) for k in keys}
    collection, outcome, preflight, scan, audit = (packet[k] for k in ('outer_collection', 'outer_outcome', 'preflight', 'group_absence', 'strict_audit'))
    require(outcome.get('schema') == 'native_conagua_default_actual_outer_outcome_v1' and
            preflight.get('schema') == 'native_conagua_default_actual_launch_preflight_v1', 'outer/preflight schema differs')
    false_flags(outcome); false_flags(preflight)
    require(primitive_int(outcome['outer_exit_code']) == 0, 'outer exit differs')
    require(stamp(outcome['started_utc']) <= stamp(outcome['finished_utc']), 'outer timestamps reversed')
    stamp(preflight['recorded_utc'])
    require(collection_gate(collection, 'native_conagua_default_actual_outer_session_collection_v1', 2970) == outcome,
            'collection/outcome mismatch')
    require(stamp(outcome['finished_utc']) <= stamp(collection['recorded_utc']), 'collection predates terminal')
    group_gate(scan, refs['receipt'], outcome)
    audit_output = collection_gate(packet['strict_audit_collection'], 'native_conagua_default_strict_audit_outer_session_collection_v1')
    require(audit_output['path'] == refs['strict_audit']['path'] and audit_output['sha256'] == refs['strict_audit']['sha256'],
            'audit collection/report anchor differs')
    require(audit['schema'] == 'native_conagua_completed_phase_audit_v1' and
            audit['status'] in ('completed_build_integrity_verified_warning_review_pending', 'completed_build_integrity_verified_no_warnings') and
            audit['review_script_sha256'] == AUDITOR_SHA, 'strict audit scope/status differs')
    false_flags(audit)
    require(absolute(refs['receipt']['path']) == ATTEMPT/'receipt.json' and
            absolute(refs['phase']['path']) == OUTPUT/'phase.json' and
            absolute(refs['artifacts']['path']) == OUTPUT/'artifacts.json', 'wrong native generation')
    require(audit['receipt'] == refs['receipt']['path'] and audit['receipt_sha256'] == refs['receipt']['sha256'] and
            audit['phase_sha256'] == refs['phase']['sha256'] and audit['artifacts_sha256'] == refs['artifacts']['sha256'], 'strict audit anchors differ')
    launch = watch.json({'path': str(LAUNCH), 'sha256': LAUNCH_SHA}); watch.file(AUDITOR, AUDITOR_SHA)
    require(outcome['command_argv'] == preflight['command_argv'] == launch['command_argv'], 'launch differs')
    expected_audit = [launch['command_argv'][0], '-I', '-B', str(AUDITOR), '--receipt', refs['receipt']['path'],
                      '--receipt-sha256', refs['receipt']['sha256'], '--report', refs['strict_audit']['path']]
    require(packet['strict_audit_collection']['command_argv'] == expected_audit, 'strict audit invocation differs')
    receipt, phase = watch.json(refs['receipt']), watch.json(refs['phase'])
    watch.json(refs['artifacts']); watch.file(absolute(refs['outer_log']['path']), digest(refs['outer_log']['sha256']))
    require(outcome['outer_log'] == refs['outer_log']['path'], 'outer log differs')
    require(type(receipt['schema']) is int and receipt['schema'] == 1 and receipt['status'] == 'command_passed_not_proof_accepted' and
            primitive_int(receipt['exit_code']) == 0 and receipt['failure'] is None and receipt['leader'] == scan['leader'], 'receipt terminal/leader differs')
    leader_gate(receipt['leader']); stamp(receipt['finished_utc'])
    require(type(phase['schema']) is int and phase['schema'] == 1 and phase['status'] == 'default_build_passed_not_port_accepted' and phase['phase'] == 'conagua', 'phase not passed')
    false_flags(receipt); false_flags(phase)
    require(receipt['outputs'] == {refs[k]['path']: refs[k]['sha256'] for k in ('phase', 'artifacts')} and
            phase['artifact_inventory_sha256'] == refs['artifacts']['sha256'], 'phase/output chain differs')
    require(set(p.name for p in ATTEMPT.iterdir()) == {'receipt.json', *receipt['evidence_files']}, 'unlisted attempt files')
    for name, expected in receipt['evidence_files'].items():
        require(Path(name).name == name and name not in ('.', '..'), 'unsafe evidence name')
        watch.file(ATTEMPT/name, digest(expected))
    for command in phase['commands']:
        require(Path(command['log']).name == command['log'], 'unsafe worker log')
        watch.file(OUTPUT/command['log'], digest(command['log_sha256']))
    for p, expected in FIXED_CONTROLS.items():
        watch.file(p, expected)
    for key in ('original_plan', 'source_review'):
        watch.json(launch[key])
    for entries in (launch['review_refs'], launch['command_inputs_sha256'], spec['extra_controls'], receipt['inputs']):
        require(type(entries) is dict, 'control map required')
        for name, expected in entries.items():
            watch.file(absolute(name), digest(expected))
    watch.recheck()
    return {'native_default_build_scope_only': True, 'receipt_inputs_sha256': receipt['inputs'],
        'strict_audit_reference': refs['strict_audit'], 'selected_tool_distribution_copied': False,
        'no_fixtures_ABI_ISA_or_semantic_correspondence_claim': True,
        'git_metadata_payload_excluded_external_Git_storage_not_traversed': True, **FLAGS}


def identity(path):
    row = metadata(path)
    original = dict(row)
    if stat.S_ISREG(row['mode']):
        return file_record(path)[0]
    if stat.S_ISDIR(row['mode']):
        row.update(kind='directory')
    elif stat.S_ISLNK(row['mode']):
        row.update(kind='symlink', link_target=os.readlink(path), resolved=str(path.resolve(strict=True)))
    else:
        raise ValueError('unsupported special node: ' + str(path))
    require(metadata(path) == original, 'node changed during read')
    return row


def walk(path):
    yield path
    if stat.S_ISDIR(path.lstat().st_mode):
        for child in sorted(path.iterdir()):
            yield from walk(child)


def inventory(roots, controls):
    rows, by_path = {}, {}
    bindings = ancestry([*roots.values(), *controls])
    for label, root in roots.items():
        dir_identity(root)
        for p in walk(root):
            name = label + ('/' + str(p.relative_to(root)) if p != root else '')
            row = {'original_path': str(p), 'archive_payload': '.git' not in p.relative_to(root).parts, **identity(p)}
            require(str(p) not in by_path, 'overlapping original roots')
            rows[name] = row; by_path[str(p)] = row
    for p, expected in sorted(controls.items()):
        require('.git' not in p.parts, 'Git metadata cannot be an external control')
        row = identity(p)
        if row['kind'] == 'symlink':
            require(p == PYTHON_ALIAS and expected == PYTHON_SHA and row['resolved'] == str(PYTHON_TARGET) and
                    controls.get(PYTHON_TARGET) == expected, 'unknown or incomplete control alias')
        else:
            require(row['kind'] == 'file' and row['sha256'] == expected, 'control differs')
        if str(p) in by_path:
            require(all(by_path[str(p)][k] == v for k, v in row.items()), 'repeated control identity differs')
        else:
            row = {'original_path': str(p), 'archive_payload': True, **row}
            rows['controls/' + str(p).lstrip('/')] = row; by_path[str(p)] = row
    groups = collections.defaultdict(list)
    for row in rows.values():
        if row['kind'] == 'file':
            groups[(row['dev'], row['ino'])].append(row)
        elif row['kind'] == 'symlink' and row['archive_payload']:
            target = by_path.get(row['resolved'])
            require(target is not None and target['archive_payload'] and '.git' not in Path(row['resolved']).parts,
                    'payload alias escapes archive or targets excluded Git')
    for members in groups.values():
        ownership = {r['original_path'] for r in members}
        require(len({r['archive_payload'] for r in members}) == 1, 'Git/payload inode sharing forbidden')
        require(all(r['nlink'] == len(ownership) for r in members), 'unlisted external hardlink owner')
        require(len({(r['size'], r['sha256']) for r in members}) == 1, 'hardlink bytes differ')
    verify_ancestry(bindings)
    return {'schema': 'native_conagua_complete_preservation_inventory_v2', 'entries': rows,
        'ancestor_bindings': bindings, 'atime_excluded': True,
        'external_ancestor_directory_times_and_nlink_excluded': True,
        'git_metadata_hashed_but_not_archived': True, 'external_git_storage_not_traversed_or_copied': True, **FLAGS}


def destination_guard(destination, roots, controls):
    require(destination.parent == CLOUD/'evidence' and destination.name == 'native-conagua-default-actual-preservation-v2', 'wrong new destination')
    rows = ancestry([destination, *roots.values(), *controls])
    require(not destination.exists() and not destination.is_symlink(), 'no resume or overwrite')
    for path in [*roots.values(), *controls]:
        require(not destination.is_relative_to(path) and not path.is_relative_to(destination), 'input/output overlap')
    # Every ancestor is a real directory, so lexical and resolved containment agree.
    require(destination.parent.resolve(strict=True) == destination.parent, 'output parent not canonical')
    return rows


class Outputs:
    """All produced files and directory memberships stay retained through publication."""
    def __init__(self, destination, ancestor_rows):
        self.destination = destination
        self.ancestors = ancestor_rows
        self.files, self.directories = {}, {}
        verify_ancestry(self.ancestors)
        with self.parent_fd(destination.parent, self.ancestors[str(destination.parent)]) as fd:
            os.mkdir(destination.name, dir_fd=fd)
        self.directories[destination] = dir_identity(destination)

    @staticmethod
    @contextlib.contextmanager
    def parent_fd(path, expected):
        fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            s = os.fstat(fd)
            require(all(getattr(s, 'st_' + key) == value for key, value in expected.items()), 'write-parent inode differs')
            yield fd
        finally:
            os.close(fd)

    def recheck(self):
        verify_ancestry(self.ancestors)
        for path, row in self.directories.items():
            require(dir_identity(path) == row, 'output directory identity changed')
        observed = set(walk(self.destination))
        require(observed == set(self.directories) | set(self.files), 'output membership changed')
        for path, row in self.files.items():
            require(file_record(path, exclusive=True)[0] == row, 'retained output changed: ' + str(path))
        verify_ancestry(self.ancestors)

    def before_write(self, path):
        self.recheck()
        require(path.parent in self.directories and not path.exists() and not path.is_symlink(), 'output path not fresh')

    @contextlib.contextmanager
    def open_new(self, path):
        self.before_write(path)
        with self.parent_fd(path.parent, self.directories[path.parent]) as parent:
            fd = os.open(path.name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600, dir_fd=parent)
        with os.fdopen(fd, 'wb') as stream:
            require(os.fstat(stream.fileno()).st_nlink == 1, 'new output is not exclusively owned')
            yield stream
            stream.flush(); os.fsync(stream.fileno()); os.fchmod(stream.fileno(), 0o444)

    def capture(self, path, expected=None):
        row = file_record(path, exclusive=True)[0]
        require(expected is None or row['sha256'] == expected, 'written bytes differ')
        require(path not in self.files, 'output already retained')
        self.files[path] = row
        return {'path': str(path), 'sha256': row['sha256']}

    def save(self, path, row):
        raw = (json.dumps(row, indent=2, sort_keys=True, allow_nan=False)+'\n').encode()
        return self.bytes(path, raw)

    def bytes(self, path, raw):
        with self.open_new(path) as stream:
            stream.write(raw)
        return self.capture(path, hashlib.sha256(raw).hexdigest())

    def mkdir(self, path):
        self.before_write(path)
        with self.parent_fd(path.parent, self.directories[path.parent]) as parent:
            os.mkdir(path.name, dir_fd=parent)
        self.directories[path] = dir_identity(path)


def write_archive(path, before, before_ref, output_stream=None):
    with (contextlib.nullcontext(output_stream) if output_stream is not None else path.open('xb')) as out:
        with gzip.GzipFile(filename='', mode='wb', fileobj=out, compresslevel=1, mtime=0) as zipped:
            with tarfile.open(mode='w|', fileobj=zipped, format=tarfile.PAX_FORMAT, dereference=False) as tar:
                for name, row in sorted(before['entries'].items()):
                    if row['archive_payload']:
                        tar.add(row['original_path'], arcname=name, recursive=False)
                tar.add(before_ref['path'], arcname='preservation/inventory-before.json', recursive=False)
        out.flush(); os.fsync(out.fileno())


def readback(path, before, before_ref):
    seen, hashes, first_inode, checked = set(), {}, {}, 0
    with tarfile.open(path, mode='r|gz') as tar:
        for member in tar:
            name = member.name.rstrip('/')
            require(name not in seen and not name.startswith('/') and '..' not in Path(name).parts, 'unsafe archive entry')
            seen.add(name)
            if name == 'preservation/inventory-before.json':
                require(member.isfile() and hashlib.file_digest(tar.extractfile(member), 'sha256').hexdigest() == before_ref['sha256'], 'embedded inventory changed')
                continue
            row = before['entries'][name]
            require(row['archive_payload'], 'excluded metadata present')
            require((member.mode, member.uid, member.gid) == (stat.S_IMODE(row['mode']), row['uid'], row['gid']) and
                    abs(float(member.mtime)-row['mtime_ns']/1e9) < 0.000001, 'archive metadata differs')
            if row['kind'] == 'file':
                inode = (row['dev'], row['ino'])
                if inode in first_inode:
                    require(member.islnk() and member.linkname == first_inode[inode] and member.linkname in hashes,
                            'archive hardlink topology differs')
                    size, hashed = hashes[member.linkname]
                else:
                    require(member.isfile(), 'false archive hardlink relation')
                    first_inode[inode] = name
                    size, hashed = member.size, hashlib.file_digest(tar.extractfile(member), 'sha256').hexdigest()
                    checked += size
                require(size == row['size'] and hashed == row['sha256'], 'archive bytes differ')
                hashes[name] = size, hashed
            elif row['kind'] == 'directory':
                require(member.isdir(), 'archive directory differs')
            else:
                require(member.issym() and member.linkname == row['link_target'], 'archive alias differs')
    require(seen == {name for name, row in before['entries'].items() if row['archive_payload']} |
            {'preservation/inventory-before.json'}, 'archive member set differs')
    return {'members': len(seen), 'regular_bytes_rehashed': checked}


def split_archive(path, outputs, limit=PART_LIMIT):
    require(type(limit) is int and 0 < limit <= PART_LIMIT, 'invalid part limit')
    outputs.recheck(); old = outputs.files[path]
    directory = path.parent/'archive-parts-v2'; outputs.mkdir(directory)
    parts, offset = [], 0
    with path.open('rb') as source:
        while offset < old['size']:
            p = directory/('part-%03d.bin' % len(parts)); size = min(limit, old['size']-offset)
            h = hashlib.sha256()
            with outputs.open_new(p) as out:
                remaining = size
                while remaining:
                    block = source.read(min(1024**2, remaining)); require(block, 'truncated archive')
                    h.update(block); out.write(block); remaining -= len(block)
                out.flush(); os.fsync(out.fileno())
            ref = outputs.capture(p, h.hexdigest())
            parts.append({**ref, 'index': len(parts), 'offset': offset, 'bytes': size}); offset += size
        require(source.read(1) == b'', 'archive grew')
    cumulative, total = hashlib.sha256(), 0
    for row in parts:
        h = hashlib.sha256()
        with Path(row['path']).open('rb') as stream:
            while block := stream.read(1024**2):
                h.update(block); cumulative.update(block); total += len(block)
        require(h.hexdigest() == row['sha256'] and Path(row['path']).stat().st_size == row['bytes'] <= limit, 'part changed')
    require(cumulative.hexdigest() == old['sha256'] and total == old['size'], 'split roundtrip differs')
    outputs.recheck()
    return outputs.save(directory/'split-manifest.json', {
        'schema': 'native_conagua_archive_transport_parts_v2', 'whole_archive': {'path': str(path), 'sha256': old['sha256'], 'bytes': old['size']},
        'maximum_part_bytes': limit, 'parts_in_concatenation_order': parts,
        'concatenation_sha256': cumulative.hexdigest(), 'concatenation_bytes': total,
        'original_archive_bytes_and_identity_unchanged': True,
        'reconstruction': 'Concatenate ordered parts without inserted bytes; verify whole SHA256 before reading tar.', **FLAGS})


def run(spec_path, spec_sha):
    watch = Observer(); spec_path = absolute(str(spec_path))
    spec = watch.json({'path': str(spec_path), 'sha256': digest(spec_sha)})
    scope = terminal_gate(spec, watch)
    destination = absolute(spec['output_directory'])
    roots = {'native/source-and-build': PROJECT, 'native/worker-output': OUTPUT, 'native/runner-attempt': ATTEMPT}
    controls = {p: row['sha256'] for p, row in watch.files.items()}
    controls.update({p: PYTHON_SHA for p in watch.aliases})
    ancestor_rows = destination_guard(destination, roots, controls)
    before = inventory(roots, controls); watch.recheck(); verify_ancestry(ancestor_rows)
    outputs = Outputs(destination, ancestor_rows)
    before_ref = outputs.save(destination/'inventory-before.json', before)
    scope_ref = outputs.save(destination/'preservation-scope.json', scope)
    archive = destination/'whole-native-generation.tar.gz'
    with outputs.open_new(archive) as stream:
        write_archive(archive, before, before_ref, stream)
    archive_ref = outputs.capture(archive)
    checked = readback(archive, before, before_ref)
    outputs.recheck()  # Same archive/sidecars must survive readback callbacks.
    after = inventory(roots, controls)
    require(after == before, 'original file/tree/alias bytes or identities changed')
    after_ref = outputs.save(destination/'inventory-after.json', after)
    split = None
    if outputs.files[archive]['size'] > SPLIT_THRESHOLD:
        split = split_archive(archive, outputs)
        outputs.bytes(destination/'.gitignore', b'/whole-native-generation.tar.gz\n')
    watch.recheck()
    require(inventory(roots, controls) == before, 'originals changed before final publication')
    outputs.recheck()
    manifest = {'schema': 'native_conagua_whole_generation_preservation_v2',
        'status': 'complete_archive_readback_and_original_inventory_equality_verified',
        'archive': {**archive_ref, 'bytes': outputs.files[archive]['size']},
        'inventory_before': before_ref, 'inventory_after': after_ref, 'scope': scope_ref, 'transport_parts': split,
        'request': {'path': str(spec_path), 'sha256': spec_sha}, 'references': spec['references'],
        'counts': dict(collections.Counter(row['kind'] for row in before['entries'].values())), 'readback': checked,
        'git_metadata_nodes_hashed_not_copied': sum(not row['archive_payload'] for row in before['entries'].values()),
        'byte_complete_Git_archive_claimed': False,
        'originals_modified': False, 'compiler_or_proof_invoked': False, 'proof_lock_acquired': False,
        'selected_distribution_or_unrelated_generations_copied': False,
        'scope_limit': 'Finite archival observations, not atomic filesystem snapshot or independent proof/audit acceptance.', **FLAGS}
    ref = outputs.save(destination/'archive-manifest.json', manifest)
    watch.recheck()
    require(inventory(roots, controls) == before, 'originals changed at publication')
    outputs.recheck()  # Complete retained membership/identity/byte check LAST.
    return ref


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--specification', type=Path, required=True)
    p.add_argument('--specification-sha256', required=True)
    args = p.parse_args()
    print(json.dumps(run(args.specification, args.specification_sha256), sort_keys=True))


if __name__ == '__main__':
    main()
