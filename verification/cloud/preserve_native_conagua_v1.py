#!/usr/bin/env python3
"""Explicitly gated terminal ConAgua preservation; no producer/auditor invocation.

Import and --help perform no evidence reads. A coordinator-authored, externally
hashed specification is required after terminal collection, group absence and
strict audit. This is an archival integrity check, not proof acceptance.
"""
import argparse
import collections
import datetime
import gzip
import hashlib
import json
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


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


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
    return json.loads(text, object_pairs_hook=pairs,
                      parse_constant=lambda value: require(False, 'nonfinite JSON'))


def read(path):
    return strict_json(Path(path).read_text())


def absolute(value):
    p = Path(value)
    require(p.is_absolute() and '..' not in p.parts and str(p) == value, 'noncanonical lexical path')
    return p


def anchored(ref):
    require(type(ref) is dict and set(ref) == {'path', 'sha256'}, 'invalid reference')
    p = absolute(ref['path']); expected = digest(ref['sha256'])
    require(stat.S_ISREG(p.lstat().st_mode), 'reference must be a regular leaf')
    require(sha(p) == expected, 'reference digest differs: ' + str(p))
    return p


def stamp(value):
    t = datetime.datetime.fromisoformat(value.replace('Z', '+00:00'))
    require(t.tzinfo is not None, 'timestamp needs explicit timezone')
    return t


def exclusive_save(path, row):
    with path.open('x') as stream:
        stream.write(json.dumps(row, indent=2, sort_keys=True, allow_nan=False) + '\n')
        stream.flush(); os.fsync(stream.fileno())
    path.chmod(0o444)
    return {'path': str(path), 'sha256': sha(path)}


def identity(path, ancestor=False):
    s = path.lstat()
    row = {key: getattr(s, 'st_' + key) for key in ('mode', 'uid', 'gid', 'dev', 'ino', 'nlink')}
    if stat.S_ISDIR(s.st_mode) and ancestor:
        row.pop('nlink')  # Unrelated sibling creation is not a change to an input tree.
    else:
        row.update(size=s.st_size, mtime_ns=s.st_mtime_ns, ctime_ns=s.st_ctime_ns)
    if stat.S_ISREG(s.st_mode):
        row.update(kind='file', sha256=sha(path))
    elif stat.S_ISDIR(s.st_mode):
        row.update(kind='directory')
    elif stat.S_ISLNK(s.st_mode):
        row.update(kind='symlink', link_target=os.readlink(path), resolved=str(path.resolve(strict=True)))
    else:
        raise ValueError('unsupported special node: ' + str(path))
    return row


def walk(path):
    yield path
    if stat.S_ISDIR(path.lstat().st_mode):
        for child in sorted(path.iterdir()):
            yield from walk(child)


def inventory(roots, controls):
    rows, bindings = {}, {}
    for label, root in roots.items():
        require(stat.S_ISDIR(root.lstat().st_mode), 'tree root is not a real directory')
        for p in walk(root):
            name = label + ('/' + str(p.relative_to(root)) if p != root else '')
            row = identity(p)
            git_metadata = '.git' in p.relative_to(root).parts
            if row['kind'] == 'symlink' and not git_metadata:
                target = Path(row['resolved'])
                require(any(target.is_relative_to(r.resolve(strict=True)) for r in roots.values()),
                        'tree alias escapes preserved trees: ' + str(p))
            rows[name] = {'original_path': str(p), 'archive_payload': not git_metadata, **row}
    for p, expected in sorted(controls.items()):
        require('.git' not in p.parts, 'Git metadata cannot be included as an external control')
        row = identity(p)
        require(row['kind'] in ('file', 'symlink') and sha(p) == expected, 'control changed: ' + str(p))
        if row['kind'] == 'symlink':
            require(p.resolve(strict=True) in controls, 'control alias target bytes omitted')
        rows['controls/' + str(p).lstrip('/')] = {'original_path': str(p), 'archive_payload': True, **row}
    for p in [*roots.values(), *controls]:
        for parent in p.parents:
            if str(parent) not in bindings:
                bindings[str(parent)] = identity(parent, ancestor=True)
    return {'schema': 'native_conagua_complete_preservation_inventory_v1', 'entries': rows,
            'ancestor_bindings': bindings, 'atime_excluded': True,
            'external_ancestor_directory_times_and_nlink_excluded': True,
            'git_metadata_hashed_but_not_archived': True,
            'external_git_pointer_targets_not_followed': True, **FLAGS}


def terminal_gate(spec):
    """Read coordinator controls before the selected completed native trees."""
    require(set(spec) == {'schema', 'authorization', 'preserver_sha256', 'references',
                         'extra_controls', 'output_directory', 'proof_acceptance', 'full_port_complete'}, 'spec keys')
    require(spec['schema'] == 'native_conagua_terminal_preservation_request_v1' and
            spec['authorization'] == 'root_authorized_readonly_after_collected_terminal_group_absent_and_strict_audit',
            'explicit post-terminal coordinator authorization required')
    require(all(spec[k] is False for k in FLAGS), 'acceptance flags')
    require(digest(spec['preserver_sha256']) == sha(__file__), 'preserver source differs')
    refs = spec['references']; require(set(refs) == REF_KEYS, 'terminal packet incomplete')
    # These six records are outside the live build/attempt and must exist first.
    keys = ['outer_collection', 'outer_outcome', 'preflight', 'group_absence', 'strict_audit', 'strict_audit_collection']
    packet = {k: read(anchored(refs[k])) for k in keys}
    collection, outcome, scan, audit = (packet[k] for k in ('outer_collection', 'outer_outcome', 'group_absence', 'strict_audit'))
    require(collection['arguments']['session_id'] == 2970 and
            type(collection['tool_result']['exit_code']) is int and collection['tool_result']['exit_code'] == 0,
            'actual root session terminal success required')
    require(strict_json(collection['tool_result']['output']) == outcome and outcome['outer_exit_code'] == 0,
            'outer collection/outcome mismatch')
    require(packet['strict_audit_collection']['tool_result']['exit_code'] == 0 and
            type(packet['strict_audit_collection']['tool_result']['exit_code']) is int, 'strict audit not collected')
    audit_output = strict_json(packet['strict_audit_collection']['tool_result']['output'])
    require(audit_output['path'] == refs['strict_audit']['path'] and
            audit_output['sha256'] == refs['strict_audit']['sha256'], 'audit collection/report anchor differs')
    require(audit['schema'] == 'native_conagua_completed_phase_audit_v1' and
            audit['status'] in ('completed_build_integrity_verified_warning_review_pending',
                                'completed_build_integrity_verified_no_warnings') and
            audit['review_script_sha256'] == AUDITOR_SHA and all(audit[k] is False for k in FLAGS),
            'strict audit scope/status differs')
    require(scan['schema'] == 'native_conagua_post_terminal_group_absence_v1' and
            scan['receipt'] == refs['receipt'] and scan['members'] == [] and scan['errors'] == [] and
            stamp(outcome['finished_utc']) <= stamp(scan['started_utc']) <= stamp(scan['finished_utc']),
            'post-terminal group absence record required')
    require(type(scan['observations']) is list and type(scan['disappeared']) is list, 'raw group scan omitted')
    require(all(row['pgrp'] != scan['leader']['pgrp'] for row in scan['observations']), 'group member in scan')
    require(absolute(refs['receipt']['path']) == ATTEMPT/'receipt.json' and
            absolute(refs['phase']['path']) == OUTPUT/'phase.json' and
            absolute(refs['artifacts']['path']) == OUTPUT/'artifacts.json', 'wrong native generation')
    require(audit['receipt'] == refs['receipt']['path'] and audit['receipt_sha256'] == refs['receipt']['sha256'] and
            audit['phase_sha256'] == refs['phase']['sha256'] and audit['artifacts_sha256'] == refs['artifacts']['sha256'],
            'strict audit/generation anchors differ')
    require(sha(LAUNCH) == LAUNCH_SHA and sha(AUDITOR) == AUDITOR_SHA, 'frozen controls differ')
    launch = read(LAUNCH)
    require(outcome['command_argv'] == packet['preflight']['command_argv'] == launch['command_argv'], 'launch differs')
    receipt = read(anchored(refs['receipt'])); phase = read(anchored(refs['phase']))
    anchored(refs['artifacts']); anchored(refs['outer_log'])
    require(outcome['outer_log'] == refs['outer_log']['path'], 'outer log differs')
    require(receipt['status'] == 'command_passed_not_proof_accepted' and type(receipt['exit_code']) is int and
            receipt['exit_code'] == 0 and receipt['failure'] is None and receipt['leader'] == scan['leader'], 'receipt terminal/leader differs')
    require(phase['status'] == 'default_build_passed_not_port_accepted' and phase['phase'] == 'conagua', 'phase not passed')
    require(all(row[k] is False for row in (receipt, phase) for k in FLAGS), 'native acceptance overclaim')
    require(receipt['outputs'] == {refs[k]['path']: refs[k]['sha256'] for k in ('phase', 'artifacts')} and
            phase['artifact_inventory_sha256'] == refs['artifacts']['sha256'], 'phase/output chain differs')
    require(set(p.name for p in ATTEMPT.iterdir()) == {'receipt.json', *receipt['evidence_files']}, 'unlisted attempt files')
    for name, expected in receipt['evidence_files'].items():
        require(Path(name).name == name and name not in ('.', '..'), 'unsafe evidence name')
        require(sha(ATTEMPT/name) == digest(expected), 'raw receipt evidence changed')
    for command in phase['commands']:
        require(Path(command['log']).name == command['log'] and sha(OUTPUT/command['log']) == command['log_sha256'], 'worker log changed')
    controls = {absolute(r['path']): r['sha256'] for r in refs.values()}
    controls.update({LAUNCH: LAUNCH_SHA, AUDITOR: AUDITOR_SHA, **FIXED_CONTROLS})
    for p, expected in FIXED_CONTROLS.items():
        anchored({'path': str(p), 'sha256': expected})
    for key in ('original_plan', 'source_review'):
        p = anchored(launch[key]); controls[p] = launch[key]['sha256']
    for entries in (launch['review_refs'], launch['command_inputs_sha256'], spec['extra_controls']):
        for name, expected in entries.items():
            p = absolute(name); digest(expected)
            require(p.is_file() and sha(p) == expected, 'control file differs')
            controls[p] = expected
            if p.is_symlink():
                controls[p.resolve(strict=True)] = expected
    # Receipt stores the resolved interpreter path. Bind all input bytes, but no
    # recursive distribution reads: its complete source inventory is a control.
    for name, expected in receipt['inputs'].items():
        p = absolute(name); digest(expected)
        require(p.is_file() and sha(p) == expected, 'receipt input differs')
        controls[p] = expected
        if p.is_symlink():
            controls[p.resolve(strict=True)] = expected
    return controls, {'native_default_build_scope_only': True, 'receipt_inputs_sha256': receipt['inputs'],
                      'strict_audit_reference': refs['strict_audit'], 'selected_tool_distribution_copied': False,
                      'no_fixtures_ABI_ISA_or_semantic_correspondence_claim': True,
                      'git_metadata_payload_excluded_to_avoid_archiving_credentials': True,
                      'local_git_node_identities_and_file_hashes_recorded_external_git_storage_not_followed': True, **FLAGS}


def write_archive(path, before, before_ref):
    with path.open('xb') as out:
        with gzip.GzipFile(filename='', mode='wb', fileobj=out, compresslevel=1, mtime=0) as zipped:
            with tarfile.open(mode='w|', fileobj=zipped, format=tarfile.PAX_FORMAT, dereference=False) as tar:
                for name, row in sorted(before['entries'].items()):
                    if row['archive_payload']:
                        tar.add(row['original_path'], arcname=name, recursive=False)
                tar.add(before_ref['path'], arcname='preservation/inventory-before.json', recursive=False)
        out.flush(); os.fsync(out.fileno())


def readback(path, before, before_ref):
    seen, hashes, checked = set(), {}, 0
    with tarfile.open(path, mode='r|gz') as tar:
        for member in tar:
            name = member.name.rstrip('/')
            require(name not in seen and not name.startswith('/') and '..' not in Path(name).parts, 'unsafe archive entry')
            seen.add(name)
            if name == 'preservation/inventory-before.json':
                require(member.isfile() and hashlib.file_digest(tar.extractfile(member), 'sha256').hexdigest() == before_ref['sha256'], 'embedded inventory changed')
                continue
            row = before['entries'][name]
            require((member.mode, member.uid, member.gid) == (stat.S_IMODE(row['mode']), row['uid'], row['gid']) and
                    abs(float(member.mtime)-row['mtime_ns']/1e9) < 0.000001, 'archive metadata differs')
            if row['kind'] == 'file':
                require(member.isfile() or member.islnk(), 'archive file type differs')
                if member.islnk():
                    size, hashed = hashes[member.linkname]
                else:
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


def split_archive(path, limit=PART_LIMIT):
    old = identity(path); destination = path.parent/'archive-parts-v1'; destination.mkdir()
    parts, offset = [], 0
    with path.open('rb') as source:
        while offset < old['size']:
            p = destination/('part-%03d.bin' % len(parts)); size = min(limit, old['size']-offset)
            with p.open('xb') as out:
                remaining = size
                while remaining:
                    block = source.read(min(1024**2, remaining)); require(block, 'truncated archive')
                    out.write(block); remaining -= len(block)
                out.flush(); os.fsync(out.fileno())
            p.chmod(0o444)
            parts.append({'path': str(p), 'index': len(parts), 'offset': offset, 'bytes': size, 'sha256': sha(p)})
            offset += size
        require(source.read(1) == b'', 'archive grew')
    cumulative, total = hashlib.sha256(), 0
    for row in parts:
        h = hashlib.sha256()
        with Path(row['path']).open('rb') as stream:
            while block := stream.read(1024**2):
                h.update(block); cumulative.update(block); total += len(block)
        require(h.hexdigest() == row['sha256'] and Path(row['path']).stat().st_size == row['bytes'] <= limit, 'part changed')
    require(cumulative.hexdigest() == old['sha256'] and total == old['size'] and identity(path) == old, 'split roundtrip differs')
    require(set(p.name for p in destination.iterdir()) == {Path(row['path']).name for row in parts}, 'unlisted part')
    return exclusive_save(destination/'split-manifest.json', {
        'schema': 'native_conagua_archive_transport_parts_v1', 'whole_archive': {'path': str(path), 'sha256': old['sha256'], 'bytes': old['size']},
        'maximum_part_bytes': limit, 'parts_in_concatenation_order': parts,
        'concatenation_sha256': cumulative.hexdigest(), 'concatenation_bytes': total,
        'original_archive_bytes_and_identity_unchanged': True,
        'reconstruction': 'Concatenate ordered parts without inserted bytes; verify whole SHA256 before reading tar.', **FLAGS})


def run(spec_path, spec_sha):
    spec_path = anchored({'path': str(spec_path), 'sha256': digest(spec_sha)})
    spec = read(spec_path); controls, scope = terminal_gate(spec)
    destination = absolute(spec['output_directory'])
    require(destination.parent == CLOUD/'evidence' and destination.name == 'native-conagua-default-actual-preservation-v1', 'use exact new evidence destination')
    require(not destination.exists(), 'no resume or overwrite')
    roots = {'native/source-and-build': PROJECT, 'native/worker-output': OUTPUT, 'native/runner-attempt': ATTEMPT}
    require(not any(destination.is_relative_to(p) for p in roots.values()), 'output overlaps input')
    controls.update({spec_path: spec_sha, Path(__file__).absolute(): spec['preserver_sha256']})
    # Establish all whole-tree/control identities before creating new evidence.
    before = inventory(roots, controls)
    destination.mkdir()
    before_ref = exclusive_save(destination/'inventory-before.json', before)
    scope_ref = exclusive_save(destination/'preservation-scope.json', scope)
    archive = destination/'whole-native-generation.tar.gz'
    write_archive(archive, before, before_ref)
    checked = readback(archive, before, before_ref)
    after = inventory(roots, controls)
    require(after == before, 'original file/tree/alias bytes or identities changed')
    after_ref = exclusive_save(destination/'inventory-after.json', after)
    archive.chmod(0o444)
    split = None
    if archive.stat().st_size > SPLIT_THRESHOLD:
        split = split_archive(archive)
        with (destination/'.gitignore').open('x') as out:
            out.write('/whole-native-generation.tar.gz\n'); out.flush(); os.fsync(out.fileno())
        (destination/'.gitignore').chmod(0o444)
    # Include splitting duration in the same finite original-input observation.
    require(inventory(roots, controls) == before, 'originals changed before final publication')
    manifest = {'schema': 'native_conagua_whole_generation_preservation_v1',
        'status': 'complete_archive_readback_and_original_inventory_equality_verified',
        'archive': {'path': str(archive), 'sha256': sha(archive), 'bytes': archive.stat().st_size},
        'inventory_before': before_ref, 'inventory_after': after_ref, 'scope': scope_ref, 'transport_parts': split,
        'request': {'path': str(spec_path), 'sha256': spec_sha}, 'references': spec['references'],
        'counts': dict(collections.Counter(row['kind'] for row in before['entries'].values())), 'readback': checked,
        'git_metadata_nodes_hashed_not_copied': sum(not row['archive_payload'] for row in before['entries'].values()),
        'byte_complete_Git_archive_claimed': False,
        'originals_modified': False, 'compiler_or_proof_invoked': False, 'proof_lock_acquired': False,
        'selected_distribution_or_unrelated_generations_copied': False,
        'scope_limit': 'Finite archival observations, not atomic filesystem snapshot or independent proof/audit acceptance.', **FLAGS}
    return exclusive_save(destination/'archive-manifest.json', manifest)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--specification', type=Path, required=True)
    p.add_argument('--specification-sha256', required=True)
    args = p.parse_args()
    print(json.dumps(run(args.specification, args.specification_sha256), sort_keys=True))


if __name__ == '__main__':
    main()
