#!/usr/bin/env python3
"""Preserve the explicitly terminated failed Main generation; never prove/repair.

Only the named completed generation, its frozen source/control inputs and its
outer collection/log are read. Compression and validation stream file bytes.
"""
import collections
import datetime
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import stat
import tarfile

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
BUILD = Path('/workspace/.proof-native/worker-count-decision-main-partial-v1')
HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / 'whole-failed-generation.tar.gz'
COLLECTION = CLOUD / 'evidence/worker-count-decision-main-terminal-v1/outer-session-collection.json'
OUTER_LOG = Path('/workspace/.proof-native/cloud-bootstrap/main-worker-count-decision-partial-v1.log')
FLAGS = {'proof_acceptance': False, 'full_port_complete': False}
ANCHORS = {'main-partial-extension-result.json': '5074f78f8e68ffdd2b8ca252f8236c6053f24f761a52f53b7e34c7e9ec6e0456',
           'identity.json': '2df612e267c41f5e0bb74007b9874dc04e2870284c8f21e494d4ab81a92f8540',
           'request.json': 'd3765bfe07b7997e83b6581f64768b5af2bf660a1be579442ef178566529d7c7'}

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def read(path):
    return json.loads(Path(path).read_text())

def save(name, row):
    path = HERE / name
    with path.open('x') as stream:
        stream.write(json.dumps(row, indent=2, sort_keys=True, allow_nan=False) + '\n')
        stream.flush(); os.fsync(stream.fileno())
    path.chmod(0o444)
    return {'path': str(path), 'sha256': sha(path)}

def identity(path, directory_timestamps=True):
    s = path.lstat()
    row = {'mode': s.st_mode, 'uid': s.st_uid, 'gid': s.st_gid, 'device': s.st_dev,
           'inode': s.st_ino, 'nlink': s.st_nlink}
    if not stat.S_ISDIR(s.st_mode) or directory_timestamps:
        row.update(size=s.st_size, mtime_ns=s.st_mtime_ns, ctime_ns=s.st_ctime_ns)
    if stat.S_ISREG(s.st_mode):
        row.update(kind='file', sha256=sha(path))
    elif stat.S_ISDIR(s.st_mode):
        row.update(kind='directory')
    elif stat.S_ISLNK(s.st_mode):
        row.update(kind='symlink', link_target=os.readlink(path), resolved=str(path.resolve(strict=True)))
    else:
        raise RuntimeError('unsupported special original node: ' + str(path))
    return row

def walk(path):
    yield path
    if stat.S_ISDIR(path.lstat().st_mode):
        for child in sorted(path.iterdir()):
            yield from walk(child)

for filename, digest in ANCHORS.items():
    assert sha(BUILD / filename) == digest, filename
result, ident, request = (read(BUILD / name) for name in ANCHORS)
assert result['status'] == 'not_passed' and result['proof_acceptance'] is False and result['full_port_complete'] is False
assert 'kernel_receipt' not in result and not any(c['label'] == 'recursive_kernel' for c in result['commands'])
collection = read(COLLECTION)
assert collection['process_handle'] == 5874 and collection['result']['exit_code'] == 1
outer = json.loads(collection['result']['output'])
assert outer['outer_exit_code'] == 1 and outer['request_sha256'] == ANCHORS['request.json']
assert outer['expected_request_matches'] is True and outer['log'] == str(OUTER_LOG)
assert outer['finished_utc'] == '2026-12-04T05:59:47.506484+00:00'
launch_path = CLOUD / 'worker-count-decision-main-root-launch-plan-v1.json'
assert sha(launch_path) == 'b7cf2fc2739d5b6ec78c286b06266c6450e61157a1e5690ecda8dcacf82a94ee'
launch = read(launch_path)
assert launch['outer_request_expected'] == request and launch['outer_request_expected_sha256'] == ANCHORS['request.json']
assert launch['driver_sha256'] == ident['driver_sha256'] == '1b44c32cb467adc288cc06d108c9eb6cc33251a1c5f862f091884d71f2a88ad2'
plan, pins = read(BUILD / 'source-plan.json'), read(BUILD / 'source-pins.json')
assert sha(request['plan']) == sha(BUILD / 'source-plan.json') == ident['plan_sha256']
assert sha(request['source_pins']) == sha(BUILD / 'source-pins.json') == ident['source_pins_sha256']
assert pins == {name: row['sha256'] for name, row in plan['modules'].items()}
assert len(plan['modules']) == 1722
external = {Path(p): digest for p, digest in launch['reviewed_controls_sha256'].items()}
for name, row in plan['modules'].items():
    source = ROOT / row['path']
    assert sha(source) == sha(BUILD / (name + '.v')) == row['sha256'], name
    external[source] = row['sha256']
for p in (launch_path, CLOUD / 'worker-count-decision-main-launch-candidate-v1.json',
          CLOUD / 'worker-count-decision-main-launch-candidate-independent-review-v1.json',
          CLOUD / 'evidence/prepare-worker-count-decision-main-launch-candidate-v1.py',
          COLLECTION, OUTER_LOG, Path(__file__).resolve()):
    external[p] = sha(p)
for name, digest in ident['pinned_helpers'].items():
    p = CLOUD / name
    assert sha(p) == digest
    external[p] = digest
for p, digest in external.items():
    assert sha(p) == digest, p

order = read(BUILD / 'coqdep.json')['order']
markers = {p.stem: read(p) for p in (BUILD / 'compiled').glob('*.json')}
assert set(markers) == set(order[:1713])
failed_name = 'SourceParallelWorkerQueueMutexAvailability'
assert order[1713] == failed_name
kinds = collections.Counter(row['kind'] for row in markers.values())
assert kinds == {'compiled': 1444, 'reused_partial_certificate': 269}
assert set(name for name, row in markers.items() if row['kind'] == 'reused_partial_certificate') == set(ident['reused_modules'])
expected_labels = ['coqdep_sort', 'coqdep_adjacency'] + ['compile_' + n for n in order[:1713] if markers[n]['kind'] == 'compiled'] + ['compile_' + failed_name]
assert [row['label'] for row in result['commands']] == expected_labels
assert len(result['commands']) == 1447
for name, marker in markers.items():
    assert sha(BUILD / (name + '.vo')) == marker['object_sha256']
    assert sha(BUILD / (name + '.v')) == marker['source_sha256']
    if marker['kind'] == 'compiled':
        assert sha(marker['receipt']) == marker['receipt_sha256']
    else:
        assert sha(marker['copy_receipt']) == marker['copy_receipt_sha256']
for position, ref in enumerate(result['commands']):
    assert sha(ref['receipt']) == ref['receipt_sha256']
    receipt = read(ref['receipt'])
    assert receipt['proof_acceptance'] is False and receipt['full_port_complete'] is False
    if position < len(result['commands']) - 1:
        assert receipt['status'] == 'command_passed_not_proof_accepted' and type(receipt['exit_code']) is int and receipt['exit_code'] == 0
    else:
        assert receipt['status'] == 'command_failed' and type(receipt['exit_code']) is int and receipt['exit_code'] == 1
    for name, digest in receipt['evidence_files'].items():
        assert Path(name).name == name and sha(Path(ref['receipt']).parent / name) == digest
failed_ref = result['commands'][-1]
assert failed_ref['receipt_sha256'] == '1e14d88514be1620dc4bc9c6a8d8d8280a210b31165599ddd99f1c7a8555ab36'
failed = read(failed_ref['receipt']); attempt = Path(failed_ref['receipt']).parent
assert failed['policy'] == ident['resource_contract']['baseline_compile_policy']
assert failed['command'] == [request['prefix'] + '/bin/coqc', '-q', '-R', '.', 'ConLeche', failed_name + '.v']
assert failed['cwd'] == str(BUILD) and failed['runner_sha256'] == ident['pinned_helpers']['linux_job.py']
assert failed['executable']['sha256'] == ident['tool_sha256']['coqc']
for p, digest in failed['inputs'].items():
    assert sha(p) == digest
    if not Path(p).is_relative_to(BUILD):
        external[Path(p)] = digest
assert not (BUILD / (failed_name + '.vo')).exists()
assert not (BUILD / 'compiled' / (failed_name + '.json')).exists()
log = (attempt / 'command.log').read_text()
assert 'line 302' in log and 'Found no subterm matching "Q.actors Packet (W.scheduler s) actor"' in log and 'in Quiet.' in log
failure = {'schema': 'main1722_failed_generation_preservation_scope_v1', 'build': str(BUILD), 'anchors': ANCHORS,
    'outer_collection': {'path': str(COLLECTION), 'sha256': sha(COLLECTION)}, 'outer_exit_code': 1,
    'outer_finished_utc': outer['finished_utc'], 'plan_modules': 1722, 'successful_prefix_modules': 1713,
    'successful_new_compiles': 1444, 'reused_partial_certificate_objects': 269, 'command_receipts': 1447,
    'failed_actual_dependency_position_one_based': 1714, 'failed_module': failed_name, 'failed_receipt': failed_ref,
    'failed_command_exit': failed['exit_code'], 'failed_elapsed_seconds': failed['elapsed_seconds'],
    'failed_resource_policy': failed['policy'], 'raw_failure_log': log,
    'observed_failed_attempt_files': sorted(p.name for p in attempt.iterdir()),
    'failure_evidence_note': 'Failed runner receipt retains four raw files; no final-memory.json exists for this failed attempt and none is invented.',
    'new_recursive_kernel_executed': False, 'new_generation_kernel_accepted': False,
    'preservation_only_not_full_completed_verifier': True, 'source_repair_performed': False,
    'compiler_or_kernel_launched_by_preserver': False, 'proof_lock_acquired': False,
    'certificate_issued': False, 'reusable_origin_created': False, **FLAGS}
failure_ref = save('failure-scope.json', failure)
external[Path(failure_ref['path'])] = failure_ref['sha256']
for p, digest in external.items(): assert sha(p) == digest

def inventory():
    rows = {}
    for p in walk(BUILD):
        name = 'generation' + ('/' + str(p.relative_to(BUILD)) if p != BUILD else '')
        rows[name] = {'original_path': str(p), **identity(p)}
    for p, digest in sorted(external.items()):
        row = identity(p)
        assert row['kind'] == 'file' and row['sha256'] == digest
        rows['external/' + str(p).lstrip('/')] = {'original_path': str(p), **row}
    bindings = {}
    for p in [BUILD, *external]:
        for parent in p.parents:
            key = str(parent)
            if key not in bindings:
                bindings[key] = identity(parent, directory_timestamps=False)
    return {'schema': 'complete_failed_generation_files_dirs_aliases_inventory_v1',
            'entries': rows, 'ancestor_bindings': bindings, 'atime_excluded_because_reads_may_update_it': True,
            'external_ancestor_directory_times_excluded_because_unrelated_siblings_may_change': True, **FLAGS}

before = inventory()
before_ref = save('inventory-before.json', before)
print(json.dumps({'stage': 'before_inventory_frozen', 'entries': len(before['entries']),
                  'regular_bytes': sum(r['size'] for r in before['entries'].values() if r['kind'] == 'file'),
                  'inventory_sha256': before_ref['sha256']}), flush=True)
with ARCHIVE.open('xb') as output:
    with gzip.GzipFile(filename='', mode='wb', fileobj=output, compresslevel=1, mtime=0) as compressed:
        with tarfile.open(mode='w|', fileobj=compressed, format=tarfile.PAX_FORMAT, dereference=False) as archive:
            for name, row in sorted(before['entries'].items()):
                archive.add(row['original_path'], arcname=name, recursive=False)
            archive.add(before_ref['path'], arcname='preservation/inventory-before.json', recursive=False)
    output.flush(); os.fsync(output.fileno())
print(json.dumps({'stage': 'archive_created', 'path': str(ARCHIVE), 'bytes': ARCHIVE.stat().st_size}), flush=True)
seen = set(); checked_bytes = 0; stored_hashes = {}
with tarfile.open(ARCHIVE, mode='r|gz') as archive:
    for member in archive:
        name = member.name.rstrip('/')
        assert name not in seen and not name.startswith('/') and '..' not in Path(name).parts
        seen.add(name)
        if name == 'preservation/inventory-before.json':
            assert member.isfile()
            assert hashlib.file_digest(archive.extractfile(member), 'sha256').hexdigest() == before_ref['sha256']
            continue
        expected = before['entries'][name]
        assert member.uid == expected['uid'] and member.gid == expected['gid']
        assert member.mode == stat.S_IMODE(expected['mode'])
        assert abs(float(member.mtime) - expected['mtime_ns'] / 1e9) < 0.000001
        if expected['kind'] == 'file':
            assert member.isfile() or member.islnk()
            if member.islnk():
                digest = stored_hashes[member.linkname]
            else:
                assert member.size == expected['size']
                digest = hashlib.file_digest(archive.extractfile(member), 'sha256').hexdigest()
                checked_bytes += member.size
            assert digest == expected['sha256']; stored_hashes[name] = digest
        elif expected['kind'] == 'directory':
            assert member.isdir()
        else:
            assert member.issym() and member.linkname == expected['link_target']
assert seen == set(before['entries']) | {'preservation/inventory-before.json'}
after = inventory()
assert after == before, 'original file/directory/alias bytes or identities changed during archive/readback'
after_ref = save('inventory-after.json', after)
assert after_ref['sha256'] == before_ref['sha256']
ARCHIVE.chmod(0o444)
manifest = {'schema': 'whole_failed_main_generation_archive_manifest_v1', 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'complete_archive_stream_readback_and_unchanged_original_inventory_verified',
    'archive': {'path': str(ARCHIVE), 'sha256': sha(ARCHIVE), 'bytes': ARCHIVE.stat().st_size, 'format': 'gzip level1, POSIX PAX tar, no symlink dereference'},
    'inventory_before': before_ref, 'inventory_after': after_ref, 'failure_scope': failure_ref,
    'preservation_script': {'path': str(Path(__file__).resolve()), 'sha256': sha(__file__)},
    'generation_counts': dict(collections.Counter(row['kind'] for name, row in before['entries'].items() if name == 'generation' or name.startswith('generation/'))),
    'external_source_control_file_count': len(external), 'archive_member_count': len(seen), 'readback_regular_bytes': checked_bytes,
    'source_plan_original_and_staged_sources_checked': 1722, 'whole_generation_included': True,
    'before_after_byte_and_identity_inventory_equal': True, 'archive_complete_member_set_equal': True,
    'archive_all_regular_file_bytes_rehashed': True, 'archive_modes_uid_gid_mtime_and_symlink_targets_checked': True,
    'originals_modified': False, 'source_repairs_performed': False, 'compiler_or_kernel_executed': False,
    'proof_lock_acquired': False, 'new_recursive_kernel_executed': False, 'certificate_issued': False,
    'reusable_origin_created': False, **FLAGS,
    'scope': 'Preservation and structural byte/receipt/count checks of the failed terminal generation; not a completed-success auditor, kernel certificate, correspondence acceptance or future reuse authorization.'}
manifest_ref = save('archive-manifest.json', manifest)
print(json.dumps({'stage': 'complete', 'archive': manifest['archive'], 'manifest': manifest_ref,
                  'counts': manifest['generation_counts'], 'external_files': len(external), 'members': len(seen)}), flush=True)
