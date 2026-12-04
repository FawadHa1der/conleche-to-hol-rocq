#!/usr/bin/env python3
"""Preserve only the explicitly collected x64 generation and frozen inputs."""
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
BUILD = Path('/workspace/.proof-native/linux-x64-decline-unified-v3')
HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / 'whole-completed-generation.tar.gz'
TERMINAL = CLOUD / 'evidence/x64-decline-unified-actual-launch-v3'
FLAGS = {'proof_acceptance': False, 'full_port_complete': False}
ANCHORS = {'extension-result.json': '1ef44829529608bbe7241ecf904cca50c3b70638a0439081c97159e9a67e89b6',
           'identity.json': 'b916354873974d041055e7b9b60580c5750e4253a4689eaf7149a5990a63d64a',
           'request.json': 'd12fe4feb13b588e50275452972c0a104e01403ae54f42abd18bf03830c24b3b'}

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
    if stat.S_ISDIR(s.st_mode) and not directory_timestamps:
        row.pop('nlink')  # Unrelated sibling directories may be created concurrently.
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
assert result['status'] == 'extension_recursive_kernel_check_passed'
assert result['proof_acceptance'] is False and result['full_port_complete'] is False
assert result['recursive_kernel_checked'] is True and result['targets'] == ['X64DeclineUnified']
assert result['source_modules'] == 8 and result['reused_modules'] == 6 and result['compiled_modules'] == 2
collection = read(TERMINAL / 'outer-session-collection.json')
assert collection['process_handle'] == 22898 and collection['result']['exit_code'] == 0
outer = read(TERMINAL / 'outer-outcome.json')
assert json.loads(collection['result']['output']) == outer and outer['outer_exit_code'] == 0
assert outer['expected_request_sha256'] == ANCHORS['request.json']
assert outer['finished_utc'] == '2026-12-04T06:04:04.608489+00:00'
preflight = read(TERMINAL / 'preflight.json')
launch_path = Path(preflight['launch_review']['path'])
assert preflight['launch_review']['sha256'] == sha(launch_path) == 'a0f7eccf1b170e8a204e7120c066e0244235626d28c3f21e6352252093441ef7'
launch = read(launch_path)
assert launch['expected_request'] == request and launch['expected_request_sha256'] == ANCHORS['request.json']
assert launch['command_argv'] == outer['command_argv']
assert launch['driver_sha256'] == ident['driver_sha256'] == 'd68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa'
plan, pins = read(BUILD / 'source-plan.json'), read(BUILD / 'source-pins.json')
assert sha(ROOT / request['plan']) == sha(BUILD / 'source-plan.json') == ident['plan_sha256']
assert sha(ROOT / request['source_pins']) == sha(BUILD / 'source-pins.json') == ident['source_pins_sha256']
assert pins == {name: row['sha256'] for name, row in plan['modules'].items()}
assert len(plan['modules']) == 8
external = {Path(p): digest for p, digest in preflight['checked_inputs'].items()}
for name, row in plan['modules'].items():
    source = ROOT / row['path']
    assert sha(source) == sha(BUILD / (name + '.v')) == row['sha256'], name
    external[source] = row['sha256']
static_names = [
    'x64-decline-unified-source-plan-v1.json', 'x64-decline-unified-source-plan-v2.json', 'x64-decline-unified-source-plan-v3.json',
    'x64-decline-unified-linux-dependencies-v1.json', 'x64-decline-unified-linux-dependencies-v2.json', 'x64-decline-unified-linux-dependencies-v3.json',
    'x64-decline-unified-linux-source-pins-v1.json', 'x64-decline-unified-linux-source-pins-v2.json', 'x64-decline-unified-linux-source-pins-v3.json',
    'x64-decline-unified-root-launch-plan-v1.json', 'x64-decline-unified-root-launch-plan-v2.json', 'x64-decline-unified-root-launch-plan-v3.json', 'x64-decline-unified-root-launch-plan-v4.json',
    'x64-decline-unified-launch-candidate-v1.json', 'x64-decline-unified-launch-candidate-v3.json',
    'x64-decline-unified-root-launch-v2-independent-preflight.json', 'x64-decline-unified-prelaunch-correction-v1.json',
    'x64-decline-unified-independent-source-review-v1.json', 'x64-decline-unified-root-source-review-v1.json',
    'x64-decline-unified-repair-independent-source-review-v2.json', 'x64-decline-unified-explicit-args-independent-source-review-v3.json',
    'x64-decline-byte-independent-source-review-v1.json', 'X64_DECLINE_UNIFIED_SCOPE_V1.md',
    'rocq_extend.py', 'review_rocq_extension_v3.py', 'rocq_extend_partial_v3.py', 'rocq_partial.py']
for p in [*[CLOUD / name for name in static_names], *TERMINAL.iterdir(), Path(outer['outer_log']), Path(__file__).resolve()]:
    assert p.is_file() and not p.is_symlink(), p
    external[p] = sha(p)
for directory in ('x64-decline-unified-source-v1', 'x64-decline-unified-repair-v2', 'x64-decline-unified-repair-v3', 'x64-decline-image-source-v4'):
    for p in (CLOUD / 'evidence' / directory).rglob('*'):
        if p.is_file():
            assert not p.is_symlink()
            external[p] = sha(p)
for name, digest in ident['frozen_helpers'].items():
    p = CLOUD / name; assert sha(p) == digest
    external[p] = digest
assert sha(CLOUD / 'x64-decline-unified-launch-candidate-v3.json') == launch['candidate_sha256']
assert sha(CLOUD / 'x64-decline-unified-explicit-args-independent-source-review-v3.json') == launch['independent_repair_review_sha256']
assert sha(CLOUD / 'x64-decline-unified-root-launch-plan-v3.json') == launch['prior_root_launch_sha256']
for p, digest in external.items(): assert sha(p) == digest, p
order = read(BUILD / 'coqdep.json')['order']
markers = {p.stem: read(p) for p in (BUILD / 'compiled').glob('*.json')}
assert set(markers) == set(order) == set(plan['order'])
kinds = collections.Counter(row['kind'] for row in markers.values())
assert kinds == {'compiled': 2, 'reused': 6}
assert set(n for n, row in markers.items() if row['kind'] == 'reused') == set(ident['reused_modules'])
expected_labels = ['coqdep_sort', 'coqdep_adjacency'] + ['compile_' + n for n in order if markers[n]['kind'] == 'compiled'] + ['recursive_kernel']
assert [row['label'] for row in result['commands']] == expected_labels and len(result['commands']) == 5
for name, marker in markers.items():
    assert sha(BUILD / (name + '.vo')) == marker['object_sha256']
    assert sha(BUILD / (name + '.v')) == marker['source_sha256']
    key = 'receipt' if marker['kind'] == 'compiled' else 'copy_receipt'
    assert sha(marker[key]) == marker[key + '_sha256']
for ref in result['commands']:
    assert sha(ref['receipt']) == ref['receipt_sha256']
    receipt = read(ref['receipt'])
    assert receipt['status'] == 'command_passed_not_proof_accepted' and type(receipt['exit_code']) is int and receipt['exit_code'] == 0
    assert receipt['failure'] is None and receipt['proof_acceptance'] is False and receipt['full_port_complete'] is False
    assert receipt['runner_sha256'] == ident['frozen_helpers']['linux_job.py']
    assert receipt['cwd'] == str(BUILD)
    policy = receipt['policy']
    assert policy['reserve_bytes'] == 7 * 1024 ** 3
    tool = Path(receipt['command'][0]).name
    seconds, rss = (120, 1024 ** 3) if tool == 'coqdep' else (300, 2 * 1024 ** 3) if tool == 'coqc' else (1800, 2 * 1024 ** 3)
    assert policy['timeout_seconds'] == seconds and policy['rss_cap_bytes'] == rss
    assert receipt['executable']['sha256'] == ident['tool_sha256'][tool]
    for name, digest in receipt['evidence_files'].items():
        assert Path(name).name == name and sha(Path(ref['receipt']).parent / name) == digest
    for p, digest in receipt['inputs'].items():
        assert sha(p) == digest
        if not Path(p).is_relative_to(BUILD): external[Path(p)] = digest
    for p, digest in receipt['outputs'].items(): assert sha(p) == digest
kernel_ref = result['commands'][-1]
assert {k: kernel_ref[k] for k in ('receipt','receipt_sha256')} == result['kernel_receipt']
kernel = read(kernel_ref['receipt']); attempt = Path(kernel_ref['receipt']).parent
assert kernel['command'] == [request['prefix'] + '/bin/coqchk', '-silent', '-o', '-R', '.', 'ConLeche', 'ConLeche.X64DeclineUnified']
log = (attempt / 'command.log').read_text()
categories = ['Axioms:', 'Constants/Inductives relying on type-in-type:', 'Constants/Inductives relying on unsafe (co)fixpoints:', 'Inductives whose positivity is assumed:']
assert result['assumption_categories'] == {category: 'empty' for category in categories}
# Preserve the raw summary as observed; root's separate35c audit owns formal replay validation.
scope = {'schema': 'x64_unified_actual_generation_preservation_scope_v1', 'build': str(BUILD), 'anchors': ANCHORS,
    'outer_collection': {'path': str(TERMINAL / 'outer-session-collection.json'), 'sha256': sha(TERMINAL / 'outer-session-collection.json')},
    'outer_exit_code': 0, 'outer_finished_utc': outer['finished_utc'], 'plan_modules': 8,
    'new_compiles': 2, 'reused_objects': 6, 'command_receipts': 5, 'kernel_receipt': result['kernel_receipt'],
    'kernel_raw_log': log, 'recorded_assumption_categories': result['assumption_categories'],
    'observed_kernel_elapsed_seconds': kernel['elapsed_seconds'], 'kernel_resource_policy': kernel['policy'],
    'preservation_only_not_completed_execution_audit': True, 'source_repair_performed': False,
    'compiler_or_kernel_launched_by_preserver': False, 'proof_lock_acquired': False,
    'success_certificate_issued': False, 'bounded_correspondence_acceptance_created': False, **FLAGS}
scope_ref = save('preservation-scope.json', scope)
external[Path(scope_ref['path'])] = scope_ref['sha256']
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
    return {'schema': 'complete_x64_actual_generation_files_dirs_aliases_inventory_v1',
            'entries': rows, 'ancestor_bindings': bindings, 'atime_excluded_because_reads_may_update_it': True,
            'external_ancestor_directory_times_and_nlink_excluded_because_unrelated_siblings_may_change': True, **FLAGS}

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
manifest = {'schema': 'whole_x64_actual_generation_archive_manifest_v1', 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'complete_archive_stream_readback_and_unchanged_original_inventory_verified',
    'archive': {'path': str(ARCHIVE), 'sha256': sha(ARCHIVE), 'bytes': ARCHIVE.stat().st_size, 'format': 'gzip level1, POSIX PAX tar, no symlink dereference'},
    'inventory_before': before_ref, 'inventory_after': after_ref, 'preservation_scope': scope_ref,
    'preservation_script': {'path': str(Path(__file__).resolve()), 'sha256': sha(__file__)},
    'generation_counts': dict(collections.Counter(row['kind'] for name, row in before['entries'].items() if name == 'generation' or name.startswith('generation/'))),
    'external_source_control_file_count': len(external), 'archive_member_count': len(seen), 'readback_regular_bytes': checked_bytes,
    'source_plan_original_and_staged_sources_checked': 8, 'whole_generation_included': True,
    'before_after_byte_and_identity_inventory_equal': True, 'archive_complete_member_set_equal': True,
    'archive_all_regular_file_bytes_rehashed': True, 'archive_modes_uid_gid_mtime_and_symlink_targets_checked': True,
    'originals_modified': False, 'source_repairs_performed': False, 'compiler_or_kernel_launched_by_preserver': False,
    'proof_lock_acquired': False, 'success_certificate_issued': False, 'bounded_correspondence_acceptance_created': False, **FLAGS,
    'scope': 'Preservation and structural byte/receipt/count checks of the collected x64 generation; root performs35c completed execution audit and bounded correspondence acceptance separately. No success certificate or final port acceptance.'}
manifest_ref = save('archive-manifest.json', manifest)
print(json.dumps({'stage': 'complete', 'archive': manifest['archive'], 'manifest': manifest_ref,
                  'counts': manifest['generation_counts'], 'external_files': len(external), 'members': len(seen)}), flush=True)
