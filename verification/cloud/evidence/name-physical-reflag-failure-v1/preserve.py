#!/usr/bin/env python3
"""Preserve the explicitly failed Pool628 generation; no proofs or repairs."""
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
BUILD = Path('/workspace/.proof-native/linux-name-promotion-reflag-v1')
HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / 'whole-failed-generation.tar.gz'
TERMINAL = CLOUD / 'evidence/name-physical-reflag-actual-launch-v1'
FLAGS = {'proof_acceptance': False, 'full_port_complete': False}
ANCHORS = {'partial-extension-result.json': '65c4b7e765bce2c29b27750f0a4b40351c9608874b54e9c47e53a7e6ecd553e9',
           'identity.json': '7df2468f4d9991a44c84723de9e8be0d5f9d660a819bf9ae557492f28f7deeba',
           'request.json': '83de3cab465599e3319eaeef1fa805a21e92556fb1daaf623167db1836edf951'}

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

for filename, digest in ANCHORS.items(): assert sha(BUILD / filename) == digest, filename
result, ident, request = (read(BUILD / name) for name in ANCHORS)
assert result['status'] == 'not_passed' and result['proof_acceptance'] is False and result['full_port_complete'] is False
assert 'kernel_receipt' not in result and not any(c['label'] == 'recursive_kernel' for c in result['commands'])
collection = read(TERMINAL / 'outer-session-collection.json')
assert collection['arguments']['session_id'] == 98008 and collection['tool_result']['exit_code'] == 1
assert collection['tool_result']['chunk_id'] == 'b97529'
outer = read(TERMINAL / 'outer-outcome.json')
assert json.loads(collection['tool_result']['output']) == outer and outer['outer_exit_code'] == 1
assert outer['expected_request_sha256'] == ANCHORS['request.json']
preflight = read(TERMINAL / 'preflight.json')
launch_path = CLOUD / 'name-physical-reflag-root-launch-plan-v1.json'
assert sha(launch_path) == '1314f1a66f7ffcd08723f43ced4f7f617572b60899ffd43b448157a67f638f93'
launch = read(launch_path)
assert launch['expected_request'] == request and launch['expected_request_sha256'] == ANCHORS['request.json']
assert launch['command_argv'] == outer['command_argv'] == preflight['command_argv']
assert launch['driver_sha256'] == ident['driver_sha256'] == '0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417'
candidate_path = CLOUD / 'name-physical-reflag-launch-candidate-v1.json'
assert sha(candidate_path) == launch['candidate_sha256']
candidate = read(candidate_path)
external = {ROOT / p: digest for p, digest in preflight['checked_inputs'].items()}
external.update({ROOT / p: digest for p, digest in candidate['reviewed_controls_sha256'].items()})
plan, pins = read(BUILD / 'source-plan.json'), read(BUILD / 'source-pins.json')
assert sha(ROOT / request['plan']) == sha(BUILD / 'source-plan.json') == ident['plan_sha256']
assert sha(ROOT / request['source_pins']) == sha(BUILD / 'source-pins.json') == ident['source_pins_sha256']
assert pins == {name: row['sha256'] for name, row in plan['modules'].items()}
assert len(plan['modules']) == 628
for name, row in plan['modules'].items():
    source = ROOT / row['path']
    assert sha(source) == sha(BUILD / (name + '.v')) == row['sha256'], name
    external[source] = row['sha256']
static_names = ['name-physical-reflag-root-launch-plan-v1.json','name-physical-reflag-launch-candidate-v1.json',
    'name-physical-reflag-launch-independent-review-v1.json','name-physical-reflag-root-source-review-v1.json',
    'name-physical-reflag-independent-source-review-v1.json','name-physical-reflag-source-preparation-v1.json',
    'pool-copy0-root-reviewed-launch-plan-v1.json','pool-copy0-loop-independent-root-source-review-v1.json',
    'pool-copy0-independent-source-review-v1.json','pool-copy0-facts-independent-source-review-v1.json',
    'pool-copy0-facts-independent-readiness-review-v1.json','pool-copy0-slots-repair-independent-source-review-v3.json',
    'rocq_extend.py','rocq_extend_partial_v3.py','rocq_partial.py','review_rocq_extension_v3.py',
    'evidence/launch-name-physical-reflag-actual-v1.py','evidence/prepare-name-physical-reflag-v1.py',
    'evidence/prepare-name-physical-reflag-launch-v1.py','evidence/review-name-physical-reflag-v1.py',
    'evidence/review-name-physical-reflag-launch-v1.py']
for p in [*[CLOUD / name for name in static_names], *TERMINAL.iterdir(), Path(outer['outer_log']), Path(__file__).resolve()]:
    assert p.is_file() and not p.is_symlink(), p
    external[p] = sha(p)
for directory in ('name-physical-reflag-source-v1','name-physical-reflag-launch-source-v1'):
    for p in (CLOUD / 'evidence' / directory).rglob('*'):
        if p.is_file():
            assert not p.is_symlink()
            external[p] = sha(p)
source_record = read(CLOUD / 'name-physical-reflag-source-preparation-v1.json')
for key in ('unchanged_observed_definition_pins','upstream_pins'):
    for p, digest in source_record[key].items(): external[ROOT / p] = digest
for p, digest in source_record['preserved_freezes'].items(): external[CLOUD / p] = digest
for name, digest in ident['pinned_helpers'].items():
    p = CLOUD / name; assert sha(p) == digest
    external[p] = digest
assert sha(CLOUD / 'name-physical-reflag-launch-independent-review-v1.json') == launch['independent_launch_review_sha256']
assert sha(CLOUD / 'name-physical-reflag-root-source-review-v1.json') == launch['root_source_review_sha256']
for p, digest in external.items(): assert sha(p) == digest, p
order = read(BUILD / 'coqdep.json')['order']
markers = {p.stem: read(p) for p in (BUILD / 'compiled').glob('*.json')}
assert set(markers) == set(order[:618])
failed_name = 'AguaLArenaPoolCopy0Loop'
assert order[618] == failed_name
kinds = collections.Counter(row['kind'] for row in markers.values())
assert kinds == {'compiled': 41, 'reused_partial_certificate': 577}
assert set(name for name, row in markers.items() if row['kind'] == 'reused_partial_certificate') == set(ident['reused_modules'])
expected_labels = ['coqdep_sort', 'coqdep_adjacency'] + ['compile_' + n for n in order[:618] if markers[n]['kind'] == 'compiled'] + ['compile_' + failed_name]
assert [row['label'] for row in result['commands']] == expected_labels and len(result['commands']) == 44
for name, marker in markers.items():
    assert sha(BUILD / (name + '.vo')) == marker['object_sha256']
    assert sha(BUILD / (name + '.v')) == marker['source_sha256']
    key = 'receipt' if marker['kind'] == 'compiled' else 'copy_receipt'
    assert sha(marker[key]) == marker[key + '_sha256']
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
assert failed_ref['receipt_sha256'] == 'f551ee12c696cf62269fff2a08baac02f15078b592686e7507bed8046dbaa5eb'
failed = read(failed_ref['receipt']); attempt = Path(failed_ref['receipt']).parent
assert failed['policy'] == launch['fresh_compile_policy']
assert failed['command'] == [request['prefix'] + '/bin/coqc', '-q', '-R', '.', 'ConLeche', failed_name + '.v']
assert failed['cwd'] == str(BUILD) and failed['runner_sha256'] == ident['pinned_helpers']['linux_job.py']
assert failed['executable']['sha256'] == ident['tool_sha256']['coqc']
for p, digest in failed['inputs'].items():
    assert sha(p) == digest
    if not Path(p).is_relative_to(BUILD): external[Path(p)] = digest
assert not (BUILD / (failed_name + '.vo')).exists() and not (BUILD / 'compiled' / (failed_name + '.json')).exists()
log = (attempt / 'command.log').read_text()
assert 'line 23' in log and '"list Z"' in log and '"list nat"' in log
scope = {'schema': 'name_physical_reflag_failed_generation_preservation_scope_v1','build':str(BUILD),'anchors':ANCHORS,
    'outer_collection':{'path':str(TERMINAL / 'outer-session-collection.json'),'sha256':sha(TERMINAL / 'outer-session-collection.json')},
    'outer_exit_code':1,'outer_finished_utc':outer['finished_utc'],'plan_modules':628,'successful_prefix_modules':618,
    'successful_new_compiles':41,'reused_partial_certificate_objects':577,'command_receipts':44,
    'failed_actual_dependency_position_one_based':619,'failed_module':failed_name,'failed_receipt':failed_ref,
    'failed_command_exit':failed['exit_code'],'failed_elapsed_seconds':failed['elapsed_seconds'],'failed_resource_policy':failed['policy'],
    'raw_failure_log':log,'observed_failed_attempt_files':sorted(p.name for p in attempt.iterdir()),
    'observed_terminal_failure_result_present':True,'terminal_failure_result_note':'The driver wrote partial-extension-result.json with status=not_passed and exception. No passed result/kernel is present; the observed failure record is preserved exactly.',
    'failure_evidence_note':'The failed receipt retains four raw files; no final-memory.json exists for the failed attempt and none is invented.',
    'new_recursive_kernel_executed':False,'new_generation_kernel_accepted':False,'preservation_only_not_full_completed_verifier':True,
    'source_repair_performed':False,'compiler_or_kernel_launched_by_preserver':False,'proof_lock_acquired':False,
    'certificate_issued':False,'reusable_origin_created':False,**FLAGS}
scope_ref=save('failure-scope.json',scope)
external[Path(scope_ref['path'])]=scope_ref['sha256']
for p,digest in external.items():assert sha(p)==digest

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
    return {'schema': 'complete_name_physical_reflag_failed_generation_inventory_v1',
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
manifest={'schema':'whole_name_physical_reflag_failed_generation_archive_manifest_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status':'complete_archive_stream_readback_and_unchanged_original_inventory_verified',
    'archive':{'path':str(ARCHIVE),'sha256':sha(ARCHIVE),'bytes':ARCHIVE.stat().st_size,'format':'gzip level1, POSIX PAX tar, no symlink dereference'},
    'inventory_before':before_ref,'inventory_after':after_ref,'failure_scope':scope_ref,
    'preservation_script':{'path':str(Path(__file__).resolve()),'sha256':sha(__file__)},
    'generation_counts':dict(collections.Counter(row['kind'] for name,row in before['entries'].items() if name=='generation' or name.startswith('generation/'))),
    'external_source_control_file_count':len(external),'archive_member_count':len(seen),'readback_regular_bytes':checked_bytes,
    'source_plan_original_and_staged_sources_checked':628,'whole_generation_included':True,
    'before_after_byte_and_identity_inventory_equal':True,'archive_complete_member_set_equal':True,'archive_all_regular_file_bytes_rehashed':True,
    'archive_modes_uid_gid_mtime_and_symlink_targets_checked':True,'requires_split_for_64MiB_transport':ARCHIVE.stat().st_size>64*1024**2,
    'originals_modified':False,'source_repairs_performed':False,'compiler_or_kernel_executed':False,'proof_lock_acquired':False,
    'new_recursive_kernel_executed':False,'certificate_issued':False,'reusable_origin_created':False,**FLAGS,
    'scope':'Preservation and structural byte/receipt/count checks of the failed terminal Pool628 generation; no completed-success audit, kernel certificate, correspondence acceptance or future reuse authorization.'}
manifest_ref=save('archive-manifest.json',manifest)
print(json.dumps({'stage':'complete','archive':manifest['archive'],'manifest':manifest_ref,'counts':manifest['generation_counts'],
                  'external_files':len(external),'members':len(seen),'split_required':manifest['requires_split_for_64MiB_transport']}),flush=True)
