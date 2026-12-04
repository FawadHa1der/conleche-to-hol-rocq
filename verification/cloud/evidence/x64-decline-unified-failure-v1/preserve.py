#!/usr/bin/env python3
"""Preserve the entire completed failed extension before its authorized repair."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import stat
import tarfile

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
BUILD = ROOT.parent / '.proof-native/linux-x64-decline-unified-v1'
LOG = ROOT.parent / '.proof-native/cloud-bootstrap/x64-decline-unified-v1.log'
OUT = Path(__file__).resolve().parent
FAILED = BUILD / 'evidence/20261204T020031-b8f01d2387e6470885be07aa452f8d40/receipt.json'

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def signature(path):
    row = path.lstat()
    return [row.st_dev, row.st_ino, row.st_mode, row.st_size, row.st_mtime_ns, row.st_ctime_ns]

def inventory(root):
    files, directories = {}, []
    for path in sorted(root.rglob('*')):
        row = path.lstat()
        if stat.S_ISDIR(row.st_mode):
            directories.append(str(path.relative_to(root)))
        else:
            assert stat.S_ISREG(row.st_mode), str(path)
            before = signature(path)
            files[str(path.relative_to(root))] = {'sha256': sha(path), 'bytes': row.st_size, 'stat': before}
            assert signature(path) == before
    return files, directories

def write(name, raw):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return sha(path)

def save(name, value):
    return write(name, (json.dumps(value, indent=2, sort_keys=True) + '\n').encode())

launch_path = CLOUD / 'x64-decline-unified-root-launch-plan-v2.json'
launch = json.loads(launch_path.read_text())
identity = json.loads((BUILD / 'identity.json').read_text())
plan = json.loads((BUILD / 'source-plan.json').read_text())
assert sha(BUILD / 'request.json') == launch['outer_request_expected_sha256'] == 'a8a8eb8fb1af52b10df558f2589e08c8db971ab2d8098a60d96888ef960a2e30'
assert json.loads((BUILD / 'request.json').read_text()) == launch['outer_request_expected']
assert identity['driver_sha256'] == launch['driver_sha256'] == sha(CLOUD / 'rocq_extend.py')
assert identity['plan_sha256'] == launch['plan_sha256'] == sha(CLOUD / 'x64-decline-unified-linux-dependencies-v1.json')
assert identity['source_pins_sha256'] == launch['source_pins_sha256'] == sha(CLOUD / 'x64-decline-unified-linux-source-pins-v1.json')
for name, digest in launch['reviewed_controls_sha256'].items():
    assert sha(CLOUD / name) == digest, name
for name, digest in identity['frozen_helpers'].items():
    assert sha(CLOUD / name) == digest, name
assert len(plan['modules']) == 8
for name, row in plan['modules'].items():
    assert sha(ROOT / row['path']) == sha(BUILD / (name + '.v')) == row['sha256'] == launch['source_pins'][name]
assert plan['modules']['X64DeclineUnified']['sha256'] == '53656916f17e86c9df199f59601cd27fd99650cf34c005e63a9a061ad2b336e9'
files, directories = inventory(BUILD)
controls = [launch_path, *[CLOUD / name for name in launch['reviewed_controls_sha256']],
    CLOUD / 'x64-decline-unified-root-launch-plan-v1.json',
    CLOUD / 'x64-decline-unified-prelaunch-correction-v1.json',
    CLOUD / 'x64-decline-unified-root-launch-v2-independent-preflight.json',
    CLOUD / 'x64-decline-unified-launch-candidate-v1.json',
    CLOUD / 'X64_DECLINE_UNIFIED_SCOPE_V1.md',
    CLOUD / 'evidence/prepare-x64-decline-unified-launch-candidate-v1.py',
    CLOUD / 'evidence/check-x64-unified-root-launch-v2.py',
    *[ROOT / row['path'] for row in plan['modules'].values()],
    *[path for path in (CLOUD / 'evidence/x64-decline-unified-source-v1').rglob('*') if path.is_file()]]
controls = list(dict.fromkeys(controls))
control_rows = {}
for path in controls:
    before = signature(path)
    raw = path.read_bytes()
    assert signature(path) == before
    dest = 'controls/' + str(path.relative_to(ROOT))
    digest = write(dest, raw)
    control_rows[str(path)] = {'snapshot': dest, 'sha256': digest, 'bytes': len(raw), 'stat': before}
log_stat = signature(LOG)
log_raw = LOG.read_bytes()
assert signature(LOG) == log_stat
log_sha = write('outer-driver.log', log_raw)
manifest = {'schema': 'failed_extension_archive_manifest_v1', 'original_build': str(BUILD),
    'files': files, 'directories': directories, 'controls': control_rows,
    'outer_log': {'path': str(LOG), 'sha256': log_sha, 'bytes': len(log_raw), 'stat': log_stat},
    'outer_execution_from_coordinator': {'session_id': 1829, 'collected_exit_code': 1},
    'outer_request_sha256': sha(BUILD / 'request.json'), 'root_launch_v2_sha256': sha(launch_path),
    'proof_acceptance': False, 'full_port_complete': False}
manifest_sha = save('archive-manifest.json', manifest)
archive = OUT / 'actual-failed-build.tar.gz'
with archive.open('xb') as stream:
    with tarfile.open(fileobj=stream, mode='w:gz', compresslevel=6) as tar:
        tar.add(BUILD, arcname='build', recursive=False)
        for name in directories:
            tar.add(BUILD / name, arcname='build/' + name, recursive=False)
        for name in files:
            tar.add(BUILD / name, arcname='build/' + name, recursive=False)
        tar.add(OUT / 'outer-driver.log', arcname='outer-driver.log', recursive=False)
        for row in control_rows.values():
            tar.add(OUT / row['snapshot'], arcname=row['snapshot'], recursive=False)
        tar.add(OUT / 'archive-manifest.json', arcname='archive-manifest.json', recursive=False)
    stream.flush()
    os.fsync(stream.fileno())
expected = {'build/' + name: {'sha256': row['sha256'], 'bytes': row['bytes']} for name, row in files.items()}
expected.update({row['snapshot']: {'sha256': row['sha256'], 'bytes': row['bytes']} for row in control_rows.values()})
expected['outer-driver.log'] = {'sha256': log_sha, 'bytes': len(log_raw)}
expected['archive-manifest.json'] = {'sha256': manifest_sha, 'bytes': (OUT / 'archive-manifest.json').stat().st_size}
seen, seen_dirs = set(), set()
with tarfile.open(archive, 'r:gz') as tar:
    for member in tar:
        if member.isdir():
            seen_dirs.add(member.name)
            continue
        assert member.isfile() and member.name in expected and member.name not in seen
        digest = hashlib.file_digest(tar.extractfile(member), 'sha256').hexdigest()
        assert {'sha256': digest, 'bytes': member.size} == expected[member.name], member.name
        seen.add(member.name)
assert seen == set(expected)
assert seen_dirs == {'build', *['build/' + name for name in directories]}
assert inventory(BUILD) == (files, directories), 'failed build changed during archival'
assert sha(LOG) == log_sha and signature(LOG) == log_stat
for path, row in control_rows.items():
    assert sha(path) == row['sha256'] and signature(Path(path)) == row['stat']
failed = json.loads(FAILED.read_text())
assert failed['status'] == 'command_failed' and failed['exit_code'] == 1
assert not (BUILD / 'X64DeclineUnified.vo').exists()
assert not (BUILD / 'extension-result.json').exists()
markers = list((BUILD / 'compiled').glob('*.json'))
assert len(markers) == 7
report = {'schema': 'failed_extension_archive_review_v1',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'entire_failed_tree_controls_outerlog_archived_tar_readback_and_original_recheck_passed',
    'archive_sha256': sha(archive), 'archive_bytes': archive.stat().st_size, 'manifest_sha256': manifest_sha,
    'build_files': len(files), 'build_bytes': sum(row['bytes'] for row in files.values()),
    'control_files': len(control_rows), 'archive_regular_files_checked': len(seen),
    'failed_receipt_sha256': sha(FAILED), 'failed_log_sha256': sha(FAILED.parent / 'command.log'),
    'failed_elapsed_seconds': failed['elapsed_seconds'], 'failed_sampled_peak_group_rss_bytes': failed['sampled_peak_group_rss_bytes'],
    'outer_request_sha256': sha(BUILD / 'request.json'), 'root_launch_v2_sha256': sha(launch_path),
    'identity_sha256': sha(BUILD / 'identity.json'), 'module_count': 8, 'completed_markers': 7,
    'reused_modules': identity['reused_modules'], 'fresh_successful_target': 'X64DeclineBytes',
    'failed_target': 'X64DeclineUnified', 'failed_target_object_present': False,
    'terminal_extension_result_present': False, 'outer_execution_from_coordinator': manifest['outer_execution_from_coordinator'],
    'original_build_source_or_controls_modified': False, 'compiler_or_kernel_invoked': False,
    'scope': 'Preservation only. The failed extension is not an accepted origin and must not be chained or resumed.',
    'proof_acceptance': False, 'full_port_complete': False}
report_sha = save('archive-review.json', report)
for path in OUT.rglob('*'):
    if path.is_file():
        path.chmod(0o444)
for path in [OUT, *[p for p in OUT.rglob('*') if p.is_dir()]]:
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    os.fsync(fd)
    os.close(fd)
print(json.dumps({'archive_sha256': report['archive_sha256'], 'review_sha256': report_sha,
    'build_files': len(files), 'build_bytes': report['build_bytes'], 'control_files': len(control_rows),
    'archive_regular_files_checked': len(seen), 'status': report['status']}))
