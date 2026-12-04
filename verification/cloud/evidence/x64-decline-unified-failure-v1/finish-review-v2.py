#!/usr/bin/env python3
"""Read back the completed archive, correctly recognizing the failed result."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import stat
import tarfile

OUT = Path(__file__).resolve().parent
manifest_path = OUT / 'archive-manifest.json'
manifest = json.loads(manifest_path.read_text())
BUILD = Path(manifest['original_build'])

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def signature(path):
    row = path.lstat()
    return [row.st_dev, row.st_ino, row.st_mode, row.st_size, row.st_mtime_ns, row.st_ctime_ns]

expected = {'build/' + name: {'sha256': row['sha256'], 'bytes': row['bytes']} for name, row in manifest['files'].items()}
expected.update({row['snapshot']: {'sha256': row['sha256'], 'bytes': row['bytes']} for row in manifest['controls'].values()})
expected['outer-driver.log'] = {key: manifest['outer_log'][key] for key in ('sha256', 'bytes')}
expected['archive-manifest.json'] = {'sha256': sha(manifest_path), 'bytes': manifest_path.stat().st_size}
archive = OUT / 'actual-failed-build.tar.gz'
seen, directories = set(), set()
with tarfile.open(archive, 'r:gz') as tar:
    for member in tar:
        if member.isdir():
            directories.add(member.name)
            continue
        assert member.isfile() and member.name in expected and member.name not in seen
        digest = hashlib.file_digest(tar.extractfile(member), 'sha256').hexdigest()
        assert {'sha256': digest, 'bytes': member.size} == expected[member.name], member.name
        seen.add(member.name)
assert seen == set(expected)
assert directories == {'build', *['build/' + name for name in manifest['directories']]}
actual_files, actual_dirs = set(), set()
for path in BUILD.rglob('*'):
    relative = str(path.relative_to(BUILD))
    if path.is_dir():
        actual_dirs.add(relative)
    else:
        assert stat.S_ISREG(path.lstat().st_mode)
        row = manifest['files'][relative]
        assert signature(path) == row['stat'] and sha(path) == row['sha256']
        actual_files.add(relative)
assert actual_files == set(manifest['files']) and actual_dirs == set(manifest['directories'])
for path, row in manifest['controls'].items():
    assert signature(Path(path)) == row['stat'] and sha(path) == row['sha256']
    assert sha(OUT / row['snapshot']) == row['sha256']
assert sha(manifest['outer_log']['path']) == sha(OUT / 'outer-driver.log') == manifest['outer_log']['sha256']
assert signature(Path(manifest['outer_log']['path'])) == manifest['outer_log']['stat']
failed_path = BUILD / 'evidence/20261204T020031-b8f01d2387e6470885be07aa452f8d40/receipt.json'
failed = json.loads(failed_path.read_text())
result = json.loads((BUILD / 'extension-result.json').read_text())
identity = json.loads((BUILD / 'identity.json').read_text())
assert failed['status'] == 'command_failed' and failed['exit_code'] == 1
assert result['status'] == 'not_passed' and 'exception' in result
assert result['full_port_complete'] is result['proof_acceptance'] is False
assert not (BUILD / 'X64DeclineUnified.vo').exists()
assert len(list((BUILD / 'compiled').glob('*.json'))) == 7
assert sha(BUILD / 'request.json') == manifest['outer_request_sha256'] == 'a8a8eb8fb1af52b10df558f2589e08c8db971ab2d8098a60d96888ef960a2e30'
report = {
 'schema': 'failed_extension_archive_review_v2', 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'status': 'entire_failed_tree_controls_outerlog_archived_tar_readback_and_original_recheck_passed',
 'archive_sha256': sha(archive), 'archive_bytes': archive.stat().st_size, 'manifest_sha256': sha(manifest_path),
 'build_files': len(actual_files), 'build_bytes': sum(row['bytes'] for row in manifest['files'].values()),
 'control_files': len(manifest['controls']), 'archive_regular_files_checked': len(seen),
 'outer_request_sha256': sha(BUILD / 'request.json'), 'root_launch_v2_sha256': manifest['root_launch_v2_sha256'],
 'identity_sha256': sha(BUILD / 'identity.json'), 'failed_receipt_sha256': sha(failed_path),
 'failed_log_sha256': sha(failed_path.parent / 'command.log'), 'failed_elapsed_seconds': failed['elapsed_seconds'],
 'failed_sampled_peak_group_rss_bytes': failed['sampled_peak_group_rss_bytes'],
 'completed_markers': 7, 'reused_modules': identity['reused_modules'], 'fresh_successful_target': 'X64DeclineBytes',
 'failed_target': 'X64DeclineUnified', 'failed_target_object_present': False,
 'terminal_extension_result_present': True, 'terminal_extension_status': 'not_passed',
 'terminal_failed_result_sha256': sha(BUILD / 'extension-result.json'),
 'outer_execution_from_coordinator': manifest['outer_execution_from_coordinator'],
 'preservation_script_note': 'preserve.py completed archive and readback, then rejected the existence of extension-result.json. Inspection showed the expected finally-written not_passed failure record. This separate v2 verifier reread every archive file and original and explicitly validates that failure record; the original script/archive are preserved.',
 'original_preservation_script_sha256': sha(OUT / 'preserve.py'), 'review_script_sha256': sha(__file__),
 'original_build_source_or_controls_modified': False, 'compiler_or_kernel_invoked': False,
 'scope': 'Preservation only. Failed extension is not an accepted origin, cannot be chained or resumed.',
 'proof_acceptance': False, 'full_port_complete': False,
}
out = OUT / 'archive-review.json'
with out.open('x') as stream:
    json.dump(report, stream, indent=2, sort_keys=True)
    stream.write('\n')
    stream.flush()
    os.fsync(stream.fileno())
for path in OUT.rglob('*'):
    if path.is_file():
        path.chmod(0o444)
print(json.dumps({'archive_sha256': sha(archive), 'review_sha256': sha(out),
 'build_files': len(actual_files), 'build_bytes': report['build_bytes'], 'control_files': report['control_files'],
 'archive_regular_files_checked': len(seen), 'status': report['status']}))
