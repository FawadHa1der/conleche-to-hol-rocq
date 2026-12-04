#!/usr/bin/env python3
"""Archive the terminal failed pool attempt, with full readback, before repair."""
import hashlib
import json
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
BUILD = Path('/workspace/.proof-native/linux-pool-copy0-facts-v3')
DEST = CLOUD / 'evidence/pool-copy0-facts-failure-v3'
OUTER = Path('/workspace/.proof-native/cloud-bootstrap/pool-copy0-facts-v3.log')
FAILED = BUILD / 'evidence/20261204T021802-3f1dcb13cc974a9b8107bb2e39ccb68e/receipt.json'

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def read(path):
    return json.loads(Path(path).read_bytes())

def write(path, value):
    with Path(path).open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write('\n')

def tree():
    files, directories = {}, []
    for path in sorted(BUILD.rglob('*')):
        need(not path.is_symlink(), 'unexpected symlink in stopped build')
        name = 'build/' + str(path.relative_to(BUILD))
        if path.is_dir():
            directories.append(name)
        else:
            need(path.is_file(), 'unexpected special file in stopped build')
            files[name] = path
    return files, directories

def main():
    result = read(BUILD / 'partial-extension-result.json')
    need(result['status'] == 'not_passed' and result['proof_acceptance'] is False
         and result['full_port_complete'] is False, 'not the terminal failed attempt')
    need(sha(FAILED) == '42dfbc14bd3169311b1cfb9a316b48f523ce421a72a87c2c46abd71d414e0ba6', 'failure receipt changed')
    receipt = read(FAILED)
    need(receipt['status'] == 'command_failed' and type(receipt['exit_code']) is int
         and receipt['exit_code'] == 1, 'unexpected child outcome')
    need('line 81' in (FAILED.parent / 'command.log').read_text()
         and 'No primitive equality found' in (FAILED.parent / 'command.log').read_text(), 'failure log changed')
    launch = CLOUD / 'pool-copy0-facts-root-launch-plan-v3.json'
    need(sha(launch) == 'f1510bfe5badcfb99547548d1ed7952b8614717b0ccf5d1e8d9b11d54e9d5824', 'root launch changed')
    alloc = ROOT / 'rocq/AguaLArenaPoolAlloc0.v'
    need(sha(alloc) == sha(BUILD / alloc.name) == '445cf5bc476078562115931143285404cf6cb22487a707e84377569941506268', 'allocator changed before archive')
    files, directories = tree()
    build_count = len(files)
    controls = {Path(__file__), OUTER, launch,
                CLOUD / 'pool-copy0-slots-repair-independent-source-review-v3.json'}
    for command in result['commands']:
        p = Path(command['receipt'])
        need(sha(p) == command['receipt_sha256'], 'command reference changed')
        for name in read(p)['inputs']:
            target = Path(name)
            if not target.is_relative_to(BUILD):
                controls.add(target)
    frozen = CLOUD / 'evidence/pool-copy0-slots-repair-v3/manifest.json'
    controls.add(frozen)
    for name, digest in read(frozen)['files'].items():
        target = ROOT / name
        need(sha(target) == digest, 'frozen v3 source/control changed: ' + name)
        controls.add(target)
    for name in ['AguaLArenaPoolGrow0', 'AguaLArenaPoolAlloc0', 'AguaLArenaPoolCopy0Loop', 'AguaLArenaPoolCopy0Memory']:
        p = ROOT / 'rocq' / (name + '.v')
        need(sha(p) == sha(BUILD / p.name), 'current/staged four-import source differs')
        controls.add(p)
    for target in sorted(controls):
        need(target.is_absolute() and target.is_relative_to('/workspace')
             and target.is_file() and not target.is_symlink(), 'invalid external control')
        need(target.suffix != '.env', 'environment file is outside archive scope')
        files['controls/' + str(target.relative_to('/workspace'))] = target
    rows = {name: {'source': str(p), 'sha256': sha(p), 'bytes': p.stat().st_size}
            for name, p in files.items()}
    DEST.mkdir(exist_ok=False)
    archive = DEST / 'failed-build-and-controls.tar.gz'
    with archive.open('xb') as stream:
        with tarfile.open(fileobj=stream, mode='w:gz', compresslevel=3) as tar:
            for name in directories:
                info = tarfile.TarInfo(name)
                info.type, info.mode = tarfile.DIRTYPE, 0o755
                tar.addfile(info)
            for name, p in files.items():
                tar.add(p, arcname=name, recursive=False)
    seen, seen_dirs = set(), set()
    with tarfile.open(archive, 'r:gz') as tar:
        for member in tar:
            need(member.name not in seen and member.name not in seen_dirs, 'duplicate tar member')
            if member.isdir():
                seen_dirs.add(member.name)
                continue
            need(member.isfile() and member.name in rows, 'unexpected tar member')
            with tar.extractfile(member) as stream:
                digest = hashlib.file_digest(stream, 'sha256').hexdigest()
            need(digest == rows[member.name]['sha256'] and member.size == rows[member.name]['bytes'], 'tar byte readback differs')
            seen.add(member.name)
    need(seen == set(rows) and seen_dirs == set(directories), 'incomplete archive')
    again, again_dirs = tree()
    need(set(again) == {name for name in rows if name.startswith('build/')}
         and again_dirs == directories, 'stopped build membership changed during preservation')
    for name, p in files.items():
        need(sha(p) == rows[name]['sha256'] and p.stat().st_size == rows[name]['bytes'], 'live source changed during preservation')
    report = {
        'schema': 'pool_copy0_facts_failure_preservation_v3',
        'status': 'complete_archive_and_all_member_readback_verified_before_repair',
        'archive': str(archive.relative_to(ROOT)), 'archive_sha256': sha(archive),
        'archive_bytes': archive.stat().st_size, 'files': rows, 'file_count': len(rows),
        'build_file_count': build_count, 'directory_count': len(directories),
        'failed_build': str(BUILD), 'outer_log': str(OUTER),
        'failure_receipt_sha256': sha(FAILED), 'failure_log_sha256': sha(FAILED.parent / 'command.log'),
        'failure': 'AguaLArenaPoolAlloc0.v:81 No primitive equality found',
        'source_before_sha256': sha(alloc), 'root_launch_sha256': sha(launch),
        'frozen_v3_manifest_sha256': sha(frozen),
        'root_reported_outer_exit_code': 1, 'root_reported_session': 90386,
        'root_reported_finished_utc': '2026-12-04T02:18:03.591151Z',
        'compile_markers_reported': 584, 'reused_reported': 577, 'compiled_reported': 7,
        'all_files_and_directories_preserved': True, 'every_tar_file_readback_hashed': True,
        'new_source_edits_before_archive': False, 'kernel_executed': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }
    write(DEST / 'manifest.json', report)
    print(json.dumps({k: report[k] for k in ['archive_sha256', 'archive_bytes', 'file_count', 'build_file_count', 'directory_count']}
                     | {'manifest_sha256': sha(DEST / 'manifest.json')}, indent=2))

if __name__ == '__main__':
    main()
