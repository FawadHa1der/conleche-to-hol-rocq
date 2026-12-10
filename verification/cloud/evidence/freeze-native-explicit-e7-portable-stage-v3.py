"""Freeze exact repository-only E7 history; no acquisition, Git or runtime work."""
from pathlib import Path
import hashlib
import json
import os
import stat

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
OUT = E / 'native-explicit-e7-portable-stage-v3'
SELF = E / 'freeze-native-explicit-e7-portable-stage-v3.py'
FIELDS = ('dev', 'ino', 'mode', 'nlink', 'size', 'mtime_ns', 'ctime_ns')


def require(value, message):
    if not value:
        raise ValueError(message)


def identity(s):
    return dict(zip(FIELDS, (s.st_dev, s.st_ino, s.st_mode, s.st_nlink,
                            s.st_size, s.st_mtime_ns, s.st_ctime_ns)))


def relative(p):
    return str(p.relative_to(R))


def canonical(p):
    require(p.is_absolute() and p == p.resolve(), 'noncanonical repository path')
    p.relative_to(R)
    for parent in p.parents:
        require(stat.S_ISDIR(parent.lstat().st_mode), 'nondirectory ancestor')


def digest(p):
    canonical(p)
    a = p.lstat()
    require(stat.S_ISREG(a.st_mode) and a.st_nlink == 1, 'nonregular or linked file')
    require(a.st_size <= 32 * 1024**2, 'file exceeds source-evidence byte cap')
    fd = os.open(p, os.O_RDONLY | os.O_NOFOLLOW)
    h = hashlib.sha256()
    length = 0
    with os.fdopen(fd, 'rb') as f:
        require(identity(os.fstat(f.fileno())) == identity(a), 'open identity changed')
        while True:
            chunk = f.read(1024**2)
            if not chunk:
                break
            length += len(chunk)
            h.update(chunk)
        require(identity(os.fstat(f.fileno())) == identity(a), 'descriptor identity changed')
    require(identity(p.lstat()) == identity(a) and length == a.st_size, 'leaf changed')
    return {'bytes': length, 'sha256': h.hexdigest()}, identity(a)


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def save(name, value):
    raw = value if isinstance(value, bytes) else encoded(value)
    with (OUT / name).open('xb') as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())


def source_members(p):
    canonical(p)
    s = p.lstat()
    if stat.S_ISREG(s.st_mode):
        require(s.st_nlink == 1, 'hardlinked selected file')
        require(p.suffix in {'.lean', '.json', '.py', '.log', '.stderr', '.md'},
                'non-source/evidence selected file type')
        return [p]
    require(stat.S_ISDIR(s.st_mode), 'nonregular selected root')
    found = []
    for child in sorted(p.iterdir()):
        found.extend(source_members(child))
        require(len(found) <= 10000, 'membership cap')
    return found


def run():
    OUT.mkdir(exist_ok=False)
    require(not (C / 'native-explicit-e7-source-acquisition-root-clearance-v16.json').exists(),
            'V16 clearance must remain absent at this freeze')
    require(not (E / 'native-explicit-e7-source-capture-v16').exists(),
            'V16 capture must remain absent at this freeze')
    old_dir = E / 'native-explicit-e7-portable-stage-v1'
    old_files_path = old_dir / 'files.json'
    old_files_digest, _ = digest(old_files_path)
    require(old_files_digest['sha256'] == 'ea067ef609318b3465eb7c87e98757eaa5ae7e170e97354e6abb4c1eef8eea89',
            'base packet file-index hash')
    old_files = json.loads(old_files_path.read_bytes())['files']
    roots = [SELF, C / 'NATIVE_EXPLICIT_E7_FROZEN_HISTORY_V15_V3.md',
             E / 'root-check-finite-e7-request-v1.py']
    # Preserve the failed earlier repository-only freeze without rewriting its bytes.
    roots += [E / 'freeze-native-explicit-e7-portable-stage-v2.py',
              E / 'native-explicit-e7-portable-stage-v2.log',
              E / 'native-explicit-e7-portable-stage-v2.stderr',
              E / 'native-explicit-e7-portable-stage-v2-tool-collection.json',
              E / 'native-explicit-e7-portable-stage-v2-failure-preservation.json',
              C / 'NATIVE_EXPLICIT_E7_FROZEN_HISTORY_V15.md']
    for v in range(7, 17):
        roots += [C / f'native-explicit-e7-source-acquisition-request-v{v}.json',
                  E / f'capture-native-explicit-e7-source-v{v}.py']
    for v in range(7, 16):
        roots += [C / f'native-explicit-e7-source-acquisition-root-clearance-v{v}.json',
                  E / f'native-explicit-e7-source-capture-v{v}',
                  E / f'native-explicit-e7-source-capture-v{v}.log',
                  E / f'native-explicit-e7-source-capture-v{v}.stderr',
                  E / f'native-explicit-e7-source-capture-v{v}-tool-collection.json']
    for v in range(6, 16):
        roots += [E / f'derive-native-explicit-e7-source-frontier-v{v}.py',
                  E / f'native-explicit-e7-source-design-v{v}',
                  E / f'native-explicit-e7-source-frontier-successor-source-v{v}.json',
                  E / f'native-explicit-e7-source-frontier-v{v}.log',
                  E / f'native-explicit-e7-source-frontier-v{v}.stderr',
                  E / f'native-explicit-e7-source-frontier-v{v}-tool-collection.json']
    roots = sorted(roots)
    require(len(roots) == len(set(roots)), 'duplicate roots')
    membership = {relative(p): [relative(q) for q in source_members(p)] for p in roots}
    files = {}
    identities = {}
    for members in membership.values():
        for name in members:
            require(name not in files and name not in old_files, 'overlap with frozen base or roots')
            files[name], identities[name] = digest(R / name)
    require(sum(row['bytes'] for row in files.values()) <= 512 * 1024**2, 'packet byte cap')

    def read(p):
        name = relative(p)
        require(name in files, 'read outside exact selected payload')
        raw = p.read_bytes()
        require(len(raw) == files[name]['bytes'] and hashlib.sha256(raw).hexdigest() == files[name]['sha256'],
                'selected JSON changed')
        return json.loads(raw)

    outside_references = {}

    def reference(p, expected):
        path = Path(p)
        if path.is_absolute():
            name = relative(path)
        else:
            name = str(path)
        if name in files:
            require(files[name]['sha256'] == expected, 'selected authority reference hash')
        elif name in old_files:
            require(old_files[name]['sha256'] == expected, 'base authority reference hash')
        else:
            require(name.startswith('verification/cloud/'), 'outside repository evidence reference')
            require(name not in outside_references or outside_references[name] == expected,
                    'outside historical reference disagreement')
            outside_references[name] = expected

    capture_rows = []
    for v in range(7, 16):
        base = E / f'native-explicit-e7-source-capture-v{v}'
        request_path = C / f'native-explicit-e7-source-acquisition-request-v{v}.json'
        clearance_path = C / f'native-explicit-e7-source-acquisition-root-clearance-v{v}.json'
        helper_path = E / f'capture-native-explicit-e7-source-v{v}.py'
        request = read(request_path)
        clearance = read(clearance_path)
        result = read(base / 'result.json')
        manifest = read(base / 'manifest.json')
        require(result['request_sha256'] == files[relative(request_path)]['sha256'], 'capture/request binding')
        require(result['root_clearance_sha256'] == files[relative(clearance_path)]['sha256'], 'capture/clearance binding')
        require(clearance['request']['sha256'] == result['request_sha256'], 'clearance/request binding')
        require(clearance['helper']['sha256'] == files[relative(helper_path)]['sha256'], 'clearance/helper binding')
        require(result['file_count'] == request['counts']['total_files'] == clearance['file_count'], 'capture count')
        require(result['bytes'] == request['counts']['total_bytes'] == clearance['total_bytes'], 'capture bytes')
        require(result['all_exclusive_plain_snapshots_rehashed'] is True and
                result['all_source_bytes_and_identities_unchanged'] is True and
                result['no_dynamic_extension'] is True, 'capture guards')
        require(result['full_port_complete'] is False and result['proof_acceptance'] is False and
                result['runtime_acceptance'] is False, 'capture acceptance flag')
        require(set(result['files']) == {row['module'] for row in request['files']}, 'capture exact leaf set')
        for row in result['files'].values():
            snapshot = Path(row['snapshot'])
            snapshot_name = relative(snapshot) if snapshot.is_absolute() else str(snapshot)
            require(files[snapshot_name] == {'bytes': row['bytes'], 'sha256': row['sha256']}, 'retained snapshot binding')
        for name, row in manifest['files'].items():
            require(files[relative(base / name)] == row, 'capture manifest binding')
        for name, expected in clearance['checked_files'].items():
            reference(name, expected)
        collection = read(E / f'native-explicit-e7-source-capture-v{v}-tool-collection.json')
        require(collection['collection']['tool_result']['exit_code'] == 0, 'capture terminal collection')
        capture_rows.append({'version': v, 'files': result['file_count'], 'bytes': result['bytes'],
                             'result_sha256': files[relative(base / 'result.json')]['sha256'],
                             'manifest_sha256': files[relative(base / 'manifest.json')]['sha256']})
    for v in range(6, 16):
        manifest = read(E / f'native-explicit-e7-source-design-v{v}/acquisition-request-manifest.json')
        for name, row in manifest['files'].items():
            reference(name, row['sha256'])
    summary = read(E / 'native-explicit-e7-source-design-v15/summary.json')
    require(summary['known_nodes'] == 2948 and summary['known_edges'] == 14215 and
            summary['checked_inputs'] == 4911 and summary['missing_sources'] == 8 and
            summary['proposal_files'] == 8 and summary['proposal_bytes'] == 51695 and
            summary['parser_blockers'] == {} and summary['full_port_complete'] is False,
            'stopped V15 frontier summary')
    frontier = read(E / 'native-explicit-e7-source-design-v15/source-frontier.json')
    for name in ['source_header_closure_complete', 'compiled_metadata_or_provider_closure_complete',
                 'actual_runtime_acceptance', 'proof_acceptance', 'full_port_complete']:
        require(frontier[name] is False, 'frontier gate incorrectly closed')
    pending = read(C / 'native-explicit-e7-source-acquisition-request-v16.json')
    require(pending['authorized'] is False and pending['executed'] is False and
            pending['counts']['total_files'] == 8 and pending['counts']['total_bytes'] == 51695,
            'pending V16 scope')

    for p in roots:
        require(membership[relative(p)] == [relative(q) for q in source_members(p)], 'selected membership changed')
    for name, row in files.items():
        again, observed = digest(R / name)
        require(again == row and observed == identities[name], 'second payload hash or identity mismatch')

    save('files.json', {'schema': 'native_explicit_e7_portable_stage_files_v3', 'files': files})
    save('identities.json', {'schema': 'native_explicit_e7_portable_stage_identities_v3',
                             'fields': list(FIELDS), 'local_observations_only': True, 'files': identities})
    root_rows = [{'path': name, 'file_count': len(members),
                  'bytes': sum(files[n]['bytes'] for n in members),
                  'canonical_member_index_sha256': hashlib.sha256(encoded({n: files[n] for n in members})).hexdigest()}
                 for name, members in membership.items()]
    selection = {
        'schema': 'native_explicit_e7_portable_stage_selection_v3',
        'scope': 'Post-V6 immutable source history through successful V15; pending V16 request/helper only.',
        'base_packet_commit_reported_by_root': '542d1ca2',
        'base_packet_file_index': {'path': relative(old_files_path), **old_files_digest},
        'base_packet_file_count': len(old_files),
        'base_failed_V2_preserved_and_unused': True,
        'root_count': len(roots), 'roots': root_rows,
        'file_count': len(files), 'bytes': sum(row['bytes'] for row in files.values()),
        'all_selected_file_bytes_rehashed_twice': True,
        'all_selected_leaf_seven_identities_unchanged': True,
        'selected_root_membership_checked_twice': True,
        'selected_payload_disjoint_from_base': True,
        'successful_captures': capture_rows,
        'new_capture_failure_paths': sorted(n for n in files if 'source-capture-' in n and 'failure' in n),
        'preserved_freeze_failure': 'verification/cloud/evidence/native-explicit-e7-portable-stage-v2-failure-preservation.json',
        'historical_references_outside_both_E7_stage_packets_not_read_here': outside_references,
        'stopped_frontier_summary': summary,
        'pending_request': {'version': 16, 'files': 8, 'bytes': 51695,
                            'request_sha256': files[relative(C / 'native-explicit-e7-source-acquisition-request-v16.json')]['sha256'],
                            'helper_sha256': files[relative(E / 'capture-native-explicit-e7-source-v16.py')]['sha256'],
                            'authorized': False, 'executed': False},
        'source_header_closure_complete': False,
        'compiled_metadata_or_provider_closure_complete': False,
        'actual_staging_or_commit_performed': False,
        'actual_original_source_runtime_provider_artifact_process_lock_archive_access': False,
        'root_independent_review_required': True,
        'proof_acceptance': False, 'runtime_acceptance': False, 'full_port_complete': False,
    }
    save('selection.json', selection)
    metadata = [relative(OUT / n) for n in ['files.json', 'identities.json', 'selection.json',
                                           'stage-paths.nul', 'stage-paths.txt', 'manifest.json']]
    metadata += [relative(E / n) for n in ['native-explicit-e7-portable-stage-v3.log',
                                          'native-explicit-e7-portable-stage-v3.stderr',
                                          'native-explicit-e7-portable-stage-v3-tool-collection.json']]
    stage_paths = sorted(list(files) + metadata)
    require(len(stage_paths) == len(set(stage_paths)), 'stage list duplication')
    require(all('\x00' not in p and '\n' not in p for p in stage_paths), 'stage path encoding')
    save('stage-paths.nul', b''.join(p.encode() + b'\x00' for p in stage_paths))
    save('stage-paths.txt', ('\n'.join(stage_paths) + '\n').encode())
    print(json.dumps({'payload_roots': len(roots), 'payload_files': len(files),
                      'payload_bytes': selection['bytes'], 'stage_file_count': len(stage_paths),
                      'successful_capture_count': len(capture_rows),
                      'successful_captured_leaves': sum(row['files'] for row in capture_rows),
                      'successful_captured_source_bytes': sum(row['bytes'] for row in capture_rows),
                      'missing_sources': 8, 'missing_source_bytes': 51695,
                      'source_header_closure_complete': False, 'full_port_complete': False}, sort_keys=True))


if __name__ == '__main__':
    run()
