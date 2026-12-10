"""Exact additive plumbing source packet; no Git, runtime or acquisition work."""
from pathlib import Path
import hashlib
import json
import os
import stat

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
INPUTS = E / 'native-explicit-theorem-stderr-plumbing-portable-inputs-v1'
OUT = E / 'native-explicit-theorem-stderr-plumbing-portable-v1'
ROOT_REVIEW = C / 'native-explicit-theorem-stderr-plumbing-root-source-review-v1.json'
PINS = {}


def require(value, message):
    if not value:
        raise ValueError(message)


def identity(s):
    return [s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns]


def relative(p):
    return str(p.relative_to(R))


def bind(p, expected=None, size=None):
    if not p.is_absolute():
        p = R / p
    require(p.is_relative_to(C) and p.resolve() == p, 'canonical repository evidence only')
    require(p.suffix in {'.json', '.py', '.lean', '.md', '.cpp', '.log', '.stderr'} or
            p == E / 'native-explicit-theorem-transport-m2-source-v1/m1-m2-source.diff',
            'source/evidence suffix only')
    for parent in p.parents:
        require(stat.S_ISDIR(parent.lstat().st_mode), 'canonical directory ancestors')
    a = p.lstat()
    require(stat.S_ISREG(a.st_mode) and a.st_nlink == 1, 'regular single-link file')
    require(a.st_size <= 4 * 1024**2, 'bounded retained metadata/source leaf')
    fd = os.open(p, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, 'rb') as f:
        require(identity(os.fstat(f.fileno())) == identity(a), 'opened identity changed')
        raw = f.read()
        require(identity(os.fstat(f.fileno())) == identity(a), 'descriptor identity changed')
    require(identity(p.lstat()) == identity(a), 'file changed')
    row = {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(), 'identity': identity(a)}
    require(expected is None or row['sha256'] == expected, 'frozen hash mismatch')
    require(size is None or row['bytes'] == size, 'frozen size mismatch')
    name = relative(p)
    require(name not in PINS or PINS[name] == row, 'input bytes/identity changed between reads')
    PINS[name] = row
    return raw


def read(p, expected=None):
    return json.loads(bind(p, expected))


def save(name, obj):
    raw = obj if isinstance(obj, bytes) else (json.dumps(obj, indent=2, sort_keys=True) + '\n').encode()
    with (OUT / name).open('xb') as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())


def main():
    OUT.mkdir(exist_ok=False)
    input_manifest = read(INPUTS / 'manifest.json', 'ec5f6fae4951a23667021a6996bbf9ceb100c3b81919617dc89e175ccbe1e7a9')
    for row in input_manifest['files']:
        bind(R / row['path'], row['sha256'], row['bytes'])
    required = read(INPUTS / 'required-files.json')['files']
    bases = read(INPUTS / 'known-base-files.json')['files']
    remaining = read(INPUTS / 'remaining-files.json')['files']
    require(len(required) == 66 and len(bases) == 5 and len(remaining) == 61, 'exact input/base counts')
    require(set(remaining) == set(required) - set(bases), 'exact conservative remainder')
    require(sum(row['bytes'] for row in required.values()) == 3140145 and
            sum(row['bytes'] for row in remaining.values()) == 2977832, 'exact required bytes')
    for name, row in required.items():
        bind(R / name, row['sha256'], row['bytes'])
    base_indices = {}
    for name, row in bases.items():
        if row['base_index'] not in base_indices:
            base_indices[row['base_index']] = read(R / row['base_index'], row['base_index_sha256'])['files']
        require(base_indices[row['base_index']][name] == required[name], 'known E7 committed-base descriptor')
    root = read(ROOT_REVIEW, '01f6a5c5d8a3b740b813555d9cee196dac5542231cdf33969d8a0c903f980c60')
    require(root['source_review_passed'] is True and root['issuer'] == 'root' and root['blocking_findings'] == [],
            'root bounded source acceptance')
    require(root['author_pure_cases'] == 187 and root['independent_cases'] == 91 and
            root['exact_five_fragment_assembly_verified'] is True, 'root source check counts')
    for key in ['actual_compilation_and_known_answer_checks_passed', 'execution_authorization',
                'noncircular_run_contract_supplier_implemented', 'outer_wrapper_OS_stream_and_collection_authenticated',
                'proof_acceptance', 'runtime_acceptance', 'semantic_producer_implemented', 'full_port_complete']:
        require(root[key] is False, 'root scope must remain source only')
    require(len(root['checked_files']) == 65, 'root exact finite pin count')
    for path, expected in root['checked_files'].items():
        name = relative(Path(path))
        require(name in required and required[name]['sha256'] == expected, 'root pin matches exact required input')
    payload_names = sorted(set(remaining) | {relative(ROOT_REVIEW), relative(Path(__file__)),
                                             *[relative(INPUTS / n) for n in
                                               ['manifest.json', 'required-files.json', 'known-base-files.json', 'remaining-files.json']]})
    require(len(payload_names) == 67 and not set(payload_names) & set(bases), 'exact additive payload')
    for name in payload_names:
        bind(R / name)
    payload = {name: {'bytes': PINS[name]['bytes'], 'sha256': PINS[name]['sha256']} for name in payload_names}
    for name, row in list(PINS.items()):
        bind(R / name, row['sha256'], row['bytes'])
    save('files.json', {'schema': 'native_stderr_plumbing_portable_files_v1', 'files': payload})
    save('input-pins.json', {'schema': 'native_stderr_plumbing_portable_input_pins_v1', 'files': PINS,
                            'all_bytes_rehashed_twice': True, 'seven_identity_fields_unchanged': True})
    selection = {'schema': 'native_stderr_plumbing_portable_selection_v1',
                 'scope': 'Exact author, failed peer V1, successful peer V2, controls, supplements and root source acceptance.',
                 'required_input_count': 66, 'required_input_bytes': 3140145,
                 'known_base_count': 5, 'known_base_bytes': 162313, 'known_base_files': bases,
                 'conservative_remainder_count': 61, 'conservative_remainder_bytes': 2977832,
                 'other_historical_control_Git_membership_not_queried': True,
                 'payload_file_count': len(payload), 'payload_bytes': sum(row['bytes'] for row in payload.values()),
                 'root_review': {'path': relative(ROOT_REVIEW), **payload[relative(ROOT_REVIEW)]},
                 'bounded_control_roots_only_no_recursive_history_revalidation': True,
                 'author_and_failed_successful_peer_packets_preserved': True,
                 'all_exact_root_65_pins_match_required_input_set': True,
                 'all_selected_and_base_bytes_rehashed_twice': True,
                 'seven_identity_fields_unchanged': True,
                 'known_base_paths_excluded_from_stage_list': True,
                 'source_review_passed': True, 'root_source_review_complete': True,
                 'uninvoked_plumbing_only': True, 'semantic_producer_implemented': False,
                 'outer_wrapper_OS_stream_and_collection_authenticated': False,
                 'noncircular_run_contract_supplier_implemented': False,
                 'actual_compilation_and_known_answer_checks_passed': False,
                 'all_ten_compiled_trust_gates_open': True,
                 'actual_staging_or_commit_performed': False,
                 'actual_original_source_provider_tool_process_lock_archive_access': False,
                 'execution_authorization': False, 'proof_acceptance': False,
                 'runtime_acceptance': False, 'full_port_complete': False}
    save('selection.json', selection)
    metadata = [relative(OUT / n) for n in ['files.json', 'input-pins.json', 'selection.json',
                                           'stage-paths.nul', 'stage-paths.txt', 'manifest.json']]
    metadata += [relative(E / n) for n in ['native-explicit-theorem-stderr-plumbing-portable-v1.log',
                                          'native-explicit-theorem-stderr-plumbing-portable-v1.stderr',
                                          'native-explicit-theorem-stderr-plumbing-portable-v1-tool-collection.json']]
    stage_paths = sorted(payload_names + metadata)
    require(len(stage_paths) == 76 and len(set(stage_paths)) == 76, 'exact stage paths')
    require(all('\x00' not in n and '\n' not in n for n in stage_paths), 'stage path encoding')
    save('stage-paths.nul', b''.join(n.encode() + b'\x00' for n in stage_paths))
    save('stage-paths.txt', ('\n'.join(stage_paths) + '\n').encode())
    print(json.dumps({'payload_files': len(payload), 'payload_bytes': selection['payload_bytes'],
                      'stage_files': 76, 'known_base_files': 5, 'root_source_review_complete': True,
                      'execution_authorization': False, 'full_port_complete': False}, sort_keys=True))


if __name__ == '__main__':
    main()
