"""Prepare, but do not stage, the exact frozen route packet selection.

Only route-history JSON reference structures are expanded. Their exact directly
pinned repository dependencies are retained as leaves; unrelated historical
dependency manifests are not recursively enlarged into this commit selection.
Original external runtime paths and command strings are never dereferenced.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import stat
import sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = Path('verification/cloud')
OUT_REL = CLOUD / 'evidence/native-explicit-theorem-output-route-portable-stage-v1'
OUT = ROOT / OUT_REL
OUT.mkdir(exist_ok=False)
selected = {}
assertions = []
blocked = []


def guard(event, args):
    if event == 'open' and isinstance(args[0], (str, bytes, os.PathLike)):
        path = Path(os.fsdecode(args[0])).absolute()
        mode, flags = args[1] or '', args[2] if len(args) > 2 else 0
        write = any(x in mode for x in 'wax+') or flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT)
        if not (path.is_relative_to(OUT) if write else path.is_relative_to(ROOT / CLOUD)):
            blocked.append({'event': event, 'path': str(path)})
            raise RuntimeError('outside retained-source stage-selection boundary')
    if event.startswith(('subprocess.', 'socket.')) or event in ('os.system', 'os.fork', 'os.posix_spawn'):
        blocked.append({'event': event})
        raise RuntimeError('Git, process and network operations forbidden')


sys.addaudithook(guard)


def portable(value):
    path = Path(value)
    if path.is_absolute():
        assert path.is_relative_to(ROOT), 'external reference refused without dereference'
        path = path.relative_to(ROOT)
    assert path.is_relative_to(CLOUD) and '..' not in path.parts
    assert str(path) == path.as_posix() and str(path) not in ('', '.')
    assert '\x00' not in str(path) and '\n' not in str(path) and '\r' not in str(path)
    assert not re.search(r'(^|[-_/])m2([-_/\.]|$)', str(path), re.I), 'active M2 excluded'
    assert path.suffix.lower() not in ('.olean', '.so', '.a', '.zip', '.gz', '.xz', '.tar', '.tgz'), 'provider/archive payload excluded'
    return path.as_posix()


def raw_read(relative):
    relative = portable(relative)
    path = ROOT
    for component in Path(relative).parts:
        path = path / component
        assert not stat.S_ISLNK(path.lstat().st_mode), 'symlink refused before read'
    before = path.lstat()
    assert stat.S_ISREG(before.st_mode)
    raw = path.read_bytes()
    after = path.lstat()
    signature = lambda s: (s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    assert signature(before) == signature(after), 'file changed during read'
    return raw


def add(path, reason, expected=None, size=None):
    relative = portable(path)
    raw = raw_read(relative)
    sha = hashlib.sha256(raw).hexdigest()
    assert expected is None or sha == expected, relative
    assert size is None or len(raw) == size, relative
    if relative in selected:
        assert selected[relative]['bytes'] == len(raw) and selected[relative]['sha256'] == sha
        selected[relative]['selected_by'].add(reason)
    else:
        selected[relative] = {'bytes': len(raw), 'sha256': sha, 'selected_by': {reason}}
    if expected is not None:
        assertions.append({'path': relative, 'sha256': expected, 'bytes': size, 'source': reason})
    return raw


def save(name, value):
    raw = (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
    with (OUT / name).open('xb') as file:
        file.write(raw)
    return {'path': (OUT_REL / name).as_posix(), 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


def save_bytes(name, raw):
    with (OUT / name).open('xb') as file:
        file.write(raw)
    return {'path': (OUT_REL / name).as_posix(), 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


directory_names = [
    'native-explicit-theorem-output-route-source-v1',
    'native-explicit-theorem-output-route-source-v2',
    'native-explicit-theorem-output-route-independent-v2',
    'native-explicit-theorem-output-route-independent-v3',
]
root_files = [
    'NATIVE_EXPLICIT_THEOREM_OUTPUT_ROUTE_SOURCE_V1.md',
    'NATIVE_EXPLICIT_THEOREM_OUTPUT_ROUTE_SOURCE_V2.md',
    'NATIVE_EXPLICIT_THEOREM_OUTPUT_ROUTE_INDEPENDENT_REVIEW_V3.md',
    'native-explicit-theorem-output-route-source-v1.json',
    'native-explicit-theorem-output-route-source-v2.json',
    'native-explicit-theorem-output-route-independent-source-review-v3.json',
    'native-explicit-theorem-output-route-root-source-review-v1.json',
    'evidence/freeze-native-theorem-output-route-source-v1.py',
    'evidence/freeze-native-theorem-output-route-source-v2.py',
    'evidence/review-native-output-route-independent-v2.py',
    'evidence/review-native-output-route-independent-v3.py',
    'evidence/recheck-native-output-route-coercion-independent-v3.py',
    'evidence/freeze-native-output-route-independent-v3.py',
]
root_review = (CLOUD / 'native-explicit-theorem-output-route-root-source-review-v1.json').as_posix()
add(root_review, 'parent-specified frozen root review',
    '70dcf0e7c00bca92a7b368eb08f52d709766570cdaf1441216dfb68f1feac256')
seeds = set()
for name in root_files:
    relative = (CLOUD / name).as_posix()
    add(relative, 'explicit coherent route-history root')
    seeds.add(relative)
directory_census = {}
for name in directory_names:
    directory = ROOT / CLOUD / 'evidence' / name
    assert directory.is_dir() and not directory.is_symlink()
    members = []
    for path in sorted(directory.iterdir()):
        assert path.is_file() and not path.is_symlink()
        relative = path.relative_to(ROOT).as_posix()
        add(relative, 'frozen route-history packet: ' + name)
        members.append(relative)
        seeds.add(relative)
    directory_census[(CLOUD / 'evidence' / name).as_posix()] = members
absent_v1 = CLOUD / 'evidence/native-explicit-theorem-output-route-independent-v1'
assert not (ROOT / absent_v1).exists(), 'unexpected history requires explicit inclusion review'


def inspect_refs(node, source, location='$'):
    if isinstance(node, dict):
        # Only identity-bearing maps/records select paths. Human descriptions,
        # command arguments, original-path strings and arbitrary JSON values do not.
        for key in ('files', 'checked_files'):
            mapping = node.get(key)
            if isinstance(mapping, dict):
                for path, record in mapping.items():
                    if isinstance(record, str) and re.fullmatch('[0-9a-f]{64}', record):
                        add(path, source + ':' + location + '.' + key, record)
                    elif isinstance(record, dict) and isinstance(record.get('sha256'), str):
                        add(path, source + ':' + location + '.' + key, record['sha256'], record.get('bytes'))
        if isinstance(node.get('path'), str):
            digest = node.get('sha256') or node.get('source_sha256')
            if isinstance(digest, str) and re.fullmatch('[0-9a-f]{64}', digest):
                add(node['path'], source + ':' + location, digest, node.get('bytes'))
        for key, value in node.items():
            if key not in ('files', 'checked_files'):
                inspect_refs(value, source, location + '.' + str(key))
    elif isinstance(node, list):
        for index, value in enumerate(node):
            inspect_refs(value, source, location + '[' + str(index) + ']')


for relative in sorted(seeds):
    if relative.endswith('.json'):
        inspect_refs(json.loads(raw_read(relative)), relative)
assert all('output-route' in p or 'OUTPUT_ROUTE' in p for p in seeds)
assert all(not re.search(r'(^|[-_/])m2([-_/\.]|$)', p, re.I) for p in selected)
assert root_review in selected
assert any(p.endswith('independent-v2/exact-failed-tool-collection.json') for p in selected)
assert any(p.endswith('source-v1/post-freeze-coercion-diagnosis.json') for p in selected)

warnings = {}
total_bytes = 0
for relative, record in sorted(selected.items()):
    raw = raw_read(relative)
    assert len(raw) == record['bytes'] and hashlib.sha256(raw).hexdigest() == record['sha256']
    total_bytes += len(raw)
    lines = raw.split(b'\n')
    if raw.endswith(b'\n'):
        lines.pop()
    findings = []
    for index, line in enumerate(lines, 1):
        if re.search(rb'[ \t\r]+$', line):
            findings.append({'line': index, 'kind': 'trailing-whitespace'})
        indent = re.match(rb'[ \t]*', line).group()
        if re.search(rb' +\t', indent):
            findings.append({'line': index, 'kind': 'space-before-tab-in-indent'})
    end = len(lines)
    while end > 0 and not lines[end - 1].strip(b' \t\r'):
        end -= 1
    if end < len(lines):
        findings.append({'line': end + 1, 'kind': 'blank-lines-at-EOF', 'count': len(lines) - end})
    if findings:
        warnings[relative] = findings

file_index = save('files.json', {
    'schema': 'native_output_route_portable_stage_files_v1',
    'paths_relative_to': 'repository_root',
    'files': {path: {**record, 'selected_by': sorted(record['selected_by'])} for path, record in sorted(selected.items())},
    'file_count': len(selected), 'bytes': total_bytes,
    'source_bytes_unchanged': True, 'proof_acceptance': False, 'full_port_complete': False,
})
paths = sorted(selected)
nul = b''.join(path.encode('utf-8') + b'\x00' for path in paths)
assert nul.split(b'\x00')[:-1] == [p.encode('utf-8') for p in paths]
stage_paths = save_bytes('stage-paths.nul', nul)
readable_paths = save_bytes('stage-paths.txt', ''.join(path + '\n' for path in paths).encode())
warning_index = save('whitespace-warnings.json', {
    'schema': 'native_output_route_preserved_whitespace_warnings_v1',
    'scan': 'Byte scan for trailing ASCII space/tab/CR, space before tab in leading indentation, and blank lines at EOF. No Git configuration or index read; not a Git diff claim.',
    'paths': warnings, 'path_count': len(warnings),
    'warning_count': sum(len(items) for items in warnings.values()),
    'preserve_exact_bytes': True, 'proof_acceptance': False, 'full_port_complete': False,
})
pin_index = save('validated-pins.json', {
    'schema': 'native_output_route_stage_validated_pins_v1',
    'identity_assertions': assertions, 'count': len(assertions),
    'all_matched_exact_repository_bytes': True, 'external_runtime_paths_dereferenced': False,
    'proof_acceptance': False, 'full_port_complete': False,
})
selection = save('selection.json', {
    'schema': 'native_output_route_portable_stage_selection_v1',
    'scope': 'Frozen route source V1/V2, retained independent V2/V3 history, root source review, and their directly frozen repository reference union only.',
    'reference_expansion': 'Only route-history seed JSON identity maps and records are expanded. Non-route dependency packets are exact pinned leaves; their unrelated transitive manifests are not expanded.',
    'root_review': {'path': root_review, 'sha256': selected[root_review]['sha256']},
    'explicit_root_files': [(CLOUD / name).as_posix() for name in root_files],
    'retained_packet_members': directory_census,
    'independent_V1_directory_absent': absent_v1.as_posix(),
    'failed_census_and_numeric0_history_preserved': True,
    'all_relevant_collection_supplements_included': True,
    'excluded': ['Active M2 drafts and all non-selected working-tree changes.', 'External runtime, provider, prefix, process, resource, archive and lock paths.', 'Recursive expansion of unrelated historical dependency manifests.'],
    'file_index': file_index, 'stage_paths_NUL': stage_paths,
    'readable_stage_paths': readable_paths, 'validated_pins': pin_index,
    'whitespace_warning_index': warning_index,
    'whitespace_warning_paths': sorted(warnings),
    'file_count': len(selected), 'bytes': total_bytes,
    'all_selected_file_bytes_rehashed_twice': True,
    'selected_paths_are_exact_files_not_directory_pathspecs': True,
    'selection_metadata_not_in_payload_stage_list': True,
    'selection_metadata_note': 'The NUL list is exactly the files indexed in files.json; new selection metadata is separately bound by manifest.json to avoid self-referential hashes.',
    'actual_staging_or_commit_performed': False,
    'repository_Git_configuration_or_index_read': False,
    'actual_Lean_or_collector_execution': False,
    'prohibited_access_attempts': blocked,
    'runtime_acceptance': False, 'proof_acceptance': False, 'full_port_complete': False,
})
script_relative = Path(__file__).relative_to(ROOT).as_posix()
script_raw = raw_read(script_relative)
manifest = save('manifest.json', {
    'schema': 'native_output_route_portable_stage_manifest_v1',
    'files': {row['path']: {'bytes': row['bytes'], 'sha256': row['sha256']}
              for row in (file_index, stage_paths, readable_paths, warning_index, pin_index, selection)},
    'builder': {'path': script_relative, 'bytes': len(script_raw), 'sha256': hashlib.sha256(script_raw).hexdigest()},
    'selected_payload_count': len(selected), 'actual_staging_or_commit_performed': False,
    'proof_acceptance': False, 'full_port_complete': False,
})
assert not blocked
print(json.dumps({'selected_files': len(selected), 'selected_bytes': total_bytes,
                  'validated_identity_assertions': len(assertions), 'whitespace_warning_paths': sorted(warnings),
                  'selection': selection, 'manifest': manifest, 'stage_paths_NUL': stage_paths,
                  'actual_staging_or_commit_performed': False, 'full_port_complete': False}), flush=True)
