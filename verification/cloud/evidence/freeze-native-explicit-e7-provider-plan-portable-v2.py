"""Additive terminal record and exact portable whitelist; no Git or original reads."""
from pathlib import Path
import hashlib
import json
import os
import stat

R = Path(__file__).resolve().parents[3]
C = R / 'verification/cloud'
E = C / 'evidence'
P = E / 'native-explicit-e7-provider-plan-source-v2'
OUT = E / 'native-explicit-e7-provider-plan-portable-v2'
PINS = {}


def ident(s):
    return [s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns]


def bind(path, expected=None):
    p = Path(path)
    assert p.is_relative_to(C) and p.resolve() == p
    a = p.lstat()
    assert stat.S_ISREG(a.st_mode) and a.st_nlink == 1 and a.st_size <= 32 * 1024**2
    fd = os.open(p, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, 'rb') as f:
        assert ident(os.fstat(f.fileno())) == ident(a)
        raw = f.read()
        assert ident(os.fstat(f.fileno())) == ident(a)
    assert ident(p.lstat()) == ident(a)
    row = {'path': str(p.relative_to(R)), 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(), 'identity': ident(a)}
    assert expected is None or row['sha256'] == expected
    assert row['path'] not in PINS or PINS[row['path']] == row
    PINS[row['path']] = row
    return raw


def desc(p):
    row = PINS[str(p.relative_to(R))]
    return {key: row[key] for key in ['path', 'bytes', 'sha256']}


def put(p, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with p.open('xb') as f:
        f.write(raw)
    assert bind(p) == raw
    return desc(p)


bind(Path(__file__))
candidate = C / 'native-explicit-e7-provider-plan-source-v2.json'
manifest = P / 'manifest.json'
freeze = P / 'freeze.json'
bind(candidate, '8de2516f738dc4b31dcaf3e3b35c74a983904d84d5df4163e456be92a23f2302')
frozen_manifest = json.loads(bind(manifest, 'c619a65428578ac909dc3da2aa90d5902dea77bd0fb58a43701e18ece856da5f'))
bind(freeze, '4445cfbf2019a5deedad54479198555bdbf793bfe71e8bc12cca7b1eda99d576')
for row in frozen_manifest['files']:
    assert len(bind(R / row['path'], row['sha256'])) == row['bytes']
inputs = json.loads(bind(P / 'input-pins.json'))['files']
for row in inputs:
    assert len(bind(R / row['path'], row['sha256'])) == row['bytes']
    assert PINS[row['path']]['identity'] == row['identity']
stdout = E / 'native-explicit-e7-provider-plan-freeze-v2.stdout'
stderr = E / 'native-explicit-e7-provider-plan-freeze-v2.stderr'
collection = E / 'native-explicit-e7-provider-plan-freeze-v2-tool-collection.json'
summary = json.loads(bind(stdout))
assert bind(stderr) == b''
terminal = json.loads(bind(collection))
assert terminal['terminal_exit_code'] == 0 and terminal['invocations'][-1]['result']['exit_code'] == 0
assert summary['descriptor'] == desc(candidate) and summary['manifest'] == desc(manifest) and summary['freeze'] == desc(freeze)
terminal_pin = put(E / 'native-explicit-e7-provider-plan-terminal-v2.json', {
    'schema': 'native_explicit_e7_provider_plan_freeze_terminal_v2',
    'candidate': desc(candidate), 'manifest': desc(manifest), 'freeze': desc(freeze),
    'stdout': desc(stdout), 'stderr': desc(stderr), 'tool_collection': desc(collection),
    'collected_terminal_exit': 0, 'author_pure_cases': 217,
    'source_only': True, 'independent_source_review_complete': False,
    'actual_provider_or_compiler_executed': False, 'execution_authorization': False,
    'compiled_correspondence_complete': False, 'runtime_acceptance': False,
    'proof_acceptance': False, 'resource_acceptance': False, 'full_port_complete': False})
for name, row in list(PINS.items()):
    bind(R / name, row['sha256'])
rows = [PINS[name] for name in sorted(PINS)]
OUT.mkdir(exist_ok=False)
file_rows = [{key: row[key] for key in ['path', 'bytes', 'sha256']} for row in rows]
files_pin = put(OUT / 'files.json', {'schema': 'native_e7_provider_plan_portable_files_v2', 'files': file_rows,
                                   'file_count': len(rows), 'file_bytes': sum(row['bytes'] for row in rows)})
ids_pin = put(OUT / 'identities.json', {'schema': 'native_e7_provider_plan_portable_identities_v2',
                                    'files': {row['path']: row['identity'] for row in rows},
                                    'all_files_full_reread': True, 'seven_fields_unchanged': True})
raw_paths = b''.join(row['path'].encode() + b'\0' for row in rows)
with (OUT / 'paths.nul').open('xb') as f:
    f.write(raw_paths)
assert bind(OUT / 'paths.nul') == raw_paths
paths_pin = desc(OUT / 'paths.nul')
index_pin = put(OUT / 'index.json', {'schema': 'native_e7_provider_plan_portable_index_v2',
    'candidate': desc(candidate), 'terminal': terminal_pin, 'files': files_pin, 'paths': paths_pin,
    'selected_file_count': len(rows), 'selected_file_bytes': sum(row['bytes'] for row in rows),
    'selection_includes_exact_retained_design_authorities': True,
    'Git_membership_not_claimed': True, 'Git_staging_or_commit_performed': False,
    'independent_source_review_complete': False, 'original_provider_or_artifact_access': False,
    'execution_authorization': False, 'full_port_complete': False})
manifest_pin = put(OUT / 'manifest.json', {'schema': 'native_e7_provider_plan_portable_manifest_v2',
    'files': [files_pin, ids_pin, paths_pin, index_pin], 'full_port_complete': False})
for name, row in list(PINS.items()):
    bind(R / name, row['sha256'])
print(json.dumps({'portable_manifest': manifest_pin, 'files': files_pin, 'paths': paths_pin, 'terminal': terminal_pin,
                  'selected_files': len(rows), 'selected_bytes': sum(row['bytes'] for row in rows),
                  'full_port_complete': False}, sort_keys=True))
