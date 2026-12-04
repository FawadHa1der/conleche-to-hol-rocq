"""Read-only cross-check of saved source projection; no model/corpus rerun."""
import ast
import gzip
import hashlib
import json
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq')
BASE = ROOT / 'verification/cloud'
EVIDENCE = BASE / 'evidence/native-helper-setup-source-projection-v1'
PIN = '8836025e702d58752aff07205e58a01f41ca3424beb29111192fe823fab9a772'
checked_files = []


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def read(path, sha, size=None):
    raw = path.read_bytes()
    assert digest(raw) == sha, str(path)
    assert size is None or len(raw) == size, str(path)
    checked_files.append({'path': str(path), 'sha256': sha, 'bytes': len(raw)})
    return raw


def pairs(items):
    value = {}
    for k, v in items:
        assert k not in value, k
        value[k] = v
    return value


def parse(raw):
    return json.loads(raw, object_pairs_hook=pairs,
                      parse_constant=lambda x: (_ for _ in ()).throw(AssertionError(x)))


manifest = parse(read(EVIDENCE / 'result-manifest-v1.json', PIN))
buffers = {key: read(ROOT / manifest[key]['path'], manifest[key]['sha256'], manifest[key]['bytes'])
           for key in ('compressed_projection', 'controls_manifest', 'execution_record', 'projection', 'stderr', 'summary')}
assert buffers['stderr'] == b''
assert gzip.decompress(buffers['compressed_projection']) == buffers['projection']
controls_manifest = parse(buffers['controls_manifest'])
for item in controls_manifest['files'] + [controls_manifest['canonical_document'], controls_manifest['canonical_source']]:
    read(ROOT / item['path'], item['sha256'], item['bytes'])
driver = read(BASE / 'project_native_helper_setups_v1.py', 'aaaed6197bcb6222d84876ca920b6548fa70aeaa6fa103ccb944ff213f3fc3e3')
constants = {node.targets[0].id: ast.literal_eval(node.value) for node in ast.parse(driver).body
             if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name)
             and node.targets[0].id in {'CONTROL_PINS', 'PACKAGE_SPECS', 'WORKSPACES'}}
controls = {name: read(BASE / name, sha) for name, sha in constants['CONTROL_PINS'].items()}
expected_inputs = {}
for name, raw in controls.items():
    expected_inputs[str(BASE / name)] = (digest(raw), len(raw), 'frozen control/source')
source_counts = {}
for key, rootrel, label, invsha in constants['PACKAGE_SPECS']:
    path = BASE / 'evidence/native-staging-v1' / (label + '-source-inventory.json')
    invraw = read(path, invsha)
    inventory = parse(invraw)
    expected_inputs[str(path)] = (invsha, len(invraw), 'pinned source inventory')
    selected = [p for p in inventory if p.endswith('.lean') or p in {'lakefile.toml', 'lake-manifest.json', 'lean-toolchain'}]
    source_counts[key] = sum(p.endswith('.lean') for p in selected)
    for name in selected:
        path = Path('/workspace/.proof-native/native-builds/v1') / rootrel / name
        expected_inputs[str(path)] = (inventory[name], None, 'retained project source/config')

report = parse(buffers['projection'])
summary = parse(buffers['summary'])
execution = parse(buffers['execution_record'])
assert execution['exit_code'] == 0
assert execution['stdout'] == manifest['projection'] and execution['stderr'] == manifest['stderr']
assert execution['argv'] == ['python3', '-I', '-B', 'verification/cloud/evidence/native-helper-setup-source-projection-v1/controls/run_projection.py']
assert execution['cwd'] == str(ROOT)
assert report['schema'] == 'native_helper_setup_source_projection_v1'
assert report['source_projection_only'] is True and report['source_projection_complete'] is True
assert report['failures'] == [] and report['forbidden_calls'] == []
assert report['executed_projection_source_sha256'] == digest(driver)
for field in ('actual_roots', 'actual_tool_facts', 'actual_capabilities', 'actual_artifact_bytes', 'actual_registry'):
    assert report[field] is None and summary[field] is None
for field in ('actual_setup_trace_validation', 'actual_jobs_audits_locks', 'runtime_acceptance', 'proof_acceptance', 'full_port_complete'):
    assert report[field] is False and summary[field] is False
for field in ('runtime_acceptance', 'proof_acceptance', 'full_port_complete'):
    assert manifest[field] is False and controls_manifest[field] is False
anchors = report['retained_inputs']
assert len(anchors) == len(expected_inputs) == 3311
assert len({a['path'] for a in anchors}) == len(anchors)
for anchor in anchors:
    sha, size, role = expected_inputs[anchor['path']]
    assert anchor['sha256'] == anchor['expected_sha256'] == sha
    assert anchor['role'] == role
    assert type(anchor['bytes']) is int and anchor['bytes'] >= 0
    assert size is None or anchor['bytes'] == size
assert source_counts == report['retained_lean_source_counts'] == summary['retained_lean_source_counts']
assert source_counts == {'conleche': 915, 'conagua': 2292, 'kraken': 84}
assert summary['retained_inputs'] == len(anchors)
assert summary['failure_count'] == summary['forbidden_call_count'] == 0
assert summary['source_projection_complete'] is True
assert summary['projection_source_sha256'] == digest(driver)

contexts = parse(controls['evidence/native-helper-context-source-v1/calculation-reviewed-candidate.json'])
plan = parse(controls['native-helper-build-transition-source-plan-v1.json'])
assert len(report['workspaces']) == len(summary['workspaces']) == 2
counts = []
for row, summ, spec in zip(report['workspaces'], summary['workspaces'], constants['WORKSPACES']):
    version, packages, build, fresh, count, roots = spec
    expected, = [w for w in contexts['workspaces'] if w['version'] == version]
    phase, = [p for p in plan['phase_templates'] if p['state'] == build]
    assert phase['target_names'] == [t[2] for t in expected['fixed_targets']]
    assert phase['project'] == expected['fixed_targets'][0][0]
    assert row['version'] == version and row['phase_pair'] == [build, fresh]
    assert row['hypothetical_roots'] == roots and row['fixed_targets'] == expected['fixed_targets']
    assert row['context_count'] == row['expected_context_count'] == count
    assert row['exact_source_context_closure_equal'] is True and row['source_projection_complete'] is True
    assert row['failures'] == [] and row['nonlocal_import_resolution_claimed'] is False
    assert row['nonlocal_import_names'] == expected['nonlocal_import_names']
    wanted = {tuple(m['key']): m for m in expected['module_contexts']}
    assert len(wanted) == len(expected['module_contexts']) == count
    projected = {tuple(m['key']): m for m in row['projected_setups']}
    assert len(projected) == len(row['projected_setups']) == count and projected.keys() == wanted.keys()
    profiles = {tuple(c[k] for k in ('kind', 'package', 'library_name')): c for c in expected['contexts']}
    owners = {m['key'][1]: m['key'][0] for m in expected['module_contexts']}
    assert len(owners) == count
    root_package = expected['fixed_targets'][0][0]
    display = {k: r + ('/.' if k == root_package else '') for k, r in roots.items()}
    imports = 0
    for key, entry in projected.items():
        original = wanted[key]
        assert all(entry[k] == original[k] for k in ('key', 'context', 'source', 'sha256'))
        profile = profiles[tuple(entry['context'])]
        assert entry['source_display_path'] == display[key[0]] + '/./' + (profile['srcdir'] or '.') + '/' + key[1].replace('.', '/') + '.lean'
        setup = entry['setup']
        canonical = json.dumps(setup, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode()
        assert digest(canonical) == entry['setup_canonical_json_sha256']
        assert set(setup) == {'name', 'package', 'isModule', 'importArts', 'dynlibs', 'plugins', 'options'}
        assert setup['name'] == key[1] and setup['package'] == profile['package_id']
        assert setup['isModule'] is True and setup['options'] == profile['options']
        assert setup['dynlibs'] == setup['plugins'] == []
        imports += len(setup['importArts'])
        for name, paths in setup['importArts'].items():
            prefix = display[owners[name]] + '/.lake/build/lib/lean/' + name.replace('.', '/')
            assert len(paths) == 2 and len(paths[0]) in (2, 3)
            assert paths[0] == [prefix + '.' + ext for ext in ('olean', 'olean.server', 'olean.private')[:len(paths[0])]]
            assert paths[1] == [prefix + '.ir.sig', prefix + '.ir']
    assert summ == {k: v for k, v in row.items() if k not in ('projected_setups', 'failures', 'expected_context_count', 'source_projection_complete')} | {'setups': count, 'module_system': count, 'import_artifact_entries': imports}
    counts.append({'version': version, 'contexts': count, 'setups': count, 'import_artifact_entries': imports})
assert [c['import_artifact_entries'] for c in counts] == [60737, 27381]

print(json.dumps({'schema': 'independent_saved_source_projection_check_v1',
  'passed': True, 'checked_files': checked_files, 'workspaces': counts,
  'retained_input_anchors_checked': len(anchors), 'source_corpus_rerun': False,
  'actual_source_payloads_reread': False, 'actual_metadata_or_artifacts_read': False,
  'scope': 'saved source-result structural, digest, context and pin cross-check; no independent setup recurrence reexecution',
  'runtime_acceptance': False, 'proof_acceptance': False, 'full_port_complete': False}, sort_keys=True, indent=2))
