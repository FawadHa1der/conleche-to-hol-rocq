#!/usr/bin/env python3
"""Read only repository source/saved metadata; never run or model a native job."""
import collections
import gzip
import hashlib
import json
import os
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
DEST = CLOUD / 'evidence/native-helper-build-worker-independent-design-v1'

def guard(event, args):
    if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.posix_spawn', 'os.exec', 'os.listdir', 'os.scandir'):
        raise AssertionError('execution/directory observation outside design review: ' + event)
    if event == 'open' and args and isinstance(args[0], (str, bytes, os.PathLike)):
        path = Path(os.fsdecode(args[0]))
        assert path.is_absolute() and path.is_relative_to(CLOUD), path
        assert path.suffix in ('.json', '.md', '.py', '.gz'), path
sys.addaudithook(guard)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def relative(name):
    path = Path(name)
    assert not path.is_absolute() and '..' not in path.parts
    path = ROOT / path
    assert path.is_relative_to(CLOUD)
    return path

inputs = {}
def retain(path, expected=None, size=None):
    raw = path.read_bytes()
    digest = sha(raw)
    if expected is not None: assert digest == expected, path
    if size is not None: assert len(raw) == size, path
    inputs[str(path.relative_to(ROOT))] = {'sha256': digest, 'bytes': len(raw)}
    return raw

def parse(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            assert key not in result, key
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(AssertionError(value)))

def write(path, value):
    with path.open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write('\n')

assert not DEST.exists()
manifest_path = CLOUD / 'evidence/native-helper-build-worker-design-v1/manifest.json'
manifest = parse(retain(manifest_path, 'f2dc4281a82055eac92498b0b0d98bb5d7b1c2a5cc031a9f7b3da0e8c27695b2'))
raw_document = retain(CLOUD / 'NATIVE_HELPER_BUILD_WORKER_DESIGN_V1.md',
                      'ceff7a7c6ea33db62c837dc2bc78423d385ab58dafc3fcbe2ea64fc2b57c4242')
design = parse(retain(CLOUD / 'native-helper-build-worker-design-v1.json',
                      '561c369d9c4e6aa46448d769c934566678dafb3ed031178febd74bb8aa342d43'))
for name, pin in manifest['files'].items():
    raw = retain(relative(name), pin['sha256'], pin['bytes'])
    assert retain(relative(pin['snapshot']), pin['sha256'], pin['bytes']) == raw
assert len(design['repository_input_pins']) == manifest['repository_input_pins'] == 56
buffers = {}
for name, pin in design['repository_input_pins'].items():
    buffers[name] = retain(relative(name), pin['sha256'], pin['bytes'])

def saved(name):
    return parse(buffers['verification/cloud/' + name])

for key in ('compiler_isa_correspondence', 'execution_authorized', 'fixture_acceptance',
            'full_port_complete', 'proof_acceptance', 'ready', 'resource_profiles_approved', 'runtime_acceptance'):
    assert design[key] is False, key
assert all(value is None for value in design['actual_bindings'].values())
assert manifest['execution_authorization'] is False and manifest['native_or_proof_jobs_run'] is False
assert manifest['external_sources_default_outputs_and_tool_prefixes_read'] is False

transition = saved('native-helper-build-transition-source-plan-v1.json')
assert design['root_targets_from_frozen_transition_plan'] == transition['root_targets']
assert len(transition['root_targets']) == 13
assert collections.Counter(row['kind'] for row in transition['root_targets']) == {'library': 1, 'module': 8, 'executable': 4}
templates = design['phase_command_templates_not_launchable']
assert [phase['state'] for phase in templates] == ['S1', 'S2', 'S3', 'S4']
for phase, old in zip(templates, transition['phase_templates']):
    for key in ('state', 'kind', 'project', 'lake_args', 'target_names'):
        assert phase[key] == old[key], (phase['state'], key)
    assert all(value is None for key, value in phase.items() if key.startswith('actual_'))
assert templates[0]['target_names'] == templates[1]['target_names'] == ['ConLecheTests']
assert templates[2]['target_names'] == templates[3]['target_names']
assert len(templates[2]['target_names']) == len(set(templates[2]['target_names'])) == 12
assert {row['target'] for row in transition['root_targets']} == set(templates[0]['target_names'] + templates[2]['target_names'])
inventories = {
    'con-leche': saved('evidence/native-staging-v1/con-leche-source-inventory.json'),
    'con-agua': saved('evidence/native-staging-v1/con-agua-source-inventory.json'),
    'kraken': saved('evidence/native-staging-v1/kraken-source-inventory.json'),
}
for row in transition['root_targets']:
    assert inventories[row['project']][row['source']] == row['sha256']

ledger = saved('evidence/native-helper-context-source-v1/calculation-reviewed-candidate.json')
summary = saved('evidence/native-helper-setup-source-projection-v1/summary-v1.json')
projection_manifest = saved('evidence/native-helper-setup-source-projection-v1/result-manifest-v1.json')
compressed = projection_manifest['compressed_projection']
projection_bytes = gzip.decompress(retain(relative(compressed['path']), compressed['sha256'], compressed['bytes']))
assert sha(projection_bytes) == compressed['uncompressed_sha256'] == projection_manifest['projection']['sha256']
assert len(projection_bytes) == projection_manifest['projection']['bytes']
projection = parse(projection_bytes)
assert projection['failures'] == [] and projection['forbidden_calls'] == []
assert projection['source_projection_complete'] is True
for key in ('actual_artifact_bytes', 'actual_capabilities', 'actual_registry', 'actual_roots', 'actual_tool_facts'):
    assert projection[key] is None
for key in ('actual_jobs_audits_locks', 'actual_setup_trace_validation', 'proof_acceptance', 'runtime_acceptance', 'full_port_complete'):
    assert projection[key] is False

workspace_checks = []
project_counts = collections.Counter()
for index, (contexts, projected, small, claimed) in enumerate(zip(
        ledger['workspaces'], projection['workspaces'], summary['workspaces'],
        design['source_calculation_not_observed_output']['workspaces'])):
    expected_count = [560, 442][index]
    entries = contexts['module_contexts']
    setups = projected['projected_setups']
    assert len(entries) == len(setups) == expected_count
    bykey = {tuple(row['key']): row for row in entries}
    assert len(bykey) == expected_count
    seen = set()
    import_count = 0
    for row in setups:
        key = tuple(row['key'])
        assert key not in seen and key in bykey
        seen.add(key)
        original = bykey[key]
        for field in ('context', 'source', 'sha256'):
            assert row[field] == original[field]
        inventory_key = {'conleche': 'con-leche', 'conagua': 'con-agua', 'kraken': 'kraken'}[key[0]]
        assert row['sha256'] == inventories[inventory_key][row['source']]
        project_counts[key[0]] += 1
        assert row['setup']['isModule'] is True
        assert row['setup']['plugins'] == row['setup']['dynlibs'] == []
        assert row['source_display_path'].startswith('/HYPOTHETICAL/')
        import_count += len(row['setup']['importArts'])
    assert import_count == [60737, 27381][index]
    for source in (contexts, projected, small, claimed):
        assert source['fixed_targets'] == contexts['fixed_targets']
        assert source['phase_pair'] == contexts['phase_pair']
        assert source['nonlocal_import_names'] == contexts['nonlocal_import_names']
        assert source['nonlocal_import_resolution_claimed'] is False
    assert len(contexts['nonlocal_import_names']) == [16, 34][index]
    assert {tuple(row['categories']) for row in entries} <= {('ir',), ('ir', 'object')}
    objects = sum('object' in row['categories'] for row in entries)
    assert objects == [0, 270][index]
    assert not any('KrakenTactics' in str(row['key']) for row in entries)
    assert claimed['context_count'] == small['context_count'] == expected_count
    assert claimed['import_artifact_entries'] == small['import_artifact_entries'] == import_count
    workspace_checks.append({'phases': claimed['phase_pair'], 'contexts': expected_count,
                             'module_system_setups': expected_count, 'object_roles': objects,
                             'import_artifact_entries': import_count,
                             'unresolved_nonlocal_import_names': len(contexts['nonlocal_import_names']),
                             'source_inventory_and_context_hashes_match': True})
assert dict(project_counts) == design['source_calculation_not_observed_output']['module_contexts_by_project']
assert design['source_calculation_not_observed_output']['setups'] == 1002
assert design['source_calculation_not_observed_output']['actual_registry'] is None

runner = buffers['verification/cloud/linux_job.py'].decode()
runtime = buffers['verification/cloud/native_followon_runtime_v1.py'].decode()
assert 'start_new_session=True' in runner
assert "leader['pgrp'] != proc.pid" in runner
assert "self_info['pgrp']==self_info['pid']" in runtime
assert "table[child['pid']]['pgrp']==worker['pid']" in runtime
resources = design['resource_proposals_unapproved']
assert resources['empirical_fit_established'] is False and resources['RLIMIT_AS'] is False
assert resources['every_job_reserve_gib'] == 7 and resources['sample_seconds'] == 0.1
assert resources['cold_build'] == {'rss_gib': 16, 'timeout_seconds': 43200}
assert resources['observation'] == {'rss_gib': 2, 'timeout_seconds': 300}
assert resources['freshness'] == resources['independent_audit'] == {'rss_gib': 8, 'timeout_seconds': 7200}
retain(Path(__file__).absolute())
before = dict(inputs)
for name, pin in before.items():
    assert len(raw := relative(name).read_bytes()) == pin['bytes'] and sha(raw) == pin['sha256']

DEST.mkdir()
write(DEST / 'inputs-before.json', before)
write(DEST / 'source-checks.json', {
    'schema': 'native_helper_build_worker_independent_design_checks_v1',
    'candidate_manifest_sha256': sha(manifest_path.read_bytes()),
    'repository_input_pins_verified': 56, 'total_retained_repository_files': len(before),
    'candidate_snapshot_bytes_equal': True, 'all_actual_bindings_null': True,
    'targets': 13, 'target_kind_counts': {'library': 1, 'module': 8, 'executable': 4},
    'phase_order_and_argv_templates_equal_frozen_transition': True,
    'target_source_identities_equal_saved_inventories': True,
    'saved_projection_readback_only': True, 'projection_or_registry_reexecuted': False,
    'saved_projection_uncompressed_sha256': sha(projection_bytes),
    'workspaces': workspace_checks, 'module_contexts_by_project': dict(project_counts),
    'artifact_contract_and_semantics_implementation_read_not_executed': True,
    'process_group_clarification': 'Pinned runner launches a new worker session; native child and descendants must remain in worker.pid job PGID, not runner process own PGID.',
    'resources_unapproved_and_unmeasured': True,
    'external_paths_tools_proc_default_outputs_prefixes_read': False,
    'native_or_proof_jobs_run': False, 'actual_registry': None,
    'runtime_acceptance': False, 'proof_acceptance': False, 'full_port_complete': False,
})
after = {name: {'sha256': sha(raw := relative(name).read_bytes()), 'bytes': len(raw)} for name in before}
assert after == before
write(DEST / 'inputs-after.json', after)
print(json.dumps({'retained_repository_files': len(before), 'design_input_pins': 56,
                  'targets': 13, 'saved_setups': 1002, 'actual_registry': None,
                  'runtime_acceptance': False, 'full_port_complete': False}))
