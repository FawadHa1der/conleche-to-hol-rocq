"""Freeze a repository-only source/fixture milestone; never run Lean or jobs."""
import hashlib
import json
from pathlib import Path
import stat

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OLD = HERE.parent / 'native-explicit-theorem-audit-source-v1'
DOC = 'verification/cloud/NATIVE_EXPLICIT_THEOREM_TRANSPORT_SOURCE_V1.md'
REPORT = 'verification/cloud/native-explicit-theorem-transport-source-v1.json'
checked = {}


def read(path, expected=None):
    p = Path(path)
    if not p.is_absolute(): p = ROOT / p
    p.relative_to(ROOT)
    if p.resolve() != p or not stat.S_ISREG(p.lstat().st_mode):
        raise ValueError('canonical regular repository file required: ' + str(p))
    before = p.stat(); data = p.read_bytes(); after = p.stat()
    identity = lambda s: (s.st_dev, s.st_ino, s.st_mode, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    assert identity(before) == identity(after) and len(data) == after.st_size
    sha = hashlib.sha256(data).hexdigest()
    if expected is not None: assert sha == expected, str(p)
    checked[str(p.relative_to(ROOT))] = {'bytes': len(data), 'sha256': sha}
    return data


def new(path, value):
    p = ROOT / path
    data = (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with p.open('xb') as f: f.write(data)
    assert p.read_bytes() == data
    return hashlib.sha256(data).hexdigest()


freeze = json.loads(read(OLD / 'source-freeze.json', '5100f0a513930b0980131cbe2eb7b13e4647ad232aadf1359e17bd2edc091f1b'))
manifest = json.loads(read(freeze['manifest']['path'], freeze['manifest']['sha256']))
inputs = json.loads(read(freeze['input_pins']['path'], freeze['input_pins']['sha256']))
for mapping in (manifest['files'], inputs['files']):
    for path, row in mapping.items(): read(path, row['sha256'])
read('verification/cloud/native-explicit-theorem-audit-source-spec-v1.json', '961ff2200fd21fd41f28518c1e2384b37fdcbcf21f6b30f90c8f7a2ebb0dc527')
read('verification/cloud/native-explicit-theorem-audit-independent-source-review-v1.json', '1a247d07d5d1191079e4e9bb8775e82faa70c8762b4d2cfb1b5da7f6381c7a23')
read('verification/cloud/native-explicit-theorem-audit-root-source-review-v1.json', '1cfcb5d989db3ec64a6be3e32e88a06be05506b29d39837d8d5ee3f1b9d64032')
alias = read(freeze['alias_candidate']['path'], '4401163bf7ed70bbb8c67779b12904f225a625d70c482171eb3336227efb1570')
assert [line[7:] for line in alias.decode().splitlines() if line.startswith('import ')] == freeze['alias_candidate']['direct_imports']
result = json.loads(read(HERE / 'test-results-v4.json'))
assert result['total'] == result['passed'] == 424 and result['failed'] == []
snapshot = dict(checked)
for path, row in snapshot.items(): read(path, row['sha256'])
pin_path = str(HERE.relative_to(ROOT) / 'input-pins.json')
pin_sha = new(pin_path, {'schema': 'native_theorem_transport_source_input_pins_v1', 'files': snapshot,
                        'repository_only': True, 'frozen_source_spec_preserved': True,
                        'no_external_path_dereference': True})
record = {
    'schema': 'native_explicit_theorem_transport_source_v1',
    'milestone': 'M1_closed_transport_and_compound_structural_consumer',
    'status': 'source_candidate_ready_for_independent_review_not_full_emitter_implementation',
    'document': {'path': DOC, 'sha256': hashlib.sha256(read(DOC)).hexdigest()},
    'consumer': {'path': str(HERE.relative_to(ROOT) / 'transport_consumer.py'),
                 'sha256': hashlib.sha256(read(HERE / 'transport_consumer.py')).hexdigest()},
    'fixture_suite': {'path': str(HERE.relative_to(ROOT) / 'test_transport.py'),
                      'sha256': hashlib.sha256(read(HERE / 'test_transport.py')).hexdigest(),
                      'cases': 424, 'all_pass': True, 'positive_fixtures_are_not_Lean_proofs': True},
    'input_pins': {'path': pin_path, 'sha256': pin_sha, 'count': len(snapshot)},
    'source_spec': freeze['source_spec'],
    'alias_candidate': freeze['alias_candidate'],
    'import_delta': [],
    'partial_helpers_compound_limits_closed': ['lambda_domain_and_BinderInfo', 'exact_ordered_w_universe_list', 'all_numeric_JSON_tokens_including_nonfinite_overflow'],
    'additive_raw_fields': ['checkedCSimpCount', 'externPresent'],
    'contract_supplier_open': ['independent_complete_constant_names', 'complete_final_csimp_map', 'provider_origins_and_private_companions', 'collector_authentication'],
    'remaining_implementation': ['Lean_structural_serializer_emitter', 'selected_API_context_and_kernel_calls', 'runtime_contract_supplier', 'complete_E7_source_provider_projection', 'independent_source_review'],
    'compiled_trust_gates_open': True,
    'original_D_satisfied': False,
    'sourceAuditComplete_observed': False,
    'actual_audit_accepted': False,
    'proof_acceptance': False,
    'runtime_acceptance': False,
    'resource_acceptance': False,
    'execution_authorization': False,
    'full_port_complete': False,
    'no_Lean_tool_process_prefix_artifact_lock_archive_commit': True,
}
report_sha = new(REPORT, record)
members = [DOC, REPORT] + [str(p.relative_to(ROOT)) for p in sorted(HERE.iterdir()) if p.is_file()]
files = {}
for path in members:
    read(path); files[path] = checked[path]
manifest_path = str(HERE.relative_to(ROOT) / 'manifest.json')
manifest_sha = new(manifest_path, {'schema': 'native_theorem_transport_source_manifest_v1', 'files': files,
                                  'source_only': True, 'full_port_complete': False})
freeze_path = str(HERE.relative_to(ROOT) / 'source-freeze.json')
freeze_sha = new(freeze_path, {'schema': 'native_theorem_transport_source_freeze_v1',
    'milestone': record['milestone'], 'report': {'path': REPORT, 'sha256': report_sha},
    'manifest': {'path': manifest_path, 'sha256': manifest_sha},
    'input_pins': record['input_pins'], 'consumer': record['consumer'],
    'Lean_emitter_implemented': False, 'actual_acceptance': False, 'full_port_complete': False})
print(json.dumps({'report': report_sha, 'manifest': manifest_sha, 'freeze': freeze_sha,
                  'prior_inputs_rehashed_twice': len(snapshot), 'packet_members': len(files)}, indent=2))
