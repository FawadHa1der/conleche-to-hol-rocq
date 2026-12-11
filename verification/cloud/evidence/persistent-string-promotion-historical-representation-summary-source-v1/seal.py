"""Seal this source-only packet; bounded source/metadata reads, no provider calls."""
import ast
import hashlib
import json
from pathlib import Path

H = Path(__file__).resolve().parent
B = H.parent / 'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1'


def raw(path):
    data = path.read_bytes()
    assert len(data) <= 16 * 2**20
    return data


def sha(data):
    return hashlib.sha256(data).hexdigest()


def save(name, value):
    data = (json.dumps(value, sort_keys=True, indent=2) + '\n').encode()
    with (H / name).open('xb') as stream:
        stream.write(data)
    return {'path': str(H / name), 'sha256': sha(data)}


provider = raw(B / 'provider.draft09.py')
policy_bytes = raw(B / 'fixed-policy-v4.json')
assert sha(provider) == 'b55630fa703309092b4cbbbf21e90287d89aca7ac570bfb652ac7fe0e5095ce3'
assert sha(policy_bytes) == 'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'
policy = json.loads(policy_bytes)
tree = ast.parse(provider)
segments = {}
for cls in tree.body:
    if isinstance(cls, ast.ClassDef):
        for method in cls.body:
            if isinstance(method, ast.FunctionDef) and (cls.name, method.name) in {
                ('_OperationBudget', 'accounting'), ('_OperationBudget', '_export'),
                ('_Provider', 'begin_phase'), ('_Provider', 'finish_phase'),
                ('_Provider', 'summary'), ('_Provider', 'fixed_post_replay'),
                ('_DigestScope', 'finish'), ('_WholeMapScope', 'finish')}:
                text = ast.get_source_segment(provider.decode(), method)
                segments[cls.name + '.' + method.name] = {
                    'line': method.lineno, 'last_line': method.end_lineno,
                    'source_segment_sha256': sha(text.encode())}
report = json.loads(raw(H / 'source-checks.json'))
assert report['source_checks_passed'] is True and report['check_count'] == 579
derivation = save('control-flow-derivation.json', {
    'schema': 'historical_representation_summary_control_flow_derivation_v1',
    'provider': {'path': str(B / 'provider.draft09.py'), 'sha256': sha(provider)},
    'policy': {'path': str(B / 'fixed-policy-v4.json'), 'sha256': sha(policy_bytes)},
    'source_segments': segments,
    'phase_export_schedule': {
        'prepare-only': {'metadata': 2, 'accounting': 1},
        'prepare+validate': {'metadata': 4, 'accounting': 2},
        'guard-only': {'metadata': 2, 'accounting': 1}},
    'schedule_scope': 'Exactly one fixed post and finish_phase summary per phase; no extra summary/accounting observations.',
    'g7_map_expected_represented_counts': {
        tag: len(spec['selected_paths']) for tag, spec in sorted(policy['G7']['map_contexts'].items())},
    'whole_map_expected_phase_coverage': {
        tag: spec['required_phases'] for tag, spec in sorted(policy['whole_map_contexts'].items())},
    'fixed_post_expected_result_canonical_sha256': policy['fixed_post_replay']['expected_result_canonical_sha256'],
    'source_contract_checks_passed': True, 'source_check_count': report['check_count'],
    'public_census_only_entrypoint': False,
    'physical_observations_authenticated_by_component': False,
    'actual_provider_called': False, 'actual_payload_verification_performed': False,
    'integration_complete': False, 'execution_authorization': False,
    'proof_acceptance': False, 'full_port_complete': False})
names = ['summary_contract.py', 'test_summary_contract.py', 'test_summary_contract.attempt01.py',
         'test-attempt01-tool-return.json', 'test-attempt02-tool-return.json',
         'source-checks.json', 'control-flow-derivation.json', 'API.md', 'seal.py']
paths = [H / name for name in names] + [B / 'provider.draft09.py', B / 'fixed-policy-v4.json']
files = {str(path): sha(raw(path)) for path in paths}
manifest = save('manifest.json', {
    'schema': 'historical_representation_summary_source_manifest_v1',
    'files': files, 'file_count': len(files),
    'scope': 'Bounded source and metadata only; no payload reads.',
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
freeze = save('freeze.json', {
    'schema': 'historical_representation_summary_source_freeze_v1',
    'manifest': manifest, 'derivation': derivation,
    'source': {'path': str(H / 'summary_contract.py'), 'sha256': files[str(H / 'summary_contract.py')]},
    'source_contract_checks_passed': True,
    'independent_review_pending': True, 'integration_complete': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
print(json.dumps({'manifest': manifest, 'freeze': freeze, 'source_sha256': files[str(H / 'summary_contract.py')],
                  'file_count': len(files)}, sort_keys=True))
