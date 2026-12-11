"""Freeze finite held source/metadata only; no operational source output."""
import hashlib
import json
from pathlib import Path

H = Path(__file__).resolve().parent
E = H.parent
C = E.parent
PINS = {}


def read(path, expected=None):
    raw = path.read_bytes()
    assert len(raw) <= 16 * 2**20
    digest = hashlib.sha256(raw).hexdigest()
    assert expected is None or digest == expected
    assert str(path) not in PINS or PINS[str(path)] == digest
    PINS[str(path)] = digest
    return raw


def save(name, value):
    raw = (json.dumps(value, sort_keys=True, indent=2) + '\n').encode()
    with (H / name).open('xb') as stream:
        stream.write(raw)
    return {'path': str(H / name), 'sha256': hashlib.sha256(raw).hexdigest()}


known = {
    'materializer': {'path': str(E / 'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'), 'sha256': '5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'},
    'materializer_root_review': {'path': str(C / 'persistent-string-promotion-boundary-builder-root-source-review-v8.json'), 'sha256': 'aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188'},
    'materializer_peer_review': {'path': str(C / 'persistent-string-promotion-boundary-builder-independent-source-review-v8.json'), 'sha256': '675f88b5d2ac037796f7a66c71f60ed87938af566382ae47ef859f1f310686aa'},
    'summary_root_review': {'path': str(C / 'persistent-string-promotion-historical-representation-summary-root-source-review-v1.json'), 'sha256': 'f7fb73d7aaa96a0d03bf0e573c30d61a9351056920b987908644799b2be15fa3'},
    'summary_peer_review': {'path': str(E / 'persistent-string-promotion-historical-representation-summary-independent-v1/review.json'), 'sha256': 'd4ad5befe7a6777378e8b7f9d7be679640d488f56b2be95cf04128d92fadf2ca'},
}
for d in known.values(): read(Path(d['path']), d['sha256'])
parameters = json.loads(read(H / 'PARAMETERS.pending.json'))
parameters['dependencies'].update(known)
known_ref = save('PARAMETERS.known.json', parameters)
checks = json.loads(read(H / 'source-checks.json'))
assert checks['source_checks_passed'] is True and checks['check_count'] == 74
assert checks['actual_provider_called'] is False and checks['generated_candidates_written'] is False
source_paths = [
    E / 'persistent-string-promotion-boundary-preparation-source-v8/prepare.py',
    E / 'persistent-string-promotion-final-boundary-review-source-v6/review.py',
    E / 'persistent-string-promotion-gate-materialization-source-v5/materialize.py',
    E / 'persistent-string-promotion-targeted-compact-metadata-source-v1/build.py',
    E / 'persistent-string-promotion-targeted-compact-metadata-source-v1/compact_metadata.py',
    E / 'persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py',
    E / 'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json',
    E / 'persistent-string-promotion-boundary-preparation-source-v8/acceptance/confirm-preparation.candidate.py',
    E / 'persistent-string-promotion-boundary-preparation-root-launch-v9/issue-request.py',
    E / 'persistent-string-promotion-gate-materialization-root-launch-v8/review-writer.py',
    E / 'persistent-string-promotion-gate-materialization-root-launch-v8/build-post-request.py',
    E / 'persistent-string-promotion-gate-materialization-root-launch-v8/issue-request.py',
    E / 'persistent-string-promotion-gate-materialization-root-post-source-v8/current_base.py',
    E / 'persistent-string-promotion-gate-materialization-root-post-source-v8/build-source.py',
]
for p in source_paths: read(p)
pending = ['dependencies.physical_selection', 'physical_selection_count', 'physical_selection_bytes']
for role, names in parameters['paths'].items(): pending.extend('paths.' + role + '.' + name for name in names)
pending.extend('boundary_sources.' + name for name in parameters['boundary_sources'])
pending.extend(('boundary_additional_controls', 'boundary_reviewer'))
state = save('source-state.json', {
    'schema': 'promotion_v13_downstream_summary_source_state_v1',
    'state': 'HELD_PARAMETERIZED_SOURCE_ONLY', 'known_parameters': known_ref,
    'pending_parameter_slots': sorted(pending),
    'source_checks_passed': True, 'source_check_count': checks['check_count'],
    'three_roles_only': True, 'later_consumers_implemented': False,
    'final_physical_selection_complete': False, 'all_final_additions_counted': False,
    'final_budget_feasibility_proved': False,
    'actual_consumer_main_called': False, 'actual_provider_called': False,
    'actual_payload_verification_performed': False, 'candidate_files_created': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
own = ['build.py', 'retained_summary.py', 'integration_fragments.py', 'test_build.py',
       'source-checks.json', 'checks-tool-return.json', 'PARAMETERS.pending.json',
       'PARAMETERS.known.json', 'CONTRACT.md', 'LATER_CONSUMERS.md', 'source-state.json', 'seal.py']
for name in own: read(H / name)
manifest = save('manifest.json', {
    'schema': 'promotion_v13_downstream_summary_source_manifest_v1',
    'files': dict(sorted(PINS.items())), 'file_count': len(PINS),
    'scope': 'Exact bounded source and metadata; no payload read or operational source placement.',
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
freeze = save('freeze.json', {
    'schema': 'promotion_v13_downstream_summary_source_freeze_v1',
    'manifest': manifest, 'source_state': state,
    'builder': {'path': str(H / 'build.py'), 'sha256': PINS[str(H / 'build.py')]},
    'independent_review_pending': True,
    'final_concrete_consumer_sources_issued': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
print(json.dumps({'manifest': manifest, 'freeze': freeze,
                  'builder_sha256': PINS[str(H / 'build.py')], 'file_count': len(PINS)}, sort_keys=True))
