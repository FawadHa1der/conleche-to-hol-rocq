#!/usr/bin/env python3
"""Seal the finite actual-parameter held-source packet."""
import hashlib
import json
from pathlib import Path

O = Path(__file__).resolve().parent
NAMES = (
    'README.md', 'resolve_actual.py', 'generation.json', 'generation-tool-return.json',
    'parameters.actual-static-driver-pending.json', 'paths.held.json',
    'configuration.pending.held.json', 'planner.held.py',
    'independent-v1/review-v1.json',
    'independent-v1/review-tool-return-v1.json', 'seal.py',
)
PINS = {
    'generation.json': '73bddfe18feb6387dff46c57156855fa718af29db9d301c18f71a17c3e689388',
    'generation-tool-return.json': '24d494e923a292889c88869660318d7ff9e02a18bb66e3a255a6e4d111d43af0',
    'parameters.actual-static-driver-pending.json': 'b0c079eaf1c6a482f92b200dcb48e22410aa2e85d399df6099c825e744026363',
    'resolve_actual.py': '2732a022ee96edfbe8657b33a3a10495ab32de20def7cb54cd56d2cc77cba651',
    'independent-v1/review-v1.json': '041d0cb2276ecdd15f651bd28b5301dcea083072190fac1684590728fb98e17a',
}

def desc(p):
    raw = p.read_bytes()
    return {'path': str(p), 'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}

def emit(name, obj):
    with (O/name).open('x') as out:
        out.write(json.dumps(obj, sort_keys=True, indent=2, allow_nan=False)+'\n')
    return desc(O/name)

def main():
    selected = {name: desc(O/name) for name in NAMES}
    for name, expected in PINS.items():
        assert type(expected) is str and selected[name]['sha256'] == expected, name
    generation = json.loads((O/'generation.json').read_bytes())
    peer = json.loads((O/'independent-v1/review-v1.json').read_bytes())
    assert generation['source_composition_passed'] is True and generation['blocking_findings'] == []
    assert peer['source_review_passed'] is True and peer['blocking_findings'] == []
    for name in ('generation-tool-return.json', 'independent-v1/review-tool-return-v1.json'):
        actual = json.loads((O/name).read_bytes())
        assert actual.get('result', actual)['exit_code'] == 0, name
    for role, ref in generation['actual_held_files'].items():
        assert desc(Path(ref['path'])) == ref, role
        assert generation['future_canonical_descriptors_not_placed_here'][role]['sha256'] == ref['sha256']
    params = json.loads((O/'parameters.actual-static-driver-pending.json').read_bytes())
    assert params['planner_source_root'] is params['planner_source_peer'] is None
    pins = {}
    for record in (generation, peer):
        for p, ref in record['checked_source_metadata'].items():
            actual = desc(Path(p))
            expected = ref['sha256'] if isinstance(ref, dict) else ref
            assert actual['sha256'] == expected, p
            if isinstance(ref, dict) and 'bytes' in ref:
                assert actual['bytes'] == ref['bytes'], p
            assert p not in pins or pins[p] == actual
            pins[p] = actual
    manifest = emit('manifest.json', {
        'schema': 'promotion_v13_D12_resolved_held_source_manifest_v1',
        'selected_files': selected, 'file_count': len(selected),
        'file_bytes': sum(v['bytes'] for v in selected.values()),
        'selected_generation': selected['generation.json'],
        'selected_peer': selected['independent-v1/review-v1.json'],
        'source_metadata_rehashed_count': len(pins),
        'actual_held_files': generation['actual_held_files'],
        'runtime_admission': False, 'proof_acceptance': False, 'full_port_complete': False,
    })
    allow = sorted((*NAMES, 'manifest.json', 'freeze.json', 'commit-allowlist.txt', 'seal-tool-return.json'))
    with (O/'commit-allowlist.txt').open('x') as out:
        out.write(''.join(str(O/name)+'\n' for name in allow))
    freeze = emit('freeze.json', {
        'schema': 'promotion_v13_D12_resolved_held_source_freeze_v1',
        'manifest': manifest, 'commit_allowlist': desc(O/'commit-allowlist.txt'),
        'own_packet_count': len(allow), 'source_composition_peer_passed': True,
        'canonical_outputs_written': False, 'actual_source_stat_census_performed': False,
        'driver_source_review_parameters': None, 'driver_bytes_emitted': False,
        'actual_final_SC_count': None, 'actual_final_SC_bytes': None,
        'runtime_admission': False, 'proof_acceptance': False, 'full_port_complete': False,
    })
    print(json.dumps({'manifest': manifest, 'freeze': freeze, 'own_packet_count': len(allow),
                      'source_metadata_rehashed_count': len(pins)}, sort_keys=True))

if __name__ == '__main__':
    main()
