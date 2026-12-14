#!/usr/bin/env python3
"""Seal the finite source-only D12 plan; no selected payload traversal."""
import hashlib
import json
from pathlib import Path

P = Path(__file__).resolve().parent
NAMES = (
    'inspect-plan.py', 'selection-plan-v1.json', 'selection-plan-tool-return-v1.json',
    'observe-mat9-source.py', 'actual-MAT9-source-addendum-v1.json',
    'actual-MAT9-source-tool-return-v1.json', 'README.md',
    'independent-v1/selection-retention-plan-review-v1.json',
    'independent-v1/selection-retention-plan-review-tool-return-v1.json',
    'independent-v1/selection-retention-plan-review-v2.json',
    'independent-v1/selection-retention-plan-review-tool-return-v2.json',
    'independent-v1/finalauthor-plan-review-v1.json',
    'independent-v1/finalauthor-plan-review-tool-return-v1.json', 'seal.py',
)
PINNED = {
    'selection-plan-v1.json': '3a0c291d4c74d3da0ca4db636634cfafca967ee91d3a23f6f7de6e57d21c799b',
    'actual-MAT9-source-addendum-v1.json': '91e5713dd2f8cc1901f6115d62a125c48d123d143b1963c8e7959bbd451a4503',
    'independent-v1/selection-retention-plan-review-v2.json': 'b5baeda5a5ae8ae39003bddccf6d9a341ea965ce44465cc62111299d9c82cd00',
    'independent-v1/finalauthor-plan-review-v1.json': '8c7deb38176b8ad9ec48f144bbb778b3b3aff7b4cf089c6f6e80e7401fb66f5e',
}

def descriptor(path):
    raw = path.read_bytes()
    return {'path': str(path), 'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}

def emit(name, obj):
    raw = (json.dumps(obj, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
    with (P/name).open('xb') as out:
        out.write(raw)
    return descriptor(P/name)

def main():
    selected = {name: descriptor(P/name) for name in NAMES}
    for name, expected in PINNED.items():
        assert selected[name]['sha256'] == expected, name
    plan = json.loads((P/'selection-plan-v1.json').read_bytes())
    peer = json.loads((P/'independent-v1/finalauthor-plan-review-v1.json').read_bytes())
    assert plan['source_only_plan_passed'] is True
    assert peer['source_plan_review_passed'] is True and peer['blocking_findings'] == []
    for name in NAMES:
        if 'tool-return' in name:
            result = json.loads((P/name).read_bytes())
            assert result.get('result', result)['exit_code'] == 0, name
    # Only explicit source/metadata authority maps are rehashed, never input_refs.
    source_pins = {}
    for name, field in [('selection-plan-v1.json', 'checked_source_metadata'),
                        ('actual-MAT9-source-addendum-v1.json', 'checked_source_metadata'),
                        ('independent-v1/finalauthor-plan-review-v1.json', 'checked_files')]:
        for path, ref in json.loads((P/name).read_bytes())[field].items():
            expected = ref['sha256'] if isinstance(ref, dict) else ref
            actual = descriptor(Path(path))
            assert actual['sha256'] == expected, path
            if isinstance(ref, dict) and 'bytes' in ref:
                assert actual['bytes'] == ref['bytes'], path
            assert path not in source_pins or source_pins[path] == actual
            source_pins[path] = actual
    manifest = emit('manifest.json', {
        'schema': 'promotion_v13_D12_selection_plan_manifest_v1',
        'selected_files': selected, 'file_count': len(selected),
        'file_bytes': sum(x['bytes'] for x in selected.values()),
        'source_metadata_rehashed_count': len(source_pins),
        'selected_plan': selected['selection-plan-v1.json'],
        'selected_addendum': selected['actual-MAT9-source-addendum-v1.json'],
        'selected_peer': selected['independent-v1/finalauthor-plan-review-v1.json'],
        'source_only': True, 'proof_acceptance': False, 'full_port_complete': False,
    })
    allow = sorted((*NAMES, 'manifest.json', 'freeze.json', 'commit-allowlist.txt', 'seal-tool-return.json'))
    with (P/'commit-allowlist.txt').open('x') as out:
        out.write(''.join(str(P/name)+'\n' for name in allow))
    freeze = emit('freeze.json', {
        'schema': 'promotion_v13_D12_selection_plan_freeze_v1',
        'manifest': manifest, 'commit_allowlist': descriptor(P/'commit-allowlist.txt'),
        'own_packet_count': len(allow), 'all_prior_versions_preserved': True,
        'selected_peer_passed': True, 'source_only': True,
        'actual_D12_selection_count': None, 'actual_D12_selection_bytes': None,
        'runtime_admission': False, 'proof_acceptance': False, 'full_port_complete': False,
    })
    print(json.dumps({'manifest': manifest, 'freeze': freeze, 'own_packet_count': len(allow),
                      'source_metadata_rehashed_count': len(source_pins)}, sort_keys=True))

if __name__ == '__main__':
    main()
