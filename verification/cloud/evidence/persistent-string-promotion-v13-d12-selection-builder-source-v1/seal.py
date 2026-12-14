#!/usr/bin/env python3
"""Finite source packet seal; rehash explicit metadata only, never payload maps."""
import hashlib
import json
from pathlib import Path

O = Path(__file__).resolve().parent
NAMES = (
    'README.md', 'api-contract.json', 'api-contract-v2.json', 'baseline-inputs.json',
    'bootstrap-tool-return-01.json', 'bootstrap-tool-return-02.json',
    'build.draft01.py', 'build.draft02.py', 'build.draft03.py',
    'exercise.draft01.py', 'exercise.draft02.py',
    'parameters.pending.json', 'parameters.pending-v2.json',
    'source-authoring-tool-return-01.json', 'source-authoring-tool-return-02.json',
    'source-authoring-tool-return-03.json', 'source-tests-v1.json', 'source-tests-v2.json',
    'source-tests-tool-return-v1.json', 'source-tests-tool-return-v2.json',
    'test-authoring-tool-return-02.json',
    'independent-v1/probe-draft02-tool-return.json', 'independent-v1/review_builder.py',
    'independent-v1/final-review-v1.json', 'independent-v1/final-review-tool-return-v1.json',
    'seal.py',
)
PINS = {
    'build.draft03.py': '8a97a5b659f93da7fdaa010b6fce76c7ed5afed2c15dcbefd840c4ee3b265dfb',
    'api-contract-v2.json': 'eaa8de9f6f71f70bf75c75fbb2ae56f49182501649d9e779c562ee40bb58c743',
    'source-tests-v2.json': 'ec1726c071e7277e3333582369f8410557b17c8a6a15ed6043efab37ae6e10b2',
    'independent-v1/final-review-v1.json': 'fe9e2ef2bc4c83c7cb8d07f6a273b02ea5e426a21461b924ec21fae0620ccc99',
}

def desc(p):
    b = p.read_bytes()
    return {'path': str(p), 'sha256': hashlib.sha256(b).hexdigest(), 'bytes': len(b)}

def emit(name, obj):
    with (O/name).open('x') as out:
        out.write(json.dumps(obj, sort_keys=True, indent=2, allow_nan=False)+'\n')
    return desc(O/name)

def main():
    selected = {name: desc(O/name) for name in NAMES}
    for name, pin in PINS.items():
        assert type(pin) is str and selected[name]['sha256'] == pin, name
    tests = json.loads((O/'source-tests-v2.json').read_bytes())
    peer = json.loads((O/'independent-v1/final-review-v1.json').read_bytes())
    assert tests['source_tests_passed'] is True
    assert peer['source_review_passed'] is True and peer['blocking_findings'] == []
    for name in NAMES:
        if 'tool-return' in name:
            record = json.loads((O/name).read_bytes())
            if name == 'independent-v1/final-review-tool-return-v1.json':
                assert record['schema'] == 'promotion_v13_D12_builder_peer_actual_tool_returns_v1'
                assert record['fixture_exec_initial']['session_id'] == 28063
                assert record['fixture_write_stdin_terminal']['exit_code'] == 0
                assert record['api_contract_metadata_check']['exit_code'] == 0
                continue
            expected = 1 if name == 'bootstrap-tool-return-01.json' else 0
            assert record.get('result', record)['exit_code'] == expected, name
    pins = {}
    for record, field in [(tests, 'checked_source_metadata'), (peer, 'checked_source_metadata')]:
        for p, value in record[field].items():
            expected = value['sha256'] if isinstance(value, dict) else value
            actual = desc(Path(p))
            assert actual['sha256'] == expected, p
            if isinstance(value, dict) and 'bytes' in value:
                assert actual['bytes'] == value['bytes'], p
            assert p not in pins or pins[p] == actual
            pins[p] = actual
    manifest = emit('manifest.json', {
        'schema': 'promotion_v13_D12_selection_builder_source_manifest_v1',
        'selected_files': selected, 'file_count': len(selected),
        'file_bytes': sum(v['bytes'] for v in selected.values()),
        'selected_source': selected['build.draft03.py'],
        'selected_API_contract': selected['api-contract-v2.json'],
        'selected_peer': selected['independent-v1/final-review-v1.json'],
        'source_metadata_rehashed_count': len(pins),
        'all_prior_drafts_and_failure_returns_preserved': True,
        'fixture_authorities_or_runtime_outputs_saved': False,
        'runtime_admission': False, 'proof_acceptance': False, 'full_port_complete': False,
    })
    allow = sorted((*NAMES, 'manifest.json', 'freeze.json', 'commit-allowlist.txt', 'seal-tool-return.json'))
    with (O/'commit-allowlist.txt').open('x') as out:
        out.write(''.join(str(O/name)+'\n' for name in allow))
    freeze = emit('freeze.json', {
        'schema': 'promotion_v13_D12_selection_builder_source_freeze_v1',
        'manifest': manifest, 'commit_allowlist': desc(O/'commit-allowlist.txt'),
        'own_packet_count': len(allow), 'source_API_review_passed': True,
        'actual_MAT9_review_parameters': None, 'actual_planner_review_parameters': None,
        'actual_final_SC_count': None, 'actual_final_SC_bytes': None,
        'canonical_outputs_written': False, 'payload_read_or_stat': False,
        'runtime_admission': False, 'proof_acceptance': False, 'full_port_complete': False,
    })
    print(json.dumps({'manifest': manifest, 'freeze': freeze,
                      'own_packet_count': len(allow), 'source_metadata_rehashed_count': len(pins)}, sort_keys=True))

if __name__ == '__main__':
    main()
