"""Seal finite independent source evidence; no runtime or selected-payload work."""
import hashlib
import json
from pathlib import Path

I = Path(__file__).parent
pins = {}
def read(path, expected=None):
    path = Path(path)
    with path.open('rb') as stream:
        raw = stream.read(16 * 2**20 + 1)
    assert len(raw) <= 16 * 2**20
    h = hashlib.sha256(raw).hexdigest()
    assert expected is None or h == expected
    if str(path) in pins:
        assert pins[str(path)] == h
    pins[str(path)] = h
    return raw

report = json.loads(read(I / 'review.json', 'c7b8a8bb4a079c954de1f834d65c6335b62c8b63205b4bc084e4e3802c1459f8'))
context = json.loads(read(I / 'context-requirements.json', 'e6348d61901da19d7e0717fea18faf539da2adba6fee50fa5eeb73d5bdf94d37'))
for source in [report, context]:
    for path, sha in source['checked_files'].items():
        read(path, sha)
own = [
    'README.md', 'context_requirements.py', 'context-requirements.json', 'context-requirements-tool-return.json',
    'review_builder.py', 'review_builder02.py', 'review_builder03.py', 'review.json',
    'harness-derivative-tool-return.json', 'failed-depth-assumption-initial-tool-return.json',
    'failed-depth-assumption-terminal-tool-return.json', 'review-initial-tool-return.json',
    'review-terminal-tool-return.json', 'seal.py',
]
for name in own:
    read(I / name)
manifest = {
    'schema': 'promotion_v13_g7_coherent_route_independent_source_manifest_v1',
    'selected_builder': report['builder'],
    'review': {'path': str(I / 'review.json'), 'sha256': pins[str(I / 'review.json')]},
    'source_reader_note': {'path': str(I / 'context-requirements.json'), 'sha256': pins[str(I / 'context-requirements.json')]},
    'checked_files': dict(sorted(pins.items())), 'pin_count': len(pins),
    'own_finite_files': own,
    'source_only': True, 'actual_target_writes': False, 'runtime_admission': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
}
def emit(name, document):
    raw = (json.dumps(document, sort_keys=True, indent=2) + '\n').encode()
    with (I / name).open('xb') as stream:
        stream.write(raw)
    return {'path': str(I / name), 'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}
m = emit('source-manifest.json', manifest)
f = emit('freeze.json', {
    'schema': 'promotion_v13_g7_coherent_route_independent_source_freeze_v1',
    'source_manifest': m, 'selected_builder': report['builder'], 'review': manifest['review'],
    'check_count': report['check_count'], 'negative_case_count': report['negative_case_count'],
    'checked_file_count': len(pins), 'frozen_own_file_count_including_manifest_and_freeze': len(own) + 2,
    'trailing_tool_return': 'seal-tool-return.json (outside self-hashing closure)',
    'source_review_passed': True, 'blocking_findings': [],
    'source_only': True, 'actual_target_writes': False, 'runtime_admission': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
})
print(json.dumps({'manifest': m, 'freeze': f, 'pin_count': len(pins), 'source_review_passed': True, 'full_port_complete': False}, sort_keys=True))
