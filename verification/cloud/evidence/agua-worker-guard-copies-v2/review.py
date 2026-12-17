"""Reconstruct eligible sets from successful imports and all command inputs and outputs."""
import hashlib
import json
from pathlib import Path

folder = Path(__file__).resolve().parent
base = Path('/workspace/.proof-native')
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
doc = lambda p: json.loads(p.read_bytes())
index = doc(folder / 'plan.json')
manifest = doc(folder / 'manifest.json')
audit = base / manifest['audit']
end = base / manifest['current']
assert digest(folder / 'manifest.json') == index['manifest_sha256']
assert index['copies'].keys() == manifest['superseded'].keys()
assert set(index['copies']) == {f'agua-worker-nstr-entry-v{n}' for n in (2,3,4)}
assert not index['proof_acceptance'] and not index['full_port_complete']
first = set(doc(base / 'agua-worker-nstr-entry-v1/result.json')['reused_modules'])
assert len(first) == 4025
count = size = 0
for name, copies in index['copies'].items():
    build = base / name
    result = doc(build / 'result.json')
    assert result['status'] == 'failed' and result['compile_only'] is True
    assert first <= set(result['reused_modules'])
    keep = set(result['compiled_modules'])
    for ref in result['commands']:
        path = Path(ref['receipt'])
        assert digest(path) == ref['receipt_sha256']
        receipt = doc(path)
        for key in ('inputs', 'expected_outputs', 'outputs'):
            for value in receipt.get(key, ()):
                p = Path(value)
                if p.suffix == '.vo':
                    keep.add(p.stem)
    assert {n + '.vo' for n in first - keep} == copies.keys()
    for leaf, (sha, mode, stamp, length) in copies.items():
        assert digest(audit/leaf) == digest(end/leaf) == sha
        assert (audit/leaf).stat().st_size == length
        count += 1
        size += length
    print(name, len(copies))
print('files', count, 'logical bytes', size)
print('proof_acceptance=false full_port_complete=false')
