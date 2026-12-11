import hashlib
import json
from pathlib import Path

E = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
O = E / 'persistent-string-promotion-historical-representation-summary-independent-v1'
H = E / 'persistent-string-promotion-historical-representation-summary-source-v1'


def digest(path):
    data = path.read_bytes()
    assert len(data) <= 16 * 2**20
    return hashlib.sha256(data).hexdigest()


def save(path, data):
    raw = json.dumps(data, indent=2, sort_keys=True).encode() + b'\n'
    with path.open('xb') as stream:
        stream.write(raw)
    return {'path': str(path), 'sha256': hashlib.sha256(raw).hexdigest()}


review = json.loads((O / 'review.json').read_bytes())
assert review['source_review_passed'] is True and review['blocking_findings'] == []
assert review['check_count'] == 246
assert all(review[k] is False for k in ['provider_executed', 'actual_payload_read',
    'integrated_source_review_passed', 'execution_authorization', 'proof_acceptance', 'full_port_complete'])
files = dict(review['checked_files'])
for path, sha in files.items():
    assert digest(Path(path)) == sha
for name in ['review.py', 'review.json', 'review-tool-return.json', 'seal.py']:
    path = O / name
    files[str(path)] = digest(path)
trailing = H / 'freeze-tool-return.json'
assert digest(trailing) == 'f48440735ebfe965414261caea4985d53f839325428181715bc253b389c42462'
files[str(trailing)] = digest(trailing)
manifest = save(O / 'manifest.json', {
    'schema': 'promotion_v13_historical_representation_summary_independent_manifest_v1',
    'file_count': len(files), 'files': files,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
freeze = save(O / 'freeze.json', {
    'schema': 'promotion_v13_historical_representation_summary_independent_freeze_v1',
    'manifest': manifest,
    'review': {'path': str(O / 'review.json'), 'sha256': digest(O / 'review.json')},
    'source_review_passed': True, 'blocking_findings': [],
    'scope': 'Pure summary contract source and fictional in-memory fixtures only; no provider/payload execution.',
    'integrated_source_review_passed': False, 'execution_authorization': False,
    'proof_acceptance': False, 'full_port_complete': False})
print(json.dumps({'manifest': manifest, 'freeze': freeze, 'file_count': len(files)}))
