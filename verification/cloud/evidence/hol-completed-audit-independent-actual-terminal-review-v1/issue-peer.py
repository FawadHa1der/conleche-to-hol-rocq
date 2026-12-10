"""Issue only the exact verified draft after its real reviewer terminal zero."""
from pathlib import Path
import hashlib
import json
import os

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
D = C / 'evidence/hol-completed-audit-independent-actual-terminal-review-v1'
AUTH = C / 'evidence/hol-completed-audit-root-finite-actual-peer-authorization-v1.json'
AUTH_SHA = '1726f7c1a85df9df3dbdb173f62f02344fd7e7c1ba5fea3d42a888761cabf66c'
DRAFT_SHA = 'afb925a66df1ca4463834f88823fe047eedb82abbdd030c15c9b30f45b16acb1'
API = C / 'evidence/hol-remaining100-completed-audit-post-capture-source-v2/actual-peer-contract.py'
API_SHA = 'cecc6f5d7411360bbdab66878b6b3ecdc483088f4e403e5a49352f283bcea6d3'
def read(path, expected=None):
    raw = path.read_bytes()
    if expected is not None:
        assert hashlib.sha256(raw).hexdigest() == expected
    return raw
auth = json.loads(read(AUTH, AUTH_SHA))
col = json.loads(read(D / 'tool-collection.json'))
assert col['start']['result']['session_id'] == 27056
assert len(col['collections']) == 2
assert col['collections'][0]['arguments']['session_id'] == col['collections'][0]['result']['session_id'] == 27056
assert 'exit_code' not in col['collections'][0]['result']
terminal = col['collections'][1]
assert terminal['arguments']['session_id'] == 27056 and terminal['result']['exit_code'] == 0
assert 'session_id' not in terminal['result']
assert col['start']['result']['output'] == col['collections'][0]['result']['output'] == ''
status = json.loads(terminal['result']['output'])
assert status['passed'] is True and status['checked_files'] == 1167 and status['report_fields'] == 30
assert status['original_receipts'] == 106 and status['new_audit_samples'] == 5277
assert status['peer_draft'] == {'path':str(D / 'actual-peer-draft.json'), 'sha256':DRAFT_SHA}
checks = json.loads(read(D / 'actual-check-result.json'))
assert checks['review_passed'] is True and checks['blocking_findings'] == []
assert checks['expected_peer_map_count'] == 1167 and checks['exact_validator_buffer_count'] == 1163
hashes = json.loads(read(D / 'hash-observations.json'))
assert hashes['initial'] == hashes['final'] and set(hashes['initial']) == set(auth['expected_checked_files'])
members = json.loads(read(D / 'membership-observations.json'))
assert members['before'] == members['after'] and set(members['before']) == set(auth['expected_membership'])
draft = read(D / 'actual-peer-draft.json', DRAFT_SHA)
peer = json.loads(draft)
scope = {'__name__':'_actual_peer_consistency_before_issuance','__file__':str(API)}
exec(compile(read(API, API_SHA),str(API),'exec',dont_inherit=True,optimize=0),scope)
scope['validate_actual_peer'](peer,auth['expected_refs'],auth['expected_checked_files'],auth['earliest_review_utc'])
assert len(peer) == 27 and peer['checked_files'] == auth['expected_checked_files']
out = C / 'hol-completed-audit-independent-actual-terminal-review-v1.json'
with out.open('xb') as stream:
    stream.write(draft); stream.flush(); os.fsync(stream.fileno())
assert hashlib.sha256(out.read_bytes()).hexdigest() == DRAFT_SHA
print(json.dumps({'peer':str(out),'sha256':DRAFT_SHA,'keys':27,'checked_files':1167,
                  'actual_review_passed':True,'compiler_launch_authorized':False,
                  'proof_acceptance':False,'full_port_complete':False}))
