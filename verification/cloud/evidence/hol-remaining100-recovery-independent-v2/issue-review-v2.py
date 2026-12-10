"""Freeze exact15-key peer metadata review only after collected checks pass."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import stat

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
D = C / 'evidence/hol-remaining100-recovery-independent-v2'
RESULT_SHA = 'c415de06b3709977b68de32c6130f9e368f782754f6cb450dd5ea483e95ddb2e'
HASHES_SHA = '6732ecd261b985a9f68ab3286de408756a137397163f1b5f47054a4e707a5f1d'
def bound_json(path, digest):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == digest
    return json.loads(raw)
result = bound_json(D / 'actual-check-result.json', RESULT_SHA)
hashes = bound_json(D / 'hash-observations.json', HASHES_SHA)
assert result['review_passed'] is True and result['blocking_findings'] == [] and result['check_count'] == 143
assert hashes['initial'] == hashes['final'] and len(result['checked_files']) == 981
extra = json.loads((D / 'additional-metadata-checks.json').read_bytes())
assert extra['passed'] is True and extra['check_count'] == 6
tools = json.loads((D / 'tool-collection.json').read_bytes())
assert tools['start']['result']['session_id'] == tools['terminal']['arguments']['session_id'] == 33953
assert tools['terminal']['result']['exit_code'] == 0 and tools['additional']['result']['exit_code'] == 0
pins = dict(result['checked_files'])
own = ['review-finite.py', 'additional-metadata-checks.py', 'additional-metadata-checks.json',
       'actual-check-result.json', 'hash-observations.json', 'tool-collection.json',
       'exploration-notes.json', 'REVIEW.md', 'issue-review.py', 'issue-review-v2.py',
       'issuance-failure-tool-collection.json', 'self-control-refreeze.json']
for name in own:
    p = D / name
    digest = hashlib.sha256(p.read_bytes()).hexdigest()
    assert str(p) not in pins or pins[str(p)] == digest
    pins[str(p)] = digest
source = D / 'review-finite.py'
raw = source.read_bytes()
assert hashlib.sha256(raw).hexdigest() == result['checked_files'][str(source)]
ns = {'__name__': '_peer_final_finite_recheck', '__file__': str(source)}
exec(compile(raw, str(source), 'exec'), ns)
ns['ALLOW'].update(pins)
ns['INITIAL'].update(hashes['final'])
refreeze = json.loads((D / 'self-control-refreeze.json').read_bytes())
assert refreeze['path'] == str(source) and refreeze['before'] == hashes['final'][str(source)]
assert refreeze['before']['sha256'] == refreeze['after']['sha256']
assert refreeze['before']['identity'][:6] == refreeze['after']['identity'][:6]
assert str(source) not in json.loads(Path(result['observation']['path']).read_bytes())['input_pins']
ns['INITIAL'][str(source)] = refreeze['after']
# Final issuance pass: unchanged original identities plus all supplemental
# exact controls. This does not repeat any guard/auditor or command execution.
for path, digest in sorted(pins.items()):
    ns['stream'](path, digest)
observation = ns['document'](result['observation'])
assert len(observation['input_pins']) == 977
assert all(pins.get(path) == digest for path, digest in observation['input_pins'].items())
old = ns['document'](observation['old_certificate'])
assert result['root_metadata_observation'] == old['root_metadata_observation']
review = {
    'schema': 'hol_remaining100_independent_recovery_review_v1',
    'reviewer': 'hol_recovery_metadata_peer',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source_review_passed': True,
    'blocking_findings': [],
    'checked_files': pins,
    'root_metadata_observation': old['root_metadata_observation'],
    'direct_tool_terminal_collected': False,
    'parent_exit_reobserved': False,
    'admission_scope': 'independent_read_only_completed_auditor_only',
    'all106_receipts_metadata_verified': True,
    'known8_metadata_verified': True,
    'receipt_metadata_not_independent_command_reexecution': True,
    'proof_acceptance': False,
    'full_port_complete': False,
}
assert len(review) == 15 and review['reviewer'] != 'root'
out = C / 'hol-remaining100-independent-recovery-review-v2.json'
ns['write'](out, review)
out.chmod(0o444)
print(json.dumps({'review': str(out), 'sha256': hashlib.sha256(out.read_bytes()).hexdigest(),
                  'keys': len(review), 'checked_files': len(pins), 'final_issuance_rehash_passed': True,
                  'proof_acceptance': False, 'full_port_complete': False}))
