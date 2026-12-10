"""Additional finite source-pin and original-parent metadata checks only."""
from pathlib import Path
import hashlib
import json

D = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-recovery-independent-v2')
result = json.loads((D / 'actual-check-result.json').read_bytes())
assert result['review_passed'] is True
source = D / 'review-finite.py'
raw = source.read_bytes()
assert hashlib.sha256(raw).hexdigest() == result['checked_files'][str(source)]
ns = {'__name__': '_finite_review_additional_metadata', '__file__': str(source)}
exec(compile(raw, str(source), 'exec'), ns)
ns['ALLOW'].update(result['checked_files'])
ns['INITIAL'].update(json.loads((D / 'hash-observations.json').read_bytes())['final'])
observation = ns['document'](result['observation'])
old = ns['document'](observation['old_certificate'])
known = {
    82422: 'bb57155e92d574ea272015e2c90c6578989f5ab3f095dff1a4854f1a50e87f97',
    52489: 'de0923d5feefd8215b14a099ac351b46538acba8ef63f82857f2e16ffde5e079',
    11972: '5a704b30d19696188f5316b40059933541568ba370fb1323ca7bdc2594b48c59',
}
checks = []
for job in observation['later_jobs']:
    assert len(job['receipt_refs']) == 1 and job['receipt_refs'][0]['sha256'] == known[job['session_id']]
    checks.append('exact-known-later-receipt-digest:' + str(job['session_id']))
parents = {ns['document'](ref)['leader']['ppid'] for ref in old['receipt_refs']}
assert parents == {230422} and parents <= set(old['all_known_launcher_pids'])
checks.append('all106-recorded-command-parents-equal-known230422')
source_review = ns['document'](observation['source_review'])
assert source_review['source_review_passed'] is True and source_review['blocking_findings'] == []
assert all(observation['input_pins'].get(p) == h for p, h in source_review['checked_files'].items())
assert all(source_review[k] is False for k in ('execution_authorization', 'proof_acceptance', 'full_port_complete'))
checks.append('reconnect-source-review-map-covered-with-false-authority')
assert observation['old_certificate']['sha256'] == 'd35e0aa7f00d6bd836e198d690e8d5e52d6a7ae5a7e1ff8493473bcac0576dea'
checks.append('fixed-old-certificate-anchor')
report = {'schema': 'hol_remaining100_additional_metadata_checks_v2', 'passed': True,
          'checks': checks, 'check_count': len(checks), 'retained_metadata_only': True,
          'direct_tool_terminal_collected': False, 'parent_exit_reobserved': False,
          'proof_acceptance': False, 'full_port_complete': False}
ns['write'](D / 'additional-metadata-checks.json', report)
print(json.dumps({'passed': True, 'checks': len(checks), 'proof_acceptance': False, 'full_port_complete': False}))
