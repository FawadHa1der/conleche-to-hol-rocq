"""Root source clearance for recording preserved actual returns in fresh wrappers."""
import ast, datetime, hashlib, json, os
from pathlib import Path
R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
D = E / 'persistent-string-promotion-boundary-preparation-v11-collection-adapter-v1'
pins = {
 D / 'recollect.draft01.py': '689a59a9e6bd0939ad24c0c7e1980f0fa22cb433022d7e6bc148963626348547',
 D / 'independent-v1/review.json': '3d85c7a90a5fedc813ef4f028a78ddc701947b8571c54c1bf52c73d1d20a000c',
 D / 'root-invocation-template.json': '883aa4930978b7296e1dec1ad3f6f524bcfeae43f76d54b1ca3c0cf17ccd2fad',
 D / 'CONTRACT.md': '7183d2d2c85aacd2527aea1507b04b22cb94e3590b2e0d0a9075afe888a6333c',
 E / 'persistent-string-promotion-boundary-preparation-source-v10/terminal-collection-contract.json': 'd39469d49773ef8b7f5548703e871023fa1c663ded281aa5e80351b61f3e48bc',
}
buffers = {}
for p, h in pins.items():
    assert p.is_file() and not p.is_symlink()
    raw = p.read_bytes()
    assert len(raw) <= 65536 and hashlib.sha256(raw).hexdigest() == h, str(p)
    buffers[p] = raw
peer = json.loads(buffers[D / 'independent-v1/review.json'])
assert peer['result'] == 'pass within stated source-only scope'
assert peer['check_count'] == 60 and peer['semantic_rejection_count'] == 30 and peer['forbidden_call_attempts'] == []
assert peer['selected_source'] == {'path': str(D / 'recollect.draft01.py'), 'sha256': pins[D / 'recollect.draft01.py'], 'bytes': 8922}
assert peer['proof_acceptance'] is peer['full_port_complete'] is peer['actual_adapter_executed'] is False
contract = json.loads(buffers[E / 'persistent-string-promotion-boundary-preparation-source-v10/terminal-collection-contract.json'])
assert contract['schema_only_collection_adapter_permitted'] is True
tree = ast.parse(buffers[D / 'recollect.draft01.py'])
fixed = next(ast.literal_eval(n.value) for n in tree.body if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'FLAGS' for t in n.targets))
assert fixed == {'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False, 'actual_full_preparation_accepted': False}
template = json.loads(buffers[D / 'root-invocation-template.json'])
assert template['argv'] == ['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12', '-I', '-B', str(D / 'recollect.draft01.py'), '--source-sha256', pins[D / 'recollect.draft01.py']]
assert template['workdir'] == str(R) and template['yield_time_ms'] == 1000 and template['max_output_tokens'] == 3000
record = {'schema': 'promotion_v13_retained_collection_adapter_root_source_review_v1',
 'issuer': 'root', 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'source_review_passed': True, 'blocking_findings': [], 'checked_files': {str(p): h for p, h in pins.items()},
 'scope': 'New recording wrappers for five fixed original metadata files. Only wrapper construction UTC fields change; exact original actual tool returns, arguments, session and order must be conserved and original bytes retained.',
 'timestamps_are_new_construction_events_not_original_call_return_instants': True,
 'strict_failure_chronology_and_parser_unchanged': True,
 'root_invocation_template': {'path': str(D / 'root-invocation-template.json'), 'sha256': pins[D / 'root-invocation-template.json']},
 'actual_adapter_executed_by_this_review': False, 'actual_failure_metadata_accepted': False,
 'actual_full_preparation_accepted': False, 'proof_acceptance': False, 'full_port_complete': False}
p = C / 'persistent-string-promotion-v13-retained-collection-adapter-root-source-review-v1.json'
raw = (json.dumps(record, indent=2, sort_keys=True) + '\n').encode()
with p.open('xb') as f:
    f.write(raw); f.flush(); os.fsync(f.fileno())
print(json.dumps({'path': str(p), 'sha256': hashlib.sha256(raw).hexdigest(), 'source_review_passed': True, 'actual_failure_metadata_accepted': False, 'full_port_complete': False}, sort_keys=True))
