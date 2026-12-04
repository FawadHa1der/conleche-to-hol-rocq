#!/usr/bin/env python3
"""Root's retained source-review pin check; no imports from proof producers."""
import datetime
import hashlib
import json
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
checked = {}

def bind(path, expected=None):
    p = Path(path)
    if not p.is_absolute():
        p = ROOT / p
    if not p.is_relative_to(ROOT):
        raise ValueError('source review cannot bind live external input: ' + str(p))
    raw = p.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if expected is not None and digest != expected:
        raise ValueError('changed reviewed input: ' + str(p))
    if str(p) in checked and checked[str(p)] != digest:
        raise ValueError('inconsistent repeated input')
    checked[str(p)] = digest
    return raw

def pins(value):
    if isinstance(value, dict):
        if isinstance(value.get('path'), str) and isinstance(value.get('sha256'), str):
            bind(value['path'], value['sha256'])
        for key, child in value.items():
            if isinstance(child, str) and len(child) == 64 and (key.startswith('verification/') or key.startswith(str(ROOT) + '/')):
                bind(key, child)
            elif isinstance(child, (list, dict)):
                pins(child)
    elif isinstance(value, list):
        for child in value:
            pins(child)

anchors = {
    'hol-remaining100-independent-source-review-v2.json': 'b37a1b6482b346038639d6c2d5404dd2fc84805609928ac18fb9260f5e015623',
    'evidence/hol-remaining100-independent-source-v2/manifest.json': '3fcb157be822180438df16329ac7929271de8d6388d3e888937ebb22aafa4ffc',
    'evidence/hol-remaining100-source-v2/delivery.json': 'dc2ab9cc6e96a8d688d44b0d674a79f8b0f4ca1f2fce8e25ea630100c58c509f',
    'evidence/hol-remaining100-source-v2/freeze.json': '551d8a769aa925f698f2d5116f448217e666a0b14799f61793ef5ab935be6129',
    'hol-remaining100-root-source-disposition-v1.json': 'e3a8cfc03e0e219c307f31d442de31e6a920b3651e0644a59157beca8713be38',
}
for name, digest in anchors.items():
    pins(json.loads(bind(CLOUD / name, digest)))
plan = json.loads(bind(CLOUD / 'remaining100-linux-plan-v2.json', 'd0d6e83a47c761ca4a45a6f505fdf665643a3870c4a0b1a56f47788dafe3ffd1'))
if len(plan['recipe']) != 106 or plan['expected_export_count'] != 516:
    raise ValueError('wrong bounded contract')
bind(__file__)
report = {
    'schema': 'hol_remaining100_root_source_review_v2',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'source_correction_and_resource_proposal_approved_separate_serial_launch_pending',
    'source_review_passed': True,
    'blocking_findings': [],
    'root_read': 'Entire V2 correction diffs, full V2 producer, reconstruction document and independent review. Prior root V1 reading of complete producer/auditor/snapshot/evidence/contract and ML controls carries forward by pins. Independent review carries the unchanged 7198 mathematical source lines; root does not claim rereading or reproving all100.',
    'independent_fictional_tests': {'total': 161, 'author': 70, 'additional': 91, 'failures': 0, 'errors': 0, 'actual_proof_evidence': False},
    'scope': {'accepted_prefix_unchanged': 242, 'new_sources': 100, 'new_exports': 516, 'recipe_commands': 106, 'prospective_prefix': 342, 'historical_registry_446_accepted': False, 'stage2_accepted': False},
    'resource_proposal_approved': True,
    'resource_policy': {'rss_cap_bytes': 2**30, 'reserve_bytes': 7*2**30, 'compile_link_seconds': 90, 'objinfo_seconds': 30, 'replay_seconds': 1200, 'automatic_retry': False},
    'resource_reason': 'Actual242 replay321.633 seconds plus100 times2.28174 seconds/source gives549.807 seconds; doubled margin1099.615 rounds up to1200. Sampled1GiB RSS exceeds observed242 peak256.4MB. Admission remains actual8GiB effective headroom, not a reservation.',
    'next_authorized': 'Prepare a separately reviewed outer launch control using exact frozen argv, build/evidence paths, all source pins and selected interpreter/tool identities; guard optimization, recheck absent destinations, actual terminal collection and absent preceding process group, measured headroom/disk, and shared serial proof lock. No actual producer run until root schedules it after current native and queued694.',
    'actual_execution_authorized': False,
    'actual_proof_execution_by_review': False,
    'proof_acceptance': False,
    'full_port_complete': False,
    'limits': ['Finite snapshot observations are not an atomic filesystem snapshot.', 'Fresh actual replay, completed independent audit, evidence preservation and root bounded acceptance remain pending.', 'No historical446 identity, stage2, full correspondence or whole-port claim.'],
    'checked_files': len(checked),
    'checked_inputs': dict(sorted(checked.items())),
}
dest = CLOUD / 'hol-remaining100-root-source-review-v2.json'
with dest.open('x') as out:
    json.dump(report, out, indent=2, sort_keys=True)
    out.write('\n')
dest.chmod(0o444)
print(json.dumps({'path': str(dest), 'sha256': hashlib.sha256(dest.read_bytes()).hexdigest(), 'checked_files': len(checked)}))
