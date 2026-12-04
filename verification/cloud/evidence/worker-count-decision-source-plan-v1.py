#!/usr/bin/env python3
"""Freeze source-only count-decision metadata; no proof tools or locks."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
sys.path.insert(0, str(CLOUD))
import rocq_dependencies as dep
sys.path.insert(0, str(ROOT / 'verification'))
import check_rocq_tokens

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def save(path, obj):
    with path.open('x') as stream:
        json.dump(obj, stream, indent=2, sort_keys=True)
        stream.write('\n')

previous_path = CLOUD / 'worker-held-count-continuation-linux-dependencies-v1.json'
assert sha(previous_path) == '7b347f9d77d69fac97f517c0ea3292d72ed625c9c2904e17ac4ebcafae7cef14'
previous = json.loads(previous_path.read_text())
assert dep.plan(previous['targets']) == previous
new = {
    'SourceSchedulerQueueActorHeldReadValue': ('2d7bc0788ff7080dcc54948d39acf5bc3b1ccb5b3d442d29ea21886ee8a8efa8', 9),
    'SourceParallelWorkerCountDecision': ('d5f6baa2457b9172882bef98ac017ed4fc899f49e563fa924986ba8919ab7544', 11),
}
source_records = {}
for name, (expected, proof_count) in new.items():
    path = ROOT / 'rocq' / (name + '.v')
    assert sha(path) == expected, name
    source = path.read_text()
    assert source.count('Proof.') == source.count('Qed.') == proof_count
    assert not check_rocq_tokens.forbidden_tokens(source)
    code = dep.uncomment(source)
    assert not re.search(r'\b(?:admit|Admitted|Axiom|Axioms|Parameter|Parameters|Abort)\b', code)
    assert code.count('(') == code.count(')')
    source_records[name] = {'path': str(path.relative_to(ROOT)), 'sha256': expected,
                            'proof_qed_pairs': proof_count, 'lines': len(source.splitlines())}
targets = previous['targets'] + list(new)
plan = dep.plan(targets)
assert all(plan['modules'][name] == row for name, row in previous['modules'].items())
pins = {name: row['sha256'] for name, row in plan['modules'].items()}
checkpoint_path = ROOT / 'verification/logs/rocq-parallel-worker-claim-machine-closure-checkpoint.json'
assert sha(checkpoint_path) == 'e1dc5419c741e412f9c1c0631de22b3559946065bd3634b541bb48f346cdec7d'
historical = json.loads(checkpoint_path.read_text())['objects']
assert len(historical) == 4440
for name, row in historical.items():
    assert sha(ROOT / 'rocq' / (name + '.v')) == row['source_sha256'], name
old = set(plan['modules']) & set(historical)
for name in old:
    assert pins[name] == historical[name]['source_sha256']
drafts = {name: pins[name] for name in set(plan['modules']) - old}
assert set(drafts) == set(targets)
upstream = ROOT.parent / 'upstream-con-leche/ConLeche/Driver/ParInstall.lean'
assert sha(upstream) == '81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787'
assert upstream.read_text().splitlines()[561].strip() == 'if !(← sc.stop.get) && (← sc.deferredN.get) == 0 then'
assert upstream.read_text().splitlines()[562].strip() == 'sc.cv.wait sc.lock'
assert upstream.read_text().splitlines()[563].strip() == 'sc.lock.unlock'
prefix = 'worker-count-decision'
plan_path = CLOUD / (prefix + '-linux-dependencies-v1.json')
pins_path = CLOUD / (prefix + '-linux-source-pins-v1.json')
save(plan_path, plan)
save(pins_path, pins)
record = {
 'schema': 1, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'status': 'frozen_source_only_pending_independent_review_and_compilation',
 'sources': source_records, 'combined_targets': targets, 'source_only_modules': drafts,
 'dependency_plan_sha256': sha(plan_path), 'source_pins_sha256': sha(pins_path),
 'module_count': plan['module_count'], 'import_edges': sum(len(row['imports']) for row in plan['modules'].values()),
 'historical_prerequisite_source_matches': len(old), 'historical_main_sources_rehashed_unchanged': len(historical),
 'previous_plan_rows_unchanged': len(previous['modules']), 'previous_plan_sha256': sha(previous_path),
 'historical_checkpoint_sha256': sha(checkpoint_path), 'source_dependency_helper_sha256': sha(CLOUD / 'rocq_dependencies.py'),
 'preparation_script_sha256': sha(__file__),
 'upstream_commit': 'e3fd221f1e43826653e210ff725fb2cc3e0d93f0', 'upstream_source_sha256': sha(upstream), 'upstream_lines': [562, 563, 564],
 'initial_gap': 'Static DoneRead invariant plus retained Returned count does not by itself correlate stale reply with current count; Good constrains the cell or current holder, not all historical Returned replies.',
 'new_derived_fact': 'Actual fresh held-read history: inactive raw transaction derives Safe None, forbids count writers, preserves staged count, and derives retained reply=current staged value and tree size. Physical cell may be None while another reader holds it.',
 'decision_scope': 'Test the retained source reply. Derive actual M.wait releasing ownership/registering Sleeping on zero, or actual M.unlock/Released on nonzero. Keep Q.Valid/Quiet and foreign active protocol; no whole operation endpoint is a premise.',
 'constructive_bound': 'At most20 modeled steps from the initialized old WaitBoundary through ordered entry, fresh count completion and one wait-entry/unlock primitive, conditional on actual successful mutex acquisition.',
 'limitations': [
  'SleepEntered is atomic wait entry only, not a returned condition wait.',
  'No wake, reacquisition, post-wait unlock, recursive StopBegin or whole nextReady completion.',
  'No acquisition fairness, wakeup fairness, arbitrary foreign scheduler interleaving or foreign outer-PC mapping.',
  'Separate new PCs retain old WaitBoundary as origin; preservation of every old worker invariant is not claimed.',
  'No native condition variable/ref identity, hardware/platform refinement, full source correspondence or final audit.',
  'Source parser/review is not actual coqdep, elaboration, assumptions audit or recursive kernel acceptance.'
 ],
 'compiler_attempted': False, 'coqdep_attempted': False, 'kernel_attempted': False,
 'proof_acceptance': False, 'full_port_complete': False,
}
out = CLOUD / (prefix + '-source-preparation-v1.json')
save(out, record)
print(json.dumps({'plan_sha256': sha(plan_path), 'pins_sha256': sha(pins_path), 'report_sha256': sha(out), 'modules': plan['module_count'], 'edges': record['import_edges'], 'historical': len(old)}))
