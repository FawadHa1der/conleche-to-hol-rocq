#!/usr/bin/env python3
"""Prepare immutable source metadata only; never launch proof tools or locks."""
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

previous_path = CLOUD / 'worker-wait-entry-linux-dependencies-v1.json'
assert sha(previous_path) == 'd0da3aa83a3f314c24f9db633774f9e35c507756763cb20a0fc2fa19c6fcf44d'
previous = json.loads(previous_path.read_text())
assert dep.plan(previous['targets']) == previous
source_name = 'SourceParallelWorkerHeldCountContinuation'
source_path = ROOT / 'rocq' / (source_name + '.v')
assert sha(source_path) == '04a55ea5df393ed66f7dfe41279627c03a91113c0ef601479540db724fb99d95'
targets = previous['targets'] + [source_name]
plan = dep.plan(targets)
assert all(plan['modules'][name] == row for name, row in previous['modules'].items())
assert set(plan['modules']) - set(previous['modules']) == {source_name}
pins = {name: row['sha256'] for name, row in plan['modules'].items()}
checkpoint_path = ROOT / 'verification/logs/rocq-parallel-worker-claim-machine-closure-checkpoint.json'
assert sha(checkpoint_path) == 'e1dc5419c741e412f9c1c0631de22b3559946065bd3634b541bb48f346cdec7d'
historical = json.loads(checkpoint_path.read_text())['objects']
assert len(historical) == 4440
for name, row in historical.items():
    assert sha(ROOT / 'rocq' / (name + '.v')) == row['source_sha256'], name
old = set(plan['modules']) & set(historical)
assert len(old) == 1712
for name in old:
    assert pins[name] == historical[name]['source_sha256']
drafts = {name: pins[name] for name in set(plan['modules']) - old}
assert len(drafts) == 5
source = source_path.read_text()
assert source.count('Proof.') == source.count('Qed.') == 15
assert not check_rocq_tokens.forbidden_tokens(source)
assert not re.search(r'\b(?:admit|Admitted|Axiom|Axioms|Parameter|Parameters|Abort)\b', dep.uncomment(source))
prefix = 'worker-held-count-continuation'
plan_path = CLOUD / (prefix + '-linux-dependencies-v1.json')
pins_path = CLOUD / (prefix + '-linux-source-pins-v1.json')
save(plan_path, plan)
save(pins_path, pins)
report = {
    'schema': 1, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'frozen_source_only_pending_independent_review_and_compilation',
    'source': str(source_path.relative_to(ROOT)), 'source_sha256': sha(source_path),
    'source_lines': len(source.splitlines()), 'proof_qed_pairs': 15,
    'combined_targets': targets, 'source_only_modules': drafts,
    'module_count': plan['module_count'],
    'import_edges': sum(len(row['imports']) for row in plan['modules'].values()),
    'dependency_plan_sha256': sha(plan_path), 'source_pins_sha256': sha(pins_path),
    'previous_plan_sha256': sha(previous_path), 'previous_plan_rows_unchanged': len(previous['modules']),
    'historical_main_sources_rehashed_unchanged': len(historical), 'historical_prerequisite_source_matches': len(old),
    'historical_checkpoint_sha256': sha(checkpoint_path),
    'source_dependency_helper_sha256': sha(CLOUD / 'rocq_dependencies.py'),
    'preparation_script_sha256': sha(__file__),
    'upstream_standalone_commit': 'e3fd221f1e43826653e210ff725fb2cc3e0d93f0',
    'upstream_line': 562,
    'scope': 'Additive same-runtime lift of exact held-count phases after constructed ordered false-stop branch. Every read step projects to accepted queue and caller primitives, retains outer fields, and ends with both retained false stop and actual count replies.',
    'constructive_bounds': {'count_microsteps_at_most': 9, 'ordered_entry_and_count_at_most': 19},
    'limitations': [
        'Conditional on actual successful mutex acquisition; no eventual acquisition or fairness.',
        'Count completion is finite-schedule existence, not arbitrary interleaving or termination under all schedules.',
        'Old WaitBoundary is a source origin marker; new Reading PCs are separate and do not establish all old worker invariants.',
        'Foreign physical stop/count ticks remain unmapped to foreign outer task PCs.',
        'No zero/nonzero decision, condition wait, wake/reacquire, unlock, recursive StopBegin or StopWait safety projection.',
        'No native reference identity, hardware execution or final port correspondence.',
        'No actual coqdep reconciliation, elaboration, assumptions audit or recursive kernel acceptance.'
    ],
    'compiler_attempted': False, 'coqdep_attempted': False, 'kernel_attempted': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
report_path = CLOUD / (prefix + '-source-preparation-v1.json')
save(report_path, report)
print(json.dumps({'source_sha256': sha(source_path), 'plan_sha256': sha(plan_path), 'pins_sha256': sha(pins_path), 'report_sha256': sha(report_path), 'modules': plan['module_count'], 'edges': report['import_edges']}))
