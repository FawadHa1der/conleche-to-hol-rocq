#!/usr/bin/env python3
"""Freeze source metadata only. Never invoke proof tools or acquire their lock."""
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

def save(path, value):
    with path.open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write('\n')

targets = ['SourceParallelWorkerStopAvailability', 'SourceParallelWorkerQueueMutexAvailability',
           'SourceSchedulerQueueActorHeldReadPhases', 'SourceParallelWorkerWaitEntryPhases']
frozen = dict(zip(targets, [
    '484c1340ebb6fd1d82b784ed52c9390412b71e0ce6b08349e988321beb7db3cb',
    'fb07e024922de49bbb5a14d7a76cb87bb44902ebb277e2e37d4b7b05915a53e4',
    'a29f248cf38160b0f02708430e76fe36fe33ab62e56818168e4d895eced24f64',
    'b3c3329f48366e8b05fa3d770cdf342abb458b5708248e57c3491900553a61e9']))
for name, expected in frozen.items():
    assert sha(ROOT / 'rocq' / (name + '.v')) == expected, name
checkpoint_path = ROOT / 'verification/logs/rocq-parallel-worker-claim-machine-closure-checkpoint.json'
assert sha(checkpoint_path) == 'e1dc5419c741e412f9c1c0631de22b3559946065bd3634b541bb48f346cdec7d'
checkpoint = json.loads(checkpoint_path.read_text())
for name, row in checkpoint['objects'].items():
    assert sha(ROOT / 'rocq' / (name + '.v')) == row['source_sha256'], name
assert len(checkpoint['objects']) == 4440
plan = dep.plan(targets)
source_pins = {name: row['sha256'] for name, row in plan['modules'].items()}
old = {name for name in plan['modules'] if name in checkpoint['objects']}
assert len(old) == 1712
assert {name: source_pins[name] for name in set(plan['modules']) - old} == frozen
for name in old:
    assert source_pins[name] == checkpoint['objects'][name]['source_sha256']
source_path = ROOT / 'rocq/SourceParallelWorkerWaitEntryPhases.v'
source = source_path.read_text()
assert not check_rocq_tokens.forbidden_tokens(source)
assert not re.search(r'\b(?:admit|Admitted|Axiom|Axioms|Parameter|Parameters|Abort)\b', dep.uncomment(source))
assert source.count('Proof.') == source.count('Qed.') == 20
upstream = ROOT.parent / 'upstream-con-leche/ConLeche/Driver/ParInstall.lean'
assert sha(upstream) == '81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787'
assert upstream.read_text().splitlines()[560].strip() == 'sc.lock.lock'
assert upstream.read_text().splitlines()[561].strip() == 'if !(← sc.stop.get) && (← sc.deferredN.get) == 0 then'
plan_path = CLOUD / 'worker-wait-entry-linux-dependencies-v1.json'
pins_path = CLOUD / 'worker-wait-entry-linux-source-pins-v1.json'
save(plan_path, plan)
save(pins_path, source_pins)
record = {
    'schema': 1, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'frozen_source_only_pending_independent_review_and_compilation',
    'proof_acceptance': False, 'full_port_complete': False,
    'compiler_attempted': False, 'coqdep_attempted': False, 'kernel_attempted': False,
    'source': str(source_path.relative_to(ROOT)), 'source_sha256': sha(source_path),
    'source_lines': len(source.splitlines()), 'proof_qed_pairs': 20,
    'combined_targets': targets, 'source_only_modules': frozen,
    'dependency_plan_sha256': sha(plan_path), 'source_pins_sha256': sha(pins_path),
    'module_count': plan['module_count'],
    'import_edges': sum(len(row['imports']) for row in plan['modules'].values()),
    'historical_prerequisite_sources_checked': len(old),
    'historical_main_sources_rehashed_unchanged': len(checkpoint['objects']),
    'historical_checkpoint_sha256': sha(checkpoint_path),
    'source_dependency_helper_sha256': sha(CLOUD / 'rocq_dependencies.py'),
    'source_preparation_script_sha256': sha(__file__),
    'upstream_standalone_commit': 'e3fd221f1e43826653e210ff725fb2cc3e0d93f0',
    'upstream_source_sha256': sha(upstream), 'upstream_lines': [561, 562],
    'scope': 'Separate ordered outer phases embed old prefixes and use the same combined scheduler/mutex/count/stop fields. Actual mutex acquisition derives Locked resources; the second stop Get is constructed from invocation and ticks, and only its retained false reply selects the exact held-count entry.',
    'constructive_bound': {'enter': 1, 'request': 1, 'acquire': 1, 'stop_invoke': 1, 'stop_ticks_at_most': 5, 'retained_reply_branch': 1, 'total_at_most': 10},
    'limitations': [
        'Actual mutex acquisition is conditional on enabled primitive success; no eventual acquisition or fairness.',
        'Physical foreign stop ticks are not yet mapped to foreign outer worker PCs.',
        'The old WaitBoundary is retained as an origin marker; new phases are separate and do not establish preservation of every old worker invariant.',
        'No arbitrary foreign queue/mutex/record/cursor/counter interleavings in the new continuation.',
        'Stops at count entry or unlock entry; no count completion, condition wait, wake/reacquire, unlock, recursive StopBegin, StopWait safety projection, native identity or final audit.',
        'Parser closure/source review is not coqdep reconciliation, elaboration or kernel acceptance.'
    ]
}
output = CLOUD / 'worker-wait-entry-source-preparation-v1.json'
save(output, record)
print(json.dumps({'source_sha256': sha(source_path), 'plan_sha256': sha(plan_path), 'pins_sha256': sha(pins_path), 'report_sha256': sha(output), 'modules': plan['module_count'], 'edges': record['import_edges']}))
