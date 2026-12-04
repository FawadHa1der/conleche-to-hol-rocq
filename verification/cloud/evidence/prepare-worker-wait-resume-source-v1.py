#!/usr/bin/env python3
"""Freeze additive wait-resume source and complete maps; no proof execution."""
import sys
sys.dont_write_bytecode = True
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[3]
C = ROOT / 'verification/cloud'
E = C / 'evidence/worker-wait-resume-source-v1'
def forbidden(*args, **kwargs):
    raise RuntimeError('no process or lock in source preparation')
subprocess.Popen = forbidden
os.system = forbidden
fcntl.flock = forbidden
def sha(p):
    with Path(p).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()
def need(ok, why):
    if not ok:
        raise RuntimeError(why)
def save(path, raw):
    with path.open('xb') as f:
        f.write(raw);f.flush();os.fsync(f.fileno())
    path.chmod(0o444)
def write(path, value):
    save(path, (json.dumps(value, indent=2, sort_keys=True)+'\n').encode())

oldmap = C / 'worker-count-decision-linux-dependencies-v2.json'
oldpins = C / 'worker-count-decision-linux-source-pins-v2.json'
target = ROOT / 'rocq/SourceParallelWorkerWaitResumePhases.v'
scope = C / 'WORKER_WAIT_RESUME_SCOPE_V1.md'
upstream = Path('/workspace/upstream-con-leche/ConLeche/Driver/ParInstall.lean')
frozen = {
    oldmap: 'd0c8604262c3186588dfef9c214d0a5d804f348a79125913946eefe08626c34e',
    oldpins: '8513d8170762a58751251b1597623e7d258827b933ef26830254f28deeefabc4',
    target: 'b0f7f076f6b34fbc75025e2b368a61788552685e8aaebed309cd570daeb8e6bd',
    scope: 'c31a538ab5f4c07dc3e180efd63f5befd1d5542a53a33d3c7e2f0798f5e04a6d',
    upstream: '81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787',
    C / 'rocq_dependencies.py': 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
}
for p, h in frozen.items():
    need(sha(p) == h, 'input changed: '+str(p))
sys.path.insert(0, str(C))
import rocq_dependencies as deps
old = json.loads(oldmap.read_bytes())
plan = deps.plan(old['targets'] + ['SourceParallelWorkerWaitResumePhases'])
need(len(old['modules']) == 1722 and plan['module_count'] == 1723, 'closure count differs')
need(set(plan['modules']) - set(old['modules']) == {'SourceParallelWorkerWaitResumePhases'}, 'unexpected additional dependency')
need(all(plan['modules'][n] == r for n, r in old['modules'].items()), 'active1722 row changed')
pins = {n: r['sha256'] for n, r in plan['modules'].items()}
need(all(pins[n] == h for n, h in json.loads(oldpins.read_bytes()).items()), 'old pin changed')
for n, row in plan['modules'].items():
    need(sha(ROOT / row['path']) == row['sha256'], 'source mismatch: '+n)
source = target.read_text()
need(source.count('Proof.') == source.count('Qed.') == 16, 'proof terminators differ')
need(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?|Abort)\b', source), 'unsafe declaration')
E.mkdir(exist_ok=False)
for p in [target, scope, oldmap, oldpins]:
    save(E / p.name, p.read_bytes())
save(E / 'standalone-ParInstall.lean', upstream.read_bytes())
planpath = C / 'worker-wait-resume-linux-dependencies-v1.json'
pinpath = C / 'worker-wait-resume-linux-source-pins-v1.json'
write(planpath, plan)
write(pinpath, pins)
report = {
    'schema': 'main_worker_wait_resume_source_preparation_v1',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'uncompiled_additive_candidate_frozen_pending_independent_source_review',
    'producer_script_sha256': sha(__file__),
    'source_sha256': sha(target), 'scope_sha256': sha(scope),
    'dependency_plan_sha256': sha(planpath), 'source_pins_sha256': sha(pinpath),
    'source_only_dependency_parser_sha256': sha(C / 'rocq_dependencies.py'),
    'upstream_commit_from_lock_and_separate_readonly_git_check': 'e3fd221f1e43826653e210ff725fb2cc3e0d93f0',
    'upstream_parinstall_sha256': sha(upstream), 'upstream_lines': [561, 565],
    'targets': plan['targets'], 'source_modules': 1723,
    'imports_edges': sum(len(r['imports']) for r in plan['modules'].values()),
    'all1722_active_source_rows_and_complete_pins_unchanged': True,
    'additional_sources': ['SourceParallelWorkerWaitResumePhases'],
    'proof_qed_pairs': 16,
    'source_review_summary': [
        'Uses exact existing scheduler mutex and caller operations in the same combined W.State.',
        'Zero decision sleeping resources are derived from existing Resources/next0, with actual retained stop/count proofs for zero_decision_step.',
        'Notification is explicit; successful actual M.acquire is required. It derives transaction absence and concrete post-wait unlock.',
        'Every represented step maps to the literal NextReadyControl trace and existing ambient/common caller semantics.',
        'Separate new PCs leave old WorkerPC/WaitBoundary unchanged. StopAgain is a boundary only; notification outer placement, native identity and fairness remain open.'],
    'compiler_or_coqdep_or_kernel_executed': False,
    'proof_lock_acquired': False, 'proof_acceptance': False, 'full_port_complete': False,
    'pending': ['independent source/statement review', 'root-reviewed real compilation and recursive kernel audit',
                'outer foreign notification/scheduling correspondence', 'recursive stop-read and full nextReady completion'],
    'inputs_sha256': {str(p): h for p, h in frozen.items()},
}
for p, h in frozen.items():
    need(sha(p) == h, 'input changed during preparation: '+str(p))
write(E / 'source-preparation.json', report)
write(E / 'manifest.json', {'schema': 'worker_wait_resume_source_freeze_v1',
    'files_sha256': {str(p.relative_to(ROOT)): sha(p) for p in [target, scope, planpath, pinpath, Path(__file__), *E.iterdir()]},
    'proof_acceptance': False, 'full_port_complete': False})
print(json.dumps({'source_sha256': sha(target), 'plan_sha256': sha(planpath), 'pins_sha256': sha(pinpath),
    'preparation_sha256': sha(E / 'source-preparation.json'), 'manifest_sha256': sha(E / 'manifest.json')}))
