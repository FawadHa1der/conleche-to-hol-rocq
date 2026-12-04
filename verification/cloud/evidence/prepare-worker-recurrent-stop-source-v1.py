#!/usr/bin/env python3
"""Freeze the additive recurrent-stop source and complete maps; no proof jobs."""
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
E = C / 'evidence/worker-recurrent-stop-source-v1'
def forbidden(*args, **kwargs):
    raise RuntimeError('processes and proof locks forbidden during source preparation')
subprocess.Popen = forbidden
os.system = forbidden
fcntl.flock = forbidden
def sha(path):
    with Path(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()
def need(ok, message):
    if not ok:
        raise RuntimeError(message)
def save(path, raw):
    with path.open('xb') as handle:
        handle.write(raw);handle.flush();os.fsync(handle.fileno())
    path.chmod(0o444)
def write(path, value):
    save(path, (json.dumps(value, indent=2, sort_keys=True)+'\n').encode())

target = ROOT / 'rocq/SourceParallelWorkerRecurrentStopPhases.v'
oldmap = C / 'worker-wait-resume-linux-dependencies-v1.json'
oldpins = C / 'worker-wait-resume-linux-source-pins-v1.json'
scope = C / 'WORKER_RECURRENT_STOP_SCOPE_V1.md'
upstream = Path('/workspace/upstream-con-leche/ConLeche/Driver/ParInstall.lean')
frozen = {
    target: '4decc0315445ed1a390481c9eb6fca751670941ccd18695c61d564934e7de2bd',
    oldmap: 'e735f8b404aa7b515c23def4855d09ef25d4e2ee63cca1483f4a85832f26e3e2',
    oldpins: '27e1363fbb57f013bec8b808288c4f07669b530072004be0c416aa6e4a85e0ed',
    C / 'worker-count-decision-linux-dependencies-v2.json': 'd0c8604262c3186588dfef9c214d0a5d804f348a79125913946eefe08626c34e',
    C / 'worker-count-decision-linux-source-pins-v2.json': '8513d8170762a58751251b1597623e7d258827b933ef26830254f28deeefabc4',
    C / 'name-physical-reflag-linux-dependencies-v1.json': '5478c9e4ee053625b71e2ca53aaf8c35e3abe597cc05b07625f671c9a485ce78',
    C / 'name-physical-reflag-linux-source-pins-v1.json': '33f4cd56ae3b5cccc179ef02eb81475cff35b022c729ec593716c8e669d35668',
    C / 'name-physical-reflag-launch-candidate-v1.json': '2ccdfedfae21803113e5e1efe9abfd60a8a85709d815b3f3d84ef3f5c5188b96',
    upstream: '81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787',
    C / 'rocq_dependencies.py': 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
}
frozen[scope] = sha(scope)
for path, digest in frozen.items():
    need(sha(path) == digest, 'frozen input changed: '+str(path))
sys.path.insert(0, str(C))
sys.path.insert(0, str(ROOT / 'verification'))
import rocq_dependencies as deps
import check_rocq_tokens as scanner
old = json.loads(oldmap.read_bytes())
plan = deps.plan(old['targets'] + ['SourceParallelWorkerRecurrentStopPhases'])
need(len(old['modules']) == 1723 and plan['module_count'] == 1724, 'closure count differs')
need(set(plan['modules']) - set(old['modules']) == {'SourceParallelWorkerRecurrentStopPhases'}, 'unexpected additional dependency')
need(all(plan['modules'][name] == row for name, row in old['modules'].items()), 'prior1723 source/import row changed')
pins = {name: row['sha256'] for name, row in plan['modules'].items()}
need(all(pins[name] == digest for name, digest in json.loads(oldpins.read_bytes()).items()), 'old source pin changed')
sources = {}
for path in [oldmap, C / 'worker-count-decision-linux-dependencies-v2.json', C / 'name-physical-reflag-linux-dependencies-v1.json']:
    for name, row in json.loads(path.read_bytes())['modules'].items():
        source = ROOT / row['path']
        need(sha(source) == row['sha256'], 'preserved source differs: '+name)
        sources[str(source)] = row['sha256']
for name, row in plan['modules'].items():
    source = ROOT / row['path']
    need(sha(source) == row['sha256'], 'current source differs: '+name)
    sources[str(source)] = row['sha256']
source = target.read_text()
need(source.count('Proof.') == source.count('Qed.') == 17, 'proof terminator count differs')
need(not scanner.forbidden_tokens(source), 'lexical proof gate failed')
need(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?|Abort)\b', source), 'unexpected proof command')
headers = {}
for match in re.finditer(r'(?m)^(?:Lemma|Theorem)\s+(\w+)\b[\s\S]*?(?=\nProof\.)', source):
    headers[match.group(1)] = {'statement_sha256': hashlib.sha256(match.group().encode()).hexdigest(),
        'line': source[:match.start()].count('\n')+1, 'statement': match.group()}
need(len(headers) == 17, 'statement extraction differs')
E.mkdir(exist_ok=False)
for path in [target, scope, oldmap, oldpins]:
    save(E / path.name, path.read_bytes())
save(E / 'standalone-ParInstall.lean', upstream.read_bytes())
planpath = C / 'worker-recurrent-stop-linux-dependencies-v1.json'
pinpath = C / 'worker-recurrent-stop-linux-source-pins-v1.json'
write(planpath, plan)
write(pinpath, pins)
write(E / 'statement-anchors.json', headers)
write(E / 'preserved-inputs-sha256.json', {str(path): digest for path, digest in frozen.items()})
write(E / 'current-source-sha256.json', sources)
report = {
    'schema': 'main_worker_recurrent_stop_source_preparation_v1',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'uncompiled_additive_candidate_frozen_pending_independent_source_review',
    'producer_script_sha256': sha(__file__), 'source_sha256': sha(target), 'scope_sha256': sha(scope),
    'dependency_plan_sha256': sha(planpath), 'source_pins_sha256': sha(pinpath),
    'statement_anchors_sha256': sha(E / 'statement-anchors.json'),
    'upstream_commit': 'e3fd221f1e43826653e210ff725fb2cc3e0d93f0',
    'upstream_parinstall_sha256': sha(upstream), 'upstream_lines': [552, 553, 564, 565],
    'targets': plan['targets'], 'source_modules': 1724,
    'import_edges': sum(len(row['imports']) for row in plan['modules'].values()),
    'all1722_active_and1723_queued_and628_sources_unchanged': True,
    'additional_sources': ['SourceParallelWorkerRecurrentStopPhases'], 'proof_qed_pairs': 17,
    'lexical_preflight_passed': True,
    'scope': ['Same W.State; only StopAgain embeds in fresh overlay StopBegin.',
        'Actual fresh Get and bounded ticks plus new retained reply; at most seven new overlay steps.',
        'Invocation and ticks erase in NC projection; branch emits exactly ReadStop answer.',
        'Actual caller/reference trace; old worker PC retained with no W.Step recurrence assertion.',
        'Prior actual Get + H.trace and concrete count/decision/resume frames derive protocol resources.',
        'Initialized specialization constructs earlier ordered stop/count paths; actual wait-resume trace remains explicit.',
        'No reply/current-state equality, foreign outer-PC authorization, pop completion, fairness or native claim.'],
    'compiler_or_coqdep_or_kernel_executed': False, 'proof_lock_acquired': False,
    'active_Main_evidence_accessed': False, 'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
    'pending': ['independent source/statement review', 'root-reviewed compilation and recursive kernel audit',
        'actual outer worker-control realization', 'subsequent pop and full nextReady completion'],
}
for path, digest in frozen.items():
    need(sha(path) == digest, 'frozen input changed during preparation: '+str(path))
for path, digest in sources.items():
    need(sha(path) == digest, 'source changed during preparation: '+path)
write(E / 'source-preparation.json', report)
write(E / 'manifest.json', {'schema': 'worker_recurrent_stop_source_freeze_v1',
    'files_sha256': {str(path.relative_to(ROOT)): sha(path) for path in [target, scope, planpath, pinpath, Path(__file__), *E.iterdir()]},
    'proof_acceptance': False, 'full_port_complete': False})
print(json.dumps({'source_sha256': sha(target), 'plan_sha256': sha(planpath), 'pins_sha256': sha(pinpath),
    'preparation_sha256': sha(E / 'source-preparation.json'), 'manifest_sha256': sha(E / 'manifest.json')}))
