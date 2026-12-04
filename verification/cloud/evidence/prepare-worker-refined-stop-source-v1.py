#!/usr/bin/env python3
"""Freeze the stop-reference invariant slice; no subprocesses or locks."""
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
E = C / 'evidence/worker-refined-stop-source-v1'
def forbidden(*args, **kwargs):
    raise RuntimeError('source-only preparation forbids processes and locks')
subprocess.Popen = forbidden
os.system = forbidden
fcntl.flock = forbidden
def sha(path):
    with Path(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()
def need(ok, why):
    if not ok:
        raise RuntimeError(why)
def save(path, raw):
    with path.open('xb') as handle:
        handle.write(raw);handle.flush();os.fsync(handle.fileno())
    path.chmod(0o444)
def write(path, value):
    save(path, (json.dumps(value, indent=2, sort_keys=True)+'\n').encode())
target = ROOT / 'rocq/SourceParallelRefinedStopInvariant.v'
oldmap = C / 'worker-refined-foundation-linux-dependencies-v1.json'
oldpins = C / 'worker-refined-foundation-linux-source-pins-v1.json'
scope = C / 'WORKER_REFINED_STOP_INVARIANT_SCOPE_V1.md'
upstream = Path('/workspace/upstream-con-leche/ConLeche/Driver/ParInstall.lean')
frozen = {
 target: 'fce43e41f24d35f10cf3efb581514a66fc18736d27ad70be7840f26836c3106e',
 oldmap: '87aab7df7124cc9f43dbe29e44aebf34bec7c5e9655a11011b746981c84f6dfb',
 oldpins: 'b2bd7b868d03cbd9be3c3c15aac427380a9f95769cbbda0d81532305f5b4759a',
 ROOT / 'rocq/SourceParallelHeldEntryRuntime.v': '7548a7f8c81a237223d95d8831b4c363718b7b0a3efb03ee588d386743e398f3',
 ROOT / 'rocq/SourceParallelWorkerRefinedFoundation.v': 'd757ca16717ccbc3231bbf42156f20ed39eee84f15049c4187141201e8993828',
 C / 'name-physical-reflag-linux-dependencies-v1.json': '5478c9e4ee053625b71e2ca53aaf8c35e3abe597cc05b07625f671c9a485ce78',
 C / 'name-physical-reflag-linux-source-pins-v1.json': '33f4cd56ae3b5cccc179ef02eb81475cff35b022c729ec593716c8e669d35668',
 C / 'WORKER_REFINED_MACHINE_DESIGN_V2.md': '1032bd764527b93a3f18fbd5f749b8ff8869ca72489da80a9aa0c8036a36bbf0',
 C / 'worker-held-entry-physical-scope-audit-v1.json': 'b8176052d1a3850e5f1a11df3a35ef5c5e07e6942d34a651522b884fb6e86ced',
 C / 'rocq_dependencies.py': 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
 upstream: '81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787',
}
frozen[scope] = sha(scope)
for path, digest in frozen.items():
    need(sha(path) == digest, 'frozen input changed: '+str(path))
sys.path.insert(0, str(C));sys.path.insert(0, str(ROOT / 'verification'))
import rocq_dependencies as deps
import check_rocq_tokens as scanner
old = json.loads(oldmap.read_bytes())
plan = deps.plan(old['targets']+['SourceParallelRefinedStopInvariant'])
need(plan['module_count'] == 1727 and len(old['modules']) == 1726, 'closure count differs')
need(set(plan['modules'])-set(old['modules']) == {'SourceParallelRefinedStopInvariant'}, 'extra dependency')
need(all(plan['modules'][name] == row for name, row in old['modules'].items()), 'old1726 row changed')
pins = {name: row['sha256'] for name, row in plan['modules'].items()}
need(all(pins[name] == digest for name, digest in json.loads(oldpins.read_bytes()).items()), 'old pin changed')
sources = {}
for item in [plan, json.loads((C / 'name-physical-reflag-linux-dependencies-v1.json').read_bytes())]:
    for name, row in item['modules'].items():
        path = ROOT / row['path'];need(sha(path) == row['sha256'], 'current source changed: '+name)
        sources[str(path)] = row['sha256']
source = target.read_text()
need(source.count('Proof.') == source.count('Qed.') == 23, 'proof count differs')
need(not scanner.forbidden_tokens(source), 'lexical gate failed')
need(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?|Abort)\b', source), 'unexpected proof command')
headers = {}
for match in re.finditer(r'(?m)^(?:Lemma|Theorem)\s+(\w+)\b[\s\S]*?(?=\nProof\.)', source):
    headers[match.group(1)] = {'line': source[:match.start()].count('\n')+1,
        'statement': match.group(), 'statement_sha256': hashlib.sha256(match.group().encode()).hexdigest()}
need(len(headers) == 23, 'statement extraction differs')
E.mkdir(exist_ok=False)
for path in [target, scope, oldmap, oldpins]:
    save(E / path.name, path.read_bytes())
save(E / 'standalone-ParInstall.lean', upstream.read_bytes())
planpath = C / 'worker-refined-stop-linux-dependencies-v1.json'
pinpath = C / 'worker-refined-stop-linux-source-pins-v1.json'
write(planpath, plan);write(pinpath, pins)
write(E / 'statement-anchors.json', headers)
write(E / 'preserved-inputs-sha256.json', {str(path): digest for path, digest in frozen.items()})
write(E / 'current-source-sha256.json', sources)
report = {'schema':'worker_refined_stop_source_preparation_v1',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'status':'source_stop_invariant_slice_only_uncompiled_pending_independent_review',
 'script_sha256':sha(__file__), 'source_sha256':sha(target), 'scope_sha256':sha(scope),
 'plan_sha256':sha(planpath), 'source_pins_sha256':sha(pinpath),
 'statement_anchors_sha256':sha(E / 'statement-anchors.json'), 'proof_qed_pairs':23,
 'source_modules':1727, 'import_edges':sum(len(row['imports']) for row in plan['modules'].values()),
 'checked_refined_rule_cases':16, 'checked_old_rule_cases':24,
 'all_prior1726_rows_and628_sources_unchanged':True,
 'source_claims':['Exact pending Get fit versus other-actor availability.',
    'Preservation over all sixteen frozen refined rules.',
    'Old Get pending-fit from actual twenty-four old constructors plus existing availability initialization.',
    'Actual stop-reference history and Good derived from initialized old history.'],
 'upstream_commit':'e3fd221f1e43826653e210ff725fb2cc3e0d93f0',
 'upstream_parinstall_sha256':sha(upstream), 'upstream_lines':[552,562,565],
 'full_all_actor_resource_invariant_proved':False, 'queue_count_notifier_global_closure_proved':False,
 'old_entry_to_C_Step_gap_closed':False, 'full_worker_recurrence_proved':False,
 'lexical_preflight_passed':True, 'proof_tools_executed':False, 'proof_lock_acquired':False,
 'active_Main_evidence_accessed':False, 'ready':False, 'proof_acceptance':False, 'full_port_complete':False}
for path, digest in frozen.items():
    need(sha(path) == digest, 'input changed during freeze: '+str(path))
for path, digest in sources.items():
    need(sha(path) == digest, 'source changed during freeze: '+path)
write(E / 'source-preparation.json', report)
write(E / 'manifest.json', {'schema':'worker_refined_stop_source_freeze_v1',
 'files_sha256':{str(path.relative_to(ROOT)):sha(path) for path in [target,scope,planpath,pinpath,Path(__file__),*E.iterdir()]},
 'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'plan_sha256':sha(planpath),'pins_sha256':sha(pinpath),
 'preparation_sha256':sha(E / 'source-preparation.json'),'manifest_sha256':sha(E / 'manifest.json')}))
