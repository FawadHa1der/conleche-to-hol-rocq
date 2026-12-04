#!/usr/bin/env python3
"""Freeze the small refined foundation; never execute proof tools or locks."""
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
E = C / 'evidence/worker-refined-foundation-source-v1'
def forbidden(*args, **kwargs):
    raise RuntimeError('no process or proof lock permitted')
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

targets = {'SourceParallelHeldEntryRuntime': ('7548a7f8c81a237223d95d8831b4c363718b7b0a3efb03ee588d386743e398f3', 11),
    'SourceParallelWorkerRefinedFoundation': ('d757ca16717ccbc3231bbf42156f20ed39eee84f15049c4187141201e8993828', 26)}
oldmap = C / 'worker-recurrent-stop-linux-dependencies-v1.json'
oldpins = C / 'worker-recurrent-stop-linux-source-pins-v1.json'
scope = C / 'WORKER_REFINED_FOUNDATION_SCOPE_V1.md'
upstream = Path('/workspace/upstream-con-leche/ConLeche/Driver/ParInstall.lean')
frozen = {ROOT / ('rocq/'+name+'.v'): row[0] for name, row in targets.items()}
frozen.update({
    oldmap: '7a06b76986ba73c5649c170e8fc4dc0d8b5549a463fbcd59b609339fd78fa100',
    oldpins: '080bc47598e1c8fb27a7664fd4f456f7f79d4896815a53f2eaaa8e68986c5277',
    C / 'worker-count-decision-linux-dependencies-v2.json': 'd0c8604262c3186588dfef9c214d0a5d804f348a79125913946eefe08626c34e',
    C / 'worker-count-decision-linux-source-pins-v2.json': '8513d8170762a58751251b1597623e7d258827b933ef26830254f28deeefabc4',
    C / 'worker-wait-resume-linux-dependencies-v1.json': 'e735f8b404aa7b515c23def4855d09ef25d4e2ee63cca1483f4a85832f26e3e2',
    C / 'worker-wait-resume-linux-source-pins-v1.json': '27e1363fbb57f013bec8b808288c4f07669b530072004be0c416aa6e4a85e0ed',
    C / 'name-physical-reflag-linux-dependencies-v1.json': '5478c9e4ee053625b71e2ca53aaf8c35e3abe597cc05b07625f671c9a485ce78',
    C / 'name-physical-reflag-linux-source-pins-v1.json': '33f4cd56ae3b5cccc179ef02eb81475cff35b022c729ec593716c8e669d35668',
    C / 'WORKER_REFINED_MACHINE_DESIGN_V1.md': '4c84d86025eb0a66cab32424ae104dd52cfa6c70e5b24ca36667a19e624adf6d',
    C / 'WORKER_REFINED_MACHINE_DESIGN_V2.md': '1032bd764527b93a3f18fbd5f749b8ff8869ca72489da80a9aa0c8036a36bbf0',
    C / 'WORKER_HELD_ENTRY_PHYSICAL_SCOPE_AUDIT_V1.md': 'f1876a76e7137c116dde1d354b784819eeb96d9ddc7fad27a9f0440f80d5da03',
    C / 'worker-held-entry-physical-scope-audit-v1.json': 'b8176052d1a3850e5f1a11df3a35ef5c5e07e6942d34a651522b884fb6e86ced',
    C / 'rocq_dependencies.py': 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
    upstream: '81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787',
})
frozen[scope] = sha(scope)
for path, digest in frozen.items():
    need(sha(path) == digest, 'frozen input changed: '+str(path))
sys.path.insert(0, str(C));sys.path.insert(0, str(ROOT / 'verification'))
import rocq_dependencies as deps
import check_rocq_tokens as scanner
old = json.loads(oldmap.read_bytes())
plan = deps.plan(old['targets']+list(targets))
need(plan['module_count'] == 1726 and len(old['modules']) == 1724, 'closure count differs')
need(set(plan['modules'])-set(old['modules']) == set(targets), 'unexpected new dependency')
need(all(plan['modules'][name] == row for name, row in old['modules'].items()), 'old1724 row changed')
pins = {name: row['sha256'] for name, row in plan['modules'].items()}
need(all(pins[name] == digest for name, digest in json.loads(oldpins.read_bytes()).items()), 'old pin changed')
sources = {}
for item in [plan, json.loads((C / 'name-physical-reflag-linux-dependencies-v1.json').read_bytes())]:
    for name, row in item['modules'].items():
        path = ROOT / row['path']
        need(sha(path) == row['sha256'], 'current source changed: '+name)
        sources[str(path)] = row['sha256']
headers = {}
for name, (_, count) in targets.items():
    source = (ROOT / ('rocq/'+name+'.v')).read_text()
    need(source.count('Proof.') == source.count('Qed.') == count, 'proof count differs: '+name)
    need(not scanner.forbidden_tokens(source), 'lexical gate failed: '+name)
    need(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?|Abort)\b', source), 'unexpected proof command')
    rows = {}
    for match in re.finditer(r'(?m)^(?:Lemma|Theorem)\s+(\w+)\b[\s\S]*?(?=\nProof\.)', source):
        rows[match.group(1)] = {'line': source[:match.start()].count('\n')+1,
            'statement': match.group(), 'statement_sha256': hashlib.sha256(match.group().encode()).hexdigest()}
    need(len(rows) == count, 'statement extraction differs: '+name)
    headers[name] = rows
E.mkdir(exist_ok=False)
for path in [*[ROOT / ('rocq/'+name+'.v') for name in targets], scope, oldmap, oldpins]:
    save(E / path.name, path.read_bytes())
save(E / 'standalone-ParInstall.lean', upstream.read_bytes())
planpath = C / 'worker-refined-foundation-linux-dependencies-v1.json'
pinpath = C / 'worker-refined-foundation-linux-source-pins-v1.json'
write(planpath, plan);write(pinpath, pins)
write(E / 'statement-anchors.json', headers)
write(E / 'preserved-inputs-sha256.json', {str(path): digest for path, digest in frozen.items()})
write(E / 'current-source-sha256.json', sources)
report = {'schema': 'worker_refined_foundation_source_preparation_v1',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'source_foundation_only_uncompiled_pending_independent_review',
    'script_sha256': sha(__file__), 'source_sha256': {name: row[0] for name, row in targets.items()},
    'proof_qed_pairs': {name: row[1] for name, row in targets.items()},
    'refined_step_constructors': 16, 'scope_sha256': sha(scope),
    'plan_sha256': sha(planpath), 'source_pins_sha256': sha(pinpath),
    'statement_anchors_sha256': sha(E / 'statement-anchors.json'),
    'source_modules': 1726, 'import_edges': sum(len(row['imports']) for row in plan['modules'].values()),
    'all_prior1722_1723_1724_and628_sources_unchanged': True,
    'design_versions_and_scope_audit_unchanged': True,
    'upstream_commit': 'e3fd221f1e43826653e210ff725fb2cc3e0d93f0',
    'upstream_parinstall_sha256': sha(upstream), 'upstream_lines': [552, 553, 561, 562, 563, 564, 565],
    'projection_target': 'new explicit SourceParallelHeldEntryRuntime.Trace; never old W.Runs or whole C.Trace',
    'global_all_actor_invariant_proved': False, 'global_mixed_step_preservation_proved': False,
    'old_entry_to_C_Step_gap_closed': False, 'notification_providers_implemented': False,
    'full_literal_loop_implemented': False, 'legacy_prefix_execution_embedding_proved': False,
    'lexical_preflight_passed': True, 'proof_tools_executed': False, 'proof_lock_acquired': False,
    'active_Main_evidence_accessed': False, 'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
    'pending': ['independent source review', 'ordinary compilation and recursive kernel audit',
        'full all-actor invariant and mixed-step preservation', 'freshness and foreign-holder scheduling',
        'source-authorized notification and all affected waiter controls', 'legacy/main/install/cursor/pop integration']}
for path, digest in frozen.items():
    need(sha(path) == digest, 'input changed during freeze: '+str(path))
for path, digest in sources.items():
    need(sha(path) == digest, 'source changed during freeze: '+path)
write(E / 'source-preparation.json', report)
write(E / 'manifest.json', {'schema': 'worker_refined_foundation_source_freeze_v1',
    'files_sha256': {str(path.relative_to(ROOT)): sha(path) for path in [*[ROOT / ('rocq/'+name+'.v') for name in targets], scope, planpath, pinpath, Path(__file__), *E.iterdir()]},
    'proof_acceptance': False, 'full_port_complete': False})
print(json.dumps({'plan_sha256': sha(planpath), 'pins_sha256': sha(pinpath),
    'preparation_sha256': sha(E / 'source-preparation.json'), 'manifest_sha256': sha(E / 'manifest.json')}))
