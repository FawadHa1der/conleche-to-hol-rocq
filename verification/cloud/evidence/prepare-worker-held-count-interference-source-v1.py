#!/usr/bin/env python3
"""Freeze additive local interference source; no proof processes or locks."""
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
E = C / 'evidence/worker-held-count-interference-source-v1'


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


def approved_path(path):
    resolved = Path(path).resolve(strict=True)
    need(any(resolved.is_relative_to(root) for root in (
        ROOT, Path('/workspace/.proof-native/linux-generated'),
        Path('/workspace/upstream-con-leche'),
    )), 'outside source-only roots: '+str(path))


def save(path, raw):
    with path.open('xb') as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())
    path.chmod(0o444)


def write(path, value):
    save(path, (json.dumps(value, indent=2, sort_keys=True)+'\n').encode())


target = ROOT / 'rocq/SourceSchedulerQueueActorHeldReadInterference.v'
oldmap = C / 'worker-refined-stop-linux-dependencies-v1.json'
oldpins = C / 'worker-refined-stop-linux-source-pins-v1.json'
scope = C / 'WORKER_HELD_COUNT_INTERFERENCE_SCOPE_V1.md'
upstream = Path('/workspace/upstream-con-leche/ConLeche/Driver/ParInstall.lean')
frozen = {
    target: 'a068a4c21202d8e3c57505fe536434457185900f1e7f28a98d7b4a9ed5976948',
    oldmap: '192adffdf31fca1db7b49a4313a69bca6fbefdfbf60d9a2e7a0dde139823ac77',
    oldpins: '35720559f7f933a0e9f31e23eda08b4047b82f0997b33326722fdf50e8963117',
    C / 'WORKER_REFINED_QUEUE_COUNT_DESIGN_V2.md': '9bf0cce596beb75809fb8a406c918f0f9dbd1882dca8bfb3c29718bf9f02b89f',
    C / 'worker-refined-queue-count-design-v2.json': '73a600ed2f8d2397d4728db09fc85a3bd0352f015f09586e18e6c4f558295bd6',
    C / 'worker-refined-queue-count-independent-design-review-v2.json': '57d271b01a0b28076b486f2f0d925acde09c4423b531c2f3709ef437c2734283',
    C / 'worker-refined-queue-count-root-design-review-v2.json': '447363d62187fb6f6016bf0191cd0802f510451557cd767ee7ecf57fb1e12d27',
    C / 'evidence/worker-refined-queue-count-design-v2/manifest.json': 'cc026c5bbd738287bbb8da6619bb088b73b095f33316318b429c5219cfee69df',
    C / 'rocq_dependencies.py': 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
    upstream: '81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787',
}
frozen[scope] = sha(scope)
for path, digest in frozen.items():
    approved_path(path)
    need(sha(path) == digest, 'frozen input changed: '+str(path))

preserved = {str(path): digest for path, digest in frozen.items()}
for name, digest in json.loads((C / 'evidence/worker-refined-queue-count-design-v2/preserved-inputs-sha256.json').read_bytes()).items():
    approved_path(name)
    need(sha(name) == digest, 'prior source or map changed: '+name)
    need(name not in preserved or preserved[name] == digest, 'conflicting old pin: '+name)
    preserved[name] = digest
for name, digest in json.loads((C / 'evidence/worker-refined-queue-count-design-v2/manifest.json').read_bytes())['files_sha256'].items():
    path = ROOT / name
    approved_path(path)
    need(sha(path) == digest, 'frozen design member changed: '+name)
    preserved[str(path)] = digest

sys.path.insert(0, str(C))
sys.path.insert(0, str(ROOT / 'verification'))
import rocq_dependencies as deps
import check_rocq_tokens as scanner
old = json.loads(oldmap.read_bytes())
plan = deps.plan(old['targets']+['SourceSchedulerQueueActorHeldReadInterference'])
need(plan['module_count'] == 1728 and len(old['modules']) == 1727, 'closure count differs')
need(set(plan['modules'])-set(old['modules']) == {'SourceSchedulerQueueActorHeldReadInterference'}, 'extra dependency')
need(all(plan['modules'][name] == row for name, row in old['modules'].items()), 'old1727 row changed')
need(plan['targets'][:-1] == old['targets'], 'old targets changed')
need(plan['order'][:-1] == old['order'], 'old dependency order changed')
need(sum(len(row['imports']) for row in plan['modules'].values()) == 19812, 'edge count differs')
pins = {name: row['sha256'] for name, row in plan['modules'].items()}
need(all(pins[name] == digest for name, digest in json.loads(oldpins.read_bytes()).items()), 'old pin changed')
sources = {}
for item in (plan, json.loads((C / 'name-physical-reflag-linux-dependencies-v1.json').read_bytes())):
    for name, row in item['modules'].items():
        path = ROOT / row['path']
        approved_path(path)
        need(sha(path) == row['sha256'], 'current source changed: '+name)
        sources[str(path)] = row['sha256']
source = target.read_text()
need(source.count('Proof.') == source.count('Qed.') == 21, 'proof count differs')
need(not scanner.forbidden_tokens(source), 'lexical gate failed')
need(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?|Abort)\b', source), 'unexpected proof command')
headers = {}
for match in re.finditer(r'(?m)^(?:Lemma|Theorem)\s+(\w+)\b[\s\S]*?(?=\nProof\.)', source):
    headers[match.group(1)] = {'line': source[:match.start()].count('\n')+1,
        'statement': match.group(), 'statement_sha256': hashlib.sha256(match.group().encode()).hexdigest()}
need(len(headers) == 21, 'statement extraction differs')
definition = re.search(r'(?m)^Definition Retained[\s\S]*?(?=\n\nTheorem invocation_clears)', source)
need(definition is not None, 'Retained definition missing')
definition_anchor = {'name':'Retained', 'line':source[:definition.start()].count('\n')+1,
    'definition':definition.group(), 'definition_sha256':hashlib.sha256(definition.group().encode()).hexdigest()}

E.mkdir(exist_ok=False)
for path in (target, scope, oldmap, oldpins, C / 'WORKER_REFINED_QUEUE_COUNT_DESIGN_V2.md'):
    save(E / path.name, path.read_bytes())
save(E / 'standalone-ParInstall.lean', upstream.read_bytes())
planpath = C / 'worker-held-count-interference-linux-dependencies-v1.json'
pinpath = C / 'worker-held-count-interference-linux-source-pins-v1.json'
write(planpath, plan)
write(pinpath, pins)
write(E / 'statement-anchors.json', headers)
write(E / 'retained-definition.json', definition_anchor)
write(E / 'preserved-inputs-sha256.json', preserved)
write(E / 'current-source-sha256.json', sources)
report = {
    'schema':'worker_held_count_interference_source_preparation_v1',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status':'local_six_item_source_slice_uncompiled_pending_independent_review',
    'script_sha256':sha(__file__), 'source_sha256':sha(target), 'scope_sha256':sha(scope),
    'plan_sha256':sha(planpath), 'source_pins_sha256':sha(pinpath),
    'statement_anchors_sha256':sha(E / 'statement-anchors.json'), 'proof_qed_pairs':21,
    'retained_definition_sha256':sha(E / 'retained-definition.json'),
    'source_modules':1728, 'import_edges':19812, 'prior_paths_rehashed':len(preserved),
    'all_prior1727_rows_pins_targets_order_and628_sources_unchanged':True,
    'source_claims':[
        'Actual count tick plus Quiet identifies pending local; Valid derives request fit.',
        'Actual acquisition derives ownership and transaction exclusion.',
        'Protected state derives Safe None and excludes modifying count ticks.',
        'Actual count refresh preserves held invariant and coherence at any phase.',
        'Actual invocation clears stale reply; real resume establishes separate count Retained.',
        'Foreign actual request preserves the selected reader only with its Returned-local guard.',
    ],
    'upstream_commit':'e3fd221f1e43826653e210ff725fb2cc3e0d93f0',
    'upstream_parinstall_sha256':sha(upstream), 'upstream_lines':[561,562,563,564,565],
    'full_sixteen_rule_invariant_proved':False,
    'initialized_worker_endpoint_proved':False,
    'outer_stop_retention_proved_by_this_queue_only_module':False,
    'outer_stop_retention_remaining':'Refined common-runtime setter frames and actor/task discrimination remain necessary; local Retained refers only to deferred count.',
    'source_pc_scheduling_authorization_proved':False,
    'old_entry_to_C_Step_gap_closed':False, 'full_worker_recurrence_proved':False,
    'lexical_preflight_passed':True, 'proof_tools_executed':False,
    'proof_lock_acquired':False, 'active_Main_evidence_accessed':False,
    'execution_authorization':False, 'ready':False, 'proof_acceptance':False, 'full_port_complete':False,
}
for path, digest in {**preserved, **sources}.items():
    approved_path(path)
    need(sha(path) == digest, 'input changed during freeze: '+str(path))
write(E / 'source-preparation.json', report)
members = [target,scope,planpath,pinpath,Path(__file__),*E.iterdir()]
write(E / 'manifest.json', {'schema':'worker_held_count_interference_source_freeze_v1',
    'files_sha256':{str(path.relative_to(ROOT)):sha(path) for path in members},
    'proof_acceptance':False, 'full_port_complete':False})
for path in members:
    path.chmod(0o444)
print(json.dumps({'source_sha256':sha(target),'plan_sha256':sha(planpath),
    'pins_sha256':sha(pinpath),'preparation_sha256':sha(E / 'source-preparation.json'),
    'manifest_sha256':sha(E / 'manifest.json')},indent=2))
