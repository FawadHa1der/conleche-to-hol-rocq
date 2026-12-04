#!/usr/bin/env python3
"""Freeze the additive transport sources and complete source map; no jobs."""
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
C = ROOT / "verification/cloud"
E = C / "evidence/worker-refined-notification-transport-source-v1"

def forbidden(*args, **kwargs):
    raise RuntimeError("source-only preparation forbids processes and locks")

subprocess.Popen = forbidden
os.system = forbidden
fcntl.flock = forbidden

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def need(test, message):
    if not test:
        raise RuntimeError(message)

def put(path, value):
    raw = value if isinstance(value, bytes) else (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    with path.open("xb") as stream:
        stream.write(raw)
    path.chmod(0o444)

def approved(path):
    path = Path(path)
    need(not path.is_symlink(), "source symlink: " + str(path))
    resolved = path.resolve(strict=True)
    need(any(resolved.is_relative_to(base) for base in (ROOT,
        Path('/workspace/.proof-native/linux-generated'), Path('/workspace/upstream-con-leche'))),
        "outside source-only roots: " + str(path))

targets = ["SourceSchedulerQueueActorNotificationTransport", "SourceParallelRefinedNotificationTransport"]
sources = [ROOT / "rocq" / (name + ".v") for name in targets]
scope = C / "WORKER_REFINED_NOTIFICATION_TRANSPORT_SCOPE_V1.md"
oldmap = C / "worker-refined-queue-count-linux-dependencies-v1.json"
oldpins = C / "worker-refined-queue-count-linux-source-pins-v1.json"
required = {
    sources[0]: "a0237fba4df8a26c016d847faf9855742ef193a7e1e722737438bfacb652f8c6",
    sources[1]: "7d64ad36fa0be3e82eea00e21bf46f859c68d34ba23c7b832f53e3e53b950d46",
    oldmap: "2d617283d0547eb447e31c58162bfce9f43021ac32f5345e70a408be79e2e127",
    oldpins: "79ef28f74e94c76712ef728bb9ffa67a002993b45755a4bbb779162a97d2c5a2",
    C / "WORKER_REFINED_NOTIFICATION_DESIGN_V1.md": "7b1dc1bb9e5947da7c59c5c82530a60a5a2a0467b6551a73a75f35b3efcf8d26",
    C / "worker-refined-notification-design-v1.json": "6dde8f78724702c954eba25744492f02ebfd87f3410fca04ceb6ceacd5bad4fb",
    C / "worker-refined-notification-root-source-design-review-v1.json": "2d8fcb09c28c5a62a37ba1539ca0d73c5c5ae36f90e6408737fea66ee39886c7",
    C / "worker-refined-notification-independent-source-design-review-v1.json": "6b6c0b046e5ffb5fb7784f9fd5f3725467aec01cec39d0cf4d0d400e7e30ddda",
    C / "worker-notification-helper-parent-source-review-v1.json": "5a161fccb795afce77ca98e0643147ded8e7acbae4263cf6c64e4c63aaa819fe",
    C / "evidence/queue-notification-transport-source-v1/source-preparation.json": "0ff046b707fc951c3eb86e5a844b382f11f28680cede9b5d3e46c0bac3411c78",
    C / "evidence/queue-notification-transport-source-v1/manifest.json": "2f9a1c1f48d623bfa868c32560aa759184097645cce118ceb162e929a15878ab",
    C / "rocq_dependencies.py": "e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c",
}
preserved = {str(path): digest for path, digest in required.items()}
for row in json.loads((C / "evidence/worker-refined-notification-design-v1/before-inventory.json").read_bytes()):
    need(row['path'] not in preserved or preserved[row['path']] == row['sha256'], "conflicting design pin")
    preserved[row['path']] = row['sha256']
for directory in ('worker-refined-notification-design-v1', 'queue-notification-transport-source-v1'):
    manifest = C / 'evidence' / directory / 'manifest.json'
    preserved[str(manifest)] = sha(manifest)
    data = json.loads(manifest.read_bytes())
    members = data.get('files_sha256', data.get('files'))
    if isinstance(members, dict):
        rows = [{'path': name, 'sha256': digest} for name, digest in members.items()]
    else:
        need(isinstance(members, list), "unknown source manifest format")
        rows = members
    for row in rows:
        path = Path(row['path'])
        if not path.is_absolute():
            path = ROOT / path
        need(str(path) not in preserved or preserved[str(path)] == row['sha256'], "conflicting frozen member")
        preserved[str(path)] = row['sha256']
preserved[str(scope)] = sha(scope)
for name, digest in preserved.items():
    approved(name)
    need(sha(name) == digest, "preserved input changed: " + name)

sys.path.insert(0, str(C))
sys.path.insert(0, str(ROOT / 'verification'))
import rocq_dependencies as deps
import check_rocq_tokens as scanner
old = json.loads(oldmap.read_bytes())
plan = deps.plan(old['targets'] + targets)
need(plan['module_count'] == 1732, 'source closure count differs')
need(set(plan['modules']) - set(old['modules']) == set(targets), 'unexpected added modules')
need(all(plan['modules'][name] == row for name, row in old['modules'].items()), 'prior1730 row changed')
need(plan['order'][:-2] == old['order'] and plan['targets'][:-2] == old['targets'], 'prior order/targets changed')
pins = {name: row['sha256'] for name, row in plan['modules'].items()}
need(all(pins[name] == digest for name, digest in json.loads(oldpins.read_bytes()).items()), 'prior pin changed')
current = {}
for mapped in (plan, json.loads((C / 'name-physical-reflag-linux-dependencies-v1.json').read_bytes())):
    for name, row in mapped['modules'].items():
        path = Path(row['path'])
        if not path.is_absolute():
            path = ROOT / path
        approved(path)
        need(sha(path) == row['sha256'], 'source map mismatch: ' + name)
        current[str(path)] = row['sha256']

headers = {}
for source, count in zip(sources, (22, 30)):
    text = source.read_text()
    need(text.count('Proof.') == text.count('Qed.') == count, 'proof/Qed count differs')
    need(not scanner.forbidden_tokens(text), 'lexical forbidden token')
    clean = deps.uncomment(text)
    need(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?|Abort|functional_extensionality)\b', clean), 'forbidden shortcut')
    need(not re.search(r'(?m)^Inductive\s+Step\b', clean), 'new transition relation forbidden')
    stack = []
    for char in clean:
        if char in '([{':
            stack.append(char)
        elif char in ')]}':
            need(bool(stack) and '([{'.index(stack.pop()) == ')]}'.index(char), 'delimiter mismatch')
    need(not stack, 'unclosed delimiter')
    found = []
    for match in re.finditer(r'(?m)^(?:Lemma|Theorem)\s+(\w+)\b[\s\S]*?(?=\nProof\.)', text):
        found.append({'name': match.group(1), 'line': text[:match.start()].count('\n') + 1,
                      'statement': match.group(), 'sha256': hashlib.sha256(match.group().encode()).hexdigest()})
    need(len(found) == count, 'declaration count differs')
    headers[source.stem] = found
interfaces = ['sleeping_iff', 'wake_one_tasks', 'wake_all_tasks', 'wake_one_invariant',
              'wake_all_invariant', 'notification_frames', 'stop_fit_transport', 'finite_notification_choice']
main_headers = {row['name']: row for row in headers[targets[1]]}
need(all(name in main_headers for name in interfaces), 'missing authorized interface')
E.mkdir(exist_ok=False)
for path in [*sources, scope, oldmap, oldpins, C / 'WORKER_REFINED_NOTIFICATION_DESIGN_V1.md']:
    put(E / path.name, path.read_bytes())
planpath = C / 'worker-refined-notification-transport-linux-dependencies-v1.json'
pinpath = C / 'worker-refined-notification-transport-linux-source-pins-v1.json'
put(planpath, plan)
put(pinpath, pins)
put(E / 'statement-anchors.json', headers)
put(E / 'authorized-interface-statements.json', [main_headers[name] for name in interfaces])
put(E / 'preserved-inputs-sha256.json', preserved)
put(E / 'current-source-sha256.json', current)
for name, digest in {**preserved, **current}.items():
    need(sha(name) == digest, 'input changed during preparation: ' + name)
report = {
    'schema': 'worker-refined-notification-transport-source-preparation-v1',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source_sha256': {path.stem: sha(path) for path in sources}, 'scope_sha256': sha(scope),
    'preparer_sha256': sha(__file__), 'plan_sha256': sha(planpath), 'source_pins_sha256': sha(pinpath),
    'source_modules': plan['module_count'], 'import_edges': sum(len(row['imports']) for row in plan['modules'].values()),
    'new_modules': targets, 'proof_qed_counts': [22, 30], 'authorized_interfaces': interfaces,
    'preserved_input_count': len(preserved), 'all_preserved_and_current_hashes_rechecked': True,
    'prior1730_rows_pins_order_targets_and628_sources_unchanged': True,
    'selected_returned_actor_required_by_global_notification_preservation': False,
    'global_AM_Valid_required': False, 'functional_extensionality_used': False,
    'new_Step_or_provider_main_control': False, 'old_entry_to_C_Step_gap_closed': False,
    'all_waiter_updates_pointwise': True, 'outer_stop_and_separate_commit_fields_framed': True,
    'compiler_executed': False, 'coqdep_executed': False, 'kernel_executed': False,
    'proof_lock_acquired': False, 'active_Main_or_native_artifacts_read': False,
    'lexical_and_delimiter_checks_passed': True, 'execution_authorization': False,
    'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
}
put(E / 'source-preparation.json', report)
members = [*sources, scope, planpath, pinpath, Path(__file__),
           C / 'worker-notification-helper-parent-source-review-v1.json', *E.iterdir()]
put(E / 'manifest.json', {'schema': 'worker-refined-notification-transport-source-freeze-v1',
    'files_sha256': {str(path.relative_to(ROOT)): sha(path) for path in members},
    'proof_acceptance': False, 'full_port_complete': False})
for path in members:
    path.chmod(0o444)
print(json.dumps({'plan_sha256': sha(planpath), 'source_pins_sha256': sha(pinpath),
    'preparation_sha256': sha(E / 'source-preparation.json'), 'manifest_sha256': sha(E / 'manifest.json'),
    'source_modules': plan['module_count'], 'import_edges': report['import_edges'],
    'preserved_input_count': len(preserved)}, indent=2))
