#!/usr/bin/env python3
"""Freeze the separate stop suffix design; source reads only, no processes."""
import datetime
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
C = ROOT / 'verification/cloud'
E = C / 'evidence/worker-refined-stop-suffix-design-v1'
DESIGN = C / 'WORKER_REFINED_STOP_SUFFIX_DESIGN_V1.md'
META = C / 'worker-refined-stop-suffix-design-v1.json'

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def need(test, message):
    if not test:
        raise RuntimeError(message)

def put(path, value):
    raw = value if isinstance(value, bytes) else (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with path.open('xb') as stream:
        stream.write(raw)
    path.chmod(0o444)

preserved = json.loads((C / 'evidence/worker-refined-notification-transport-source-v1/preserved-inputs-sha256.json').read_bytes())
required = {
    C / 'worker-refined-notification-transport-linux-dependencies-v1.json': 'c90ab5f8b15a91347602c8377cf6a733a49dc86d4d3ae52a382524ffd0f00199',
    C / 'worker-refined-notification-transport-linux-source-pins-v1.json': '5d55e5e95e13c6692ccf1532a442a11a3ef83c80bb5915979257172e0bcc6cec',
    C / 'worker-refined-notification-transport-independent-source-review-v1.json': '44fd4f9d2d6b38b785d3f1b083506bd720d64d0e837411b200c7424fdf62a3a7',
    C / 'evidence/worker-refined-notification-transport-source-v1/manifest.json': '041b9d81915986ca27e52665a81a27c27743fe4b3f7f8a0ad1c152eab7afc752',
    C / 'evidence/worker-refined-notification-transport-source-v1/source-preparation.json': '86c66ef0e263c80e0b522cf7e17a188f2163dbb62b1dd8c77e6b6baa3778826b',
}
for path, digest in required.items():
    need(sha(path) == digest, 'frozen anchor changed: ' + str(path))
    preserved[str(path)] = digest
manifest = json.loads((C / 'evidence/worker-refined-notification-transport-source-v1/manifest.json').read_bytes())
for name, digest in manifest['files_sha256'].items():
    path = ROOT / name
    need(str(path) not in preserved or preserved[str(path)] == digest, 'conflicting freeze pin')
    preserved[str(path)] = digest
map_counts = []
for name in ('worker-refined-notification-transport-linux-dependencies-v1.json', 'name-physical-reflag-linux-dependencies-v1.json'):
    plan = json.loads((C / name).read_bytes())
    map_counts.append({'path': str(C / name), 'sha256': sha(C / name), 'module_count': plan['module_count']})
    for row in plan['modules'].values():
        path = Path(row['path'])
        if not path.is_absolute():
            path = ROOT / path
        need(str(path) not in preserved or preserved[str(path)] == row['sha256'], 'map source differs')
        preserved[str(path)] = row['sha256']

names = '''SourceParallelWorkerRefinedFoundation SourceParallelRefinedQueueCountInvariant
SourceParallelRefinedQueueCore SourceParallelRefinedStopInvariant
SourceParallelRefinedNotificationTransport SourceSchedulerQueueActorNotificationTransport
SourceSchedulerQueueActorHeldReadInterference SourceSchedulerQueueActorHeldReadValue
SourceSchedulerQueueActorHeldReadPhases SourceTypedRefProtocol SourceTypedRefAwait
SourceTypedRefHistory SourceTypedRefThreadFrames SourceTypedRefSwapFinishControl
SourceParallelRuntimeControlledStopFlag SourceSchedulerStopControl
SourceParallelWorkerClaimMachine SourceParallelInstallSpawnPrefix
SourceParallelCommitCatchProgram SourceParallelPostCommitControl
SourceParallelRuntimeStopControlCleanup'''.split()
anchors = []
for name in names:
    path = ROOT / 'rocq' / (name + '.v')
    text = path.read_text()
    anchors.append({'path': str(path.relative_to(ROOT)), 'sha256': sha(path),
        'declaration_anchors': [{'line': i, 'text': line.strip()}
            for i, line in enumerate(text.splitlines(), 1)
            if re.match(r'^(?:Definition|Inductive|Record|Lemma|Theorem)\s', line)]})
    need(str(path) not in preserved or preserved[str(path)] == sha(path), 'source anchor differs from frozen map')
    preserved[str(path)] = sha(path)
preserved[str(DESIGN)] = sha(DESIGN)
preserved[str(Path(__file__).resolve())] = sha(__file__)
paths = {}
for name, digest in preserved.items():
    path = Path(name)
    need(not path.is_symlink(), 'symlink input: ' + name)
    real = path.resolve(strict=True)
    need(any(real.is_relative_to(base) for base in (ROOT,
        Path('/workspace/.proof-native/linux-generated'), Path('/workspace/upstream-con-leche'))),
        'non-source location: ' + name)
    need(sha(path) == digest, 'preserved input changed: ' + name)
    paths[name] = str(real)

E.mkdir(exist_ok=False)
put(E / DESIGN.name, DESIGN.read_bytes())
put(E / 'source-anchors.json', anchors)
put(E / 'preserved-inputs-sha256.json', preserved)
record = {
    'schema': 'worker-refined-stop-suffix-source-design-v1',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'design_sha256': sha(DESIGN), 'preparer_sha256': sha(__file__),
    'source_anchors_sha256': sha(E / 'source-anchors.json'),
    'preserved_source_maps': map_counts, 'preserved_input_count': len(preserved),
    'new_rocq_sources': [], 'new_Step_implemented': False,
    'proposed_main_pcs': ['SetBegin', 'SetPending', 'LockBegin', 'LockPending', 'Unlock', 'NotifyAll', 'Next'],
    'proposed_fits': ['WorkersQueue(nonzero)', 'WorkersStop(nonzero)', 'MainReturned',
                     'MainQueue(phase-indexed)', 'MainStop(WaitingSwap true or Available)', 'StopValue', 'Valid'],
    'key_derivations_required': ['Core-based mutex ownership/uniqueness',
        'Selected reader OtherProtocol with main Returned case',
        'All16 worker rules under generalized worker/main fits',
        'Actual worker Get and main Swap observations/frames',
        'Inactivity from actual main acquisition',
        'Old G projection only main Free; old S projection only main Available',
        'NotifyAll exact whole-worker task updates',
        'Actual source commit/catch/report entry remains open'],
    'fake_worker_zero': False, 'arbitrary_foreign_or_completed_call_rule': False,
    'old_all_actor_invariant_assumed_through_main_pending_or_held': False,
    'new_initialized_endpoint_premise': False,
    'implementation_authorized': False, 'execution_authorized': False,
    'compiler_or_kernel_or_coqdep_executed': False, 'proof_lock_acquired': False,
    'active_Main_or_native_artifacts_read': False,
    'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
}
for name, digest in preserved.items():
    need(sha(name) == digest and str(Path(name).resolve(strict=True)) == paths[name], 'input changed during freeze: ' + name)
put(META, record)
put(E / META.name, META.read_bytes())
put(E / 'before-after-identity.json', {'all_equal': True, 'paths_rehashed': len(preserved), 'realpaths': paths})
members = [DESIGN, META, Path(__file__), *E.iterdir()]
put(E / 'manifest.json', {'schema': 'worker-refined-stop-suffix-source-design-freeze-v1',
    'files_sha256': {str(path.relative_to(ROOT)): sha(path) for path in members},
    'proof_acceptance': False, 'full_port_complete': False})
for path in members:
    path.chmod(0o444)
print(json.dumps({'design_sha256': sha(DESIGN), 'metadata_sha256': sha(META),
    'manifest_sha256': sha(E / 'manifest.json'), 'preserved_input_count': len(preserved)}, indent=2))
