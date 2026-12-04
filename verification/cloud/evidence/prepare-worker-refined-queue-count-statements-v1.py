#!/usr/bin/env python3
"""Pin prospective declarations only; no proof implementation or execution."""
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
E = C / 'evidence/worker-refined-queue-count-statements-v1'


def forbidden(*args, **kwargs):
    raise RuntimeError('statement design forbids subprocesses and proof locks')


subprocess.Popen = forbidden
os.system = forbidden
fcntl.flock = forbidden


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def approved(path):
    path = Path(path).resolve(strict=True)
    need(any(path.is_relative_to(root) for root in (
        ROOT, Path('/workspace/.proof-native/linux-generated'),
        Path('/workspace/upstream-con-leche'),
    )), 'outside source-only roots: '+str(path))


def write(path, value):
    with path.open('x') as handle:
        json.dump(value, handle, indent=2, sort_keys=True)
        handle.write('\n')


document = C / 'WORKER_REFINED_QUEUE_COUNT_STATEMENTS_V1.md'
required = {
    ROOT / 'rocq/SourceSchedulerQueueActorHeldReadInterference.v': 'a068a4c21202d8e3c57505fe536434457185900f1e7f28a98d7b4a9ed5976948',
    C / 'worker-held-count-interference-linux-dependencies-v1.json': 'd44f80e8e66cb8b547f9cd8a910ea8d38652dee7300f291bb1b524c00c344faf',
    C / 'worker-held-count-interference-linux-source-pins-v1.json': '1a5a922e58bdb45ceb8a7a743c1ec2397722f1dfdd66eb56a8995d7a1fd5285d',
    C / 'worker-held-count-interference-independent-source-review-v1.json': '088e4b64461b420028e4a10e410a8193e7c723f328125b7d57214e568d4c6b30',
    C / 'evidence/worker-held-count-interference-source-v1/manifest.json': '678825b0fdd5711f1b58b486b637ef9d8d2ff9f9aa3215c38ddbe6aeb639a227',
    ROOT / 'rocq/SourceParallelWorkerRefinedFoundation.v': 'd757ca16717ccbc3231bbf42156f20ed39eee84f15049c4187141201e8993828',
    ROOT / 'rocq/SourceParallelRefinedStopInvariant.v': 'fce43e41f24d35f10cf3efb581514a66fc18736d27ad70be7840f26836c3106e',
    C / 'worker-held-entry-physical-scope-audit-v1.json': 'b8176052d1a3850e5f1a11df3a35ef5c5e07e6942d34a651522b884fb6e86ced',
}
preserved = {}
for path, expected in required.items():
    approved(path)
    need(sha(path) == expected, 'required source changed: '+str(path))
    preserved[str(path)] = expected
freeze = C / 'evidence/worker-held-count-interference-source-v1'
for inventory in ('current-source-sha256.json', 'preserved-inputs-sha256.json'):
    for name, expected in json.loads((freeze / inventory).read_bytes()).items():
        approved(name)
        need(sha(name) == expected, 'preserved source changed: '+name)
        need(name not in preserved or preserved[name] == expected, 'conflicting source pin: '+name)
        preserved[name] = expected
for name, expected in json.loads((freeze / 'manifest.json').read_bytes())['files_sha256'].items():
    path = ROOT / name
    approved(path)
    need(sha(path) == expected, 'frozen local slice changed: '+name)
    preserved[str(path)] = expected

content = document.read_text()
declarations = []
for fence in re.finditer(r'```coq\n([\s\S]*?)\n```', content):
    block = fence.group(1)
    matches = list(re.finditer(r'(?m)^(Definition|Theorem)\s+(\w+)\b', block))
    for index, match in enumerate(matches):
        end = matches[index+1].start() if index+1 < len(matches) else len(block)
        statement = block[match.start():end].rstrip()
        declarations.append({'kind':match.group(1), 'name':match.group(2),
            'line':content[:fence.start(1)+match.start()].count('\n')+1,
            'proposed_text':statement, 'sha256':hashlib.sha256(statement.encode()).hexdigest(),
            'implemented':False, 'proved':False})
need(len(declarations) == 20, 'prospective declaration count differs')
need(len({item['name'] for item in declarations}) == 20, 'duplicate proposed declaration')

active_source = ROOT / 'rocq/SourceDeferredRawFrames.v'
active_text = active_source.read_text()
active_match = re.search(r'(?m)^Lemma count_observed\b[\s\S]*?\nQed\.', active_text)
need(active_match is not None, 'active-field frame not found')
active_anchor = {'source':str(active_source.relative_to(ROOT)), 'source_sha256':sha(active_source),
    'declaration':'SourceDeferredRawFrames.count_observed',
    'line':active_text[:active_match.start()].count('\n')+1,
    'text':active_match.group(), 'sha256':hashlib.sha256(active_match.group().encode()).hexdigest(),
    'scope':'actual observe_count preserves active field; whole control/value requires additional read-only reasoning'}
preserved[str(active_source)] = sha(active_source)
E.mkdir(exist_ok=False)
with (E / document.name).open('xb') as handle:
    handle.write(document.read_bytes())
write(E / 'proposed-declarations.json', declarations)
write(E / 'active-field-frame-anchor.json', active_anchor)
write(E / 'preserved-inputs-sha256.json', preserved)
report = {
    'schema':'worker_refined_queue_count_statement_design_v1',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status':'prospective_declarations_only_pending_root_scope_review',
    'document_sha256':sha(document), 'preparer_sha256':sha(__file__),
    'proposed_definitions':11, 'proposed_theorems':9,
    'declaration_anchors_sha256':sha(E / 'proposed-declarations.json'),
    'source_active_field_frame_anchor_sha256':sha(E / 'active-field-frame-anchor.json'),
    'preserved_paths_rehashed':len(preserved),
    'local_candidate_independent_source_review_pass':True,
    'local_candidate_compiler_kernel_acceptance':False,
    'all_prior_sources_maps_and_local_freeze_unchanged':True,
    'authoritative_task_table':True,
    'phase_specific_protected_only_exclusion':True,
    'count_coherent_retained_and_outer_false_stop_separate':True,
    'old_future_spawn_requirement_preserved':True,
    'exact_legacy_pop_residual_claim':False,
    'sixteen_rule_invariant_implemented':False,
    'new_endpoint_equivalence_or_final_invariant_premise':False,
    'outer_stop_retention_proved_by_queue_only_module':False,
    'compiler_executed':False, 'coqdep_executed':False, 'kernel_executed':False,
    'proof_lock_acquired':False, 'active_Main_evidence_accessed':False,
    'implementation_authorization':False, 'execution_authorization':False,
    'ready':False, 'proof_acceptance':False, 'full_port_complete':False,
}
for name, expected in preserved.items():
    need(sha(name) == expected, 'input changed during design freeze: '+name)
receipt = C / 'worker-refined-queue-count-statements-v1.json'
write(receipt, report)
members = [document, Path(__file__), receipt, *E.iterdir()]
write(E / 'manifest.json', {'schema':'worker_refined_queue_count_statement_design_freeze_v1',
    'files_sha256':{str(path.relative_to(ROOT)):sha(path) for path in members},
    'proof_acceptance':False, 'full_port_complete':False})
for path in members + [E / 'manifest.json']:
    path.chmod(0o444)
print(json.dumps({'document_sha256':sha(document),'receipt_sha256':sha(receipt),
    'manifest_sha256':sha(E / 'manifest.json'),'preserved_paths':len(preserved)},indent=2))
