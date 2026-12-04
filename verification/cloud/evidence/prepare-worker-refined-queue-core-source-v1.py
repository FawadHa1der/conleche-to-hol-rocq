#!/usr/bin/env python3
"""Freeze the reviewed physical Core helper only; no map or proof jobs."""
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
sys.dont_write_bytecode = True


def forbidden(*args, **kwargs):
    raise RuntimeError('source-only Core freeze forbids processes and locks')


subprocess.Popen = forbidden
os.system = forbidden
fcntl.flock = forbidden
root = Path(__file__).resolve().parents[3]
cloud = root / 'verification/cloud'
target = root / 'rocq/SourceParallelRefinedQueueCore.v'
evidence = cloud / 'evidence/worker-refined-queue-core-source-v1'


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def write(path, value):
    with path.open('x') as handle:
        json.dump(value, handle, indent=2, sort_keys=True)
        handle.write('\n')


expected = '1566b041e2c31cd6a2dcdc875e60f3f13989ed7a59314870d0493ee39bb9bf5c'
if sha(target) != expected:
    raise RuntimeError('source differs from parent-reviewed candidate')
source = target.read_text()
if source.count('Proof.') != 9 or source.count('Qed.') != 9:
    raise RuntimeError('unexpected proof count')
sys.path.insert(0, str(root / 'verification'))
import check_rocq_tokens as scanner
if scanner.forbidden_tokens(source):
    raise RuntimeError('lexical source gate failed')
imports = []
for match in re.finditer(r'From ConLeche Require Import\s+([\s\S]*?)\.', source):
    imports.extend(match.group(1).split())
if len(imports) != len(set(imports)):
    raise RuntimeError('duplicate direct import')
inputs = {str(target): expected}
for name in imports:
    path = root / 'rocq' / (name + '.v')
    if not path.resolve(strict=True).is_relative_to(root / 'rocq'):
        raise RuntimeError('unexpected input alias')
    inputs[str(path)] = sha(path)
for name in ('WORKER_REFINED_QUEUE_COUNT_STATEMENTS_V1.md',
             'worker-refined-queue-count-statements-root-design-review-v1.json'):
    path = cloud / name
    inputs[str(path)] = sha(path)
if inputs[str(cloud / 'WORKER_REFINED_QUEUE_COUNT_STATEMENTS_V1.md')] != 'f63d12514780f92ad34daa8f49153c139e0b7fe7d01f1dbc1bb96da25b71911b':
    raise RuntimeError('statement design differs')
if inputs[str(cloud / 'worker-refined-queue-count-statements-root-design-review-v1.json')] != '812e2f5d69495c3508bd1dc9e594892f3881637abe93dfc4573e893147691e14':
    raise RuntimeError('source authorization differs')
headers = {}
for match in re.finditer(r'(?m)^(?:Lemma|Theorem)\s+(\w+)\b[\s\S]*?(?=\nProof\.)', source):
    text = match.group()
    headers[match.group(1)] = {'line':source[:match.start()].count('\n')+1,
        'statement':text, 'sha256':hashlib.sha256(text.encode()).hexdigest()}
if len(headers) != 9:
    raise RuntimeError('statement anchors differ')
evidence.mkdir(exist_ok=False)
with (evidence / target.name).open('xb') as handle:
    handle.write(target.read_bytes())
write(evidence / 'statement-anchors.json', headers)
write(evidence / 'input-sha256.json', inputs)
receipt = {
    'schema':'worker_refined_queue_core_source_preparation_v1',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source_sha256':expected, 'script_sha256':sha(__file__),
    'proof_qed_pairs':9, 'direct_imports':imports,
    'input_sha256_file':sha(evidence / 'input-sha256.json'),
    'statement_anchors_sha256':sha(evidence / 'statement-anchors.json'),
    'independent_source_reviewer':'/root/obligation_audit',
    'independent_review_basis':'Parent read all 164 lines against actual physical/idle/entry helpers and all sixteen frozen R.Step constructors; no semantic or source-scope blocker reported before freeze.',
    'core_contract':'Q.Valid /\\ Q.Quiet /\\ tree-reference modify-only /\\ finite mutex support',
    'taskfit_or_ambient_validity_assumed':False,
    'sixteen_rules_preserved_source_only':True,
    'ordinary_elaboration_or_kernel_tested':False,
    'initialization_or_full_task_invariant_claimed':False,
    'full_source_schedule_or_notifier_extension_claimed':False,
    'old_sources_plans_modified':False, 'new_complete_map_generated':False,
    'lexical_preflight_passed':True,
    'compiler_executed':False, 'coqdep_executed':False, 'kernel_executed':False,
    'proof_lock_acquired':False, 'active_Main_evidence_accessed':False,
    'ready':False, 'proof_acceptance':False, 'full_port_complete':False,
}
for name, digest in inputs.items():
    if sha(name) != digest:
        raise RuntimeError('input changed during freeze: '+name)
write(evidence / 'source-preparation.json', receipt)
members = [target,Path(__file__),*evidence.iterdir()]
write(evidence / 'manifest.json', {'schema':'worker_refined_queue_core_source_freeze_v1',
    'files_sha256':{str(path.relative_to(root)):sha(path) for path in members},
    'proof_acceptance':False,'full_port_complete':False})
for path in members + [evidence / 'manifest.json']:
    path.chmod(0o444)
print(json.dumps({'source_sha256':sha(target),
    'receipt_sha256':sha(evidence / 'source-preparation.json'),
    'manifest_sha256':sha(evidence / 'manifest.json')},indent=2))
