#!/usr/bin/env python3
"""Freeze four source drafts and direct inputs; intentionally no full map."""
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
E = C / 'evidence/worker-stop-suffix-draft-source-v1'

def deny(*args, **kwargs):
    raise RuntimeError('source draft snapshot forbids processes and locks')

subprocess.Popen = deny
os.system = deny
fcntl.flock = deny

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

expected = {
    'SourceParallelRefinedMainQueueInvariant': ('6d6276d4e75b17682c93feb6a74ebda50b91e59b7df2615a6432eaf5ed11ef22', 21),
    'SourceParallelRefinedStopWorkerFrames': ('c505614ec2efe7c975e80b8130f805a1bb3b77de5457d9b877b56973cf042ee9', 16),
    'SourceParallelWorkerStopSuffix': ('704418882aaf4373c9573e195776bc39ef378dfd156d7ad918c9ba9868252233', 13),
    'SourceParallelWorkerStopSuffixInvariant': ('34fe9b7f42221ff55f401c7b353eb4fadd80b07a2fdd0aeb24c3b3c387313648', 26),
}
scope = C / 'WORKER_STOP_SUFFIX_SOURCE_SCOPE_V1.md'
inputs = [scope, Path(__file__).resolve(), C / 'rocq_dependencies.py', ROOT / 'verification/check_rocq_tokens.py',
    C / 'WORKER_REFINED_STOP_SUFFIX_DESIGN_V1.md', C / 'worker-refined-stop-suffix-design-v1.json',
    C / 'worker-refined-stop-suffix-root-source-design-review-v1.json',
    C / 'worker-refined-stop-suffix-independent-source-design-review-v1.json',
    C / 'worker-stop-suffix-main-queue-parent-source-review-v1.json',
    C / 'worker-refined-stop-suffix-independent-source-review-v1.json']
sys.path[:0] = [str(C), str(ROOT / 'verification')]
import rocq_dependencies as deps
import check_rocq_tokens as scan
headers, direct = {}, {}
for name, (digest, count) in expected.items():
    path = ROOT / 'rocq' / (name + '.v')
    need(sha(path) == digest, 'source changed: ' + name)
    inputs.append(path)
    text = path.read_text()
    need(text.count('Proof.') == text.count('Qed.') == count, 'proof/Qed count changed')
    need(not scan.forbidden_tokens(text), 'lexical gate failed')
    clean = deps.uncomment(text)
    need(not re.search(r'\b(?:admit|Admitted|Axioms?|Parameters?|Abort|functional_extensionality)\b', clean), 'forbidden shortcut')
    stack = []
    for char in clean:
        if char in '([{':
            stack.append(char)
        elif char in ')]}':
            need(bool(stack) and '([{'.index(stack.pop()) == ')]}'.index(char), 'delimiter mismatch')
    need(not stack, 'unclosed delimiter')
    direct[name] = deps.imports(path)
    for dependency in direct[name]:
        inputs.append(ROOT / 'rocq' / (dependency + '.v'))
    found = []
    for match in re.finditer(r'(?m)^(?:Lemma|Theorem)\s+(\w+)\b[\s\S]*?(?=\nProof\.)', text):
        found.append({'name': match.group(1), 'line': text[:match.start()].count('\n') + 1,
            'statement': match.group(), 'sha256': hashlib.sha256(match.group().encode()).hexdigest()})
    need(len(found) == count, 'statement count changed')
    headers[name] = found
inputs = sorted(set(inputs))
before = {}
for path in inputs:
    need(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(ROOT), 'non-repository source input')
    before[str(path)] = {'sha256': sha(path), 'realpath': str(path.resolve())}
E.mkdir(exist_ok=False)
for name in expected:
    put(E / (name + '.v'), (ROOT / 'rocq' / (name + '.v')).read_bytes())
put(E / scope.name, scope.read_bytes())
put(E / 'statement-anchors.json', headers)
put(E / 'direct-imports.json', direct)
put(E / 'source-inputs-before.json', before)
after = {str(path): {'sha256': sha(path), 'realpath': str(path.resolve())} for path in inputs}
need(before == after, 'draft input changed during snapshot')
put(E / 'source-inputs-after.json', after)
put(E / 'source-preparation.json', {
    'schema': 'worker-stop-suffix-draft-source-preparation-v1',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'sources': {name: {'sha256': digest, 'proof_qed_pairs': count} for name, (digest, count) in expected.items()},
    'proposed_proof_scripts': 76, 'scope_sha256': sha(scope), 'preparer_sha256': sha(__file__),
    'input_count': len(before), 'all_before_after_inputs_equal': True,
    'complete_dependency_map_frozen': False,
    'map_deferred_reason': 'Root paused final map freezing pending versioned failed-Main prerequisite repair lineage.',
    'no_old_source_or_map_mutations_by_this_work': True,
    'source_entry_implemented': False, 'promise_cleanup_implemented': False,
    'old_C_Step_entry_gap_closed': False, 'whole_worker_recurrence_claimed': False,
    'compiler_or_kernel_or_coqdep_executed': False, 'proof_lock_acquired': False,
    'actual_Main_or_native_artifacts_read': False, 'execution_authorization': False,
    'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
})
members = [*(ROOT / 'rocq' / (name + '.v') for name in expected), scope, Path(__file__).resolve(), *E.iterdir()]
put(E / 'manifest.json', {'schema': 'worker-stop-suffix-draft-source-freeze-v1',
    'files_sha256': {str(path.relative_to(ROOT)): sha(path) for path in members},
    'complete_dependency_map_frozen': False, 'proof_acceptance': False, 'full_port_complete': False})
for path in members:
    path.chmod(0o444)
print(json.dumps({'preparation_sha256': sha(E / 'source-preparation.json'),
    'manifest_sha256': sha(E / 'manifest.json'), 'source_input_count': len(before)}, indent=2))
