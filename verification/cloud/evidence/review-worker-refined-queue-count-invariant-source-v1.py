#!/usr/bin/env python3
"""Preserve independent source review of the exact main candidate only."""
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
    raise RuntimeError('independent source review forbids processes and locks')


subprocess.Popen = forbidden
os.system = forbidden
fcntl.flock = forbidden
root = Path(__file__).resolve().parents[3]
cloud = root / 'verification/cloud'
source_path = root / 'rocq/SourceParallelRefinedQueueCountInvariant.v'
expected = '59a766fd3b33dee77505956bfc3e0bb73bd940f7efc092e7c9c8e16235468544'


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def need(ok, why):
    if not ok:
        raise RuntimeError(why)


def save(path, value):
    with path.open('x') as handle:
        json.dump(value, handle, indent=2, sort_keys=True)
        handle.write('\n')
    path.chmod(0o444)


need(sha(source_path) == expected, 'main candidate changed')
source = source_path.read_text()
need(source.count('Proof.') == source.count('Qed.') == 37, 'proof text count differs')
sys.path.insert(0, str(root / 'verification'))
import check_rocq_tokens as scanner
need(not scanner.forbidden_tokens(source), 'lexical gate failed')
anchors_path = cloud / 'evidence/worker-refined-queue-count-statements-v1/proposed-declarations.json'
decls = json.loads(anchors_path.read_bytes())
matches = []
for declaration in decls:
    name, kind = declaration['name'], declaration['kind']
    starts = list(re.finditer(r'(?m)^'+kind+r'\s+'+re.escape(name)+r'\b', source))
    need(len(starts) == 1, 'missing or duplicate approved declaration: '+name)
    start = starts[0]
    if kind == 'Theorem':
        end = source.index('\nProof.', start.start())
    else:
        following = re.search(r'(?m)^(?:Definition|Lemma|Theorem)\s', source[start.end():])
        end = start.end()+following.start() if following else len(source)
    actual = source[start.start():end].strip()
    normalize = lambda text: re.sub(r'\s+', '', text)
    need(normalize(actual) == normalize(declaration['proposed_text']), 'approved contract differs: '+name)
    matches.append({'name':name, 'kind':kind, 'line':source[:start.start()].count('\n')+1,
        'source_statement_sha256':hashlib.sha256(actual.encode()).hexdigest(),
        'design_statement_sha256':declaration['sha256'], 'whitespace_normalized_equal':True})
need(len(matches) == 20, 'design contract count differs')

inputs = {}
resolved = {}


def pin(path, expected_digest=None):
    path = Path(path)
    target = path.resolve(strict=True)
    need(target.is_relative_to(root), 'review input outside repository: '+str(path))
    actual = sha(path)
    if expected_digest is not None:
        need(actual == expected_digest, 'expected input changed: '+str(path))
    inputs[str(path)] = actual
    resolved[str(path)] = str(target)


pin(source_path, expected)
direct = []
for block in re.finditer(r'From ConLeche Require Import\s+([\s\S]*?)\.', source):
    direct.extend(block.group(1).split())
need(len(direct) == len(set(direct)), 'duplicate direct dependency')
for name in direct:
    pin(root / 'rocq' / (name+'.v'))
pin(root / 'rocq/SourceParallelRefinedQueueCore.v', '1566b041e2c31cd6a2dcdc875e60f3f13989ed7a59314870d0493ee39bb9bf5c')
pin(root / 'rocq/SourceSchedulerQueueActorHeldReadInterference.v', 'a068a4c21202d8e3c57505fe536434457185900f1e7f28a98d7b4a9ed5976948')
pin(root / 'rocq/SourceParallelWorkerRefinedFoundation.v', 'd757ca16717ccbc3231bbf42156f20ed39eee84f15049c4187141201e8993828')
pin(cloud / 'WORKER_REFINED_QUEUE_COUNT_STATEMENTS_V1.md', 'f63d12514780f92ad34daa8f49153c139e0b7fe7d01f1dbc1bb96da25b71911b')
pin(cloud / 'worker-refined-queue-count-statements-root-design-review-v1.json', '812e2f5d69495c3508bd1dc9e594892f3881637abe93dfc4573e893147691e14')
pin(cloud / 'worker-held-count-interference-independent-source-review-v1.json', '088e4b64461b420028e4a10e410a8193e7c723f328125b7d57214e568d4c6b30')
pin(cloud / 'evidence/worker-refined-queue-core-source-v1/source-preparation.json', 'ee06fd9f6436f5fb01552bf8b3bef0c2d75e166dfcabfe665bedbe0c9bd1eaea')
pin(cloud / 'evidence/worker-refined-queue-core-source-v1/manifest.json', 'adf4d7b4d2d38ee5b3f67f493410bda04c398ab11df3bde395b6ff090b8813b4')
pin(anchors_path)
pin(Path(__file__))

proofs = []
for match in re.finditer(r'(?m)^(Lemma|Theorem)\s+(\w+)\b[\s\S]*?\nProof\.[\s\S]*?Qed\.', source):
    proofs.append({'name':match.group(2),'line':source[:match.start()].count('\n')+1,
        'statement_and_proof_sha256':hashlib.sha256(match.group().encode()).hexdigest()})
need(len(proofs) == 37, 'complete source-proof anchor count differs')

receipt = {
    'schema':'worker_refined_queue_count_invariant_independent_source_review_v1',
    'reviewer':'/root/obligation_audit/queue_count_peer',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source_sha256':expected, 'source_lines':540, 'proof_qed_pairs':37,
    'approved_contract_matches':matches, 'source_proof_anchors':proofs,
    'input_sha256':inputs, 'resolved_input_paths':resolved,
    'source_review_pass':True, 'remaining_source_review_blockers':[],
    'source_findings':[
        'All eleven definitions and nine approved theorem interfaces equal the frozen declarations after whitespace normalization; no invariant or endpoint premise changed.',
        'Held ownership comes from shared mutex validity. selected_read derives OtherProtocol by authoritative TaskFit cases and unique ownership, rather than assuming a completed read invariant.',
        'locked_ambient requires a returned protected owner; the exceptional held reader cannot be active at another owner. Ambient Valid is not asserted unconditionally during the read.',
        'BasicFrame carries exact local/mutex/active/transaction fields. ActorFrame adds count value, selected count reply, and the separate outer stop thread. These are constructive transport lemmas, not execution callbacks.',
        'Actual stop invocation cases frame foreign threads with invoke_other. The common stop_tick case handles its selected actual non-Held task PC directly and uses tick_other only for different observers; it does not infer a task PC from extrinsic HeldRead.',
        'Read-local non-Pending analysis excludes the tick and resume constructors; genuine resume has its own actual L.resume proof. Freshness and physical count Retained are preserved separately.',
        'Count preservation uses the exact active-field observe_count frame for BasicFrame and the local real-tick/observe held-refresh theorem for Coherent/Retained. Whole control/value equality is not inferred from mutex equality alone.',
        'The sixteen main cases retain real idle primitive guards and derive own acquisition protection. Foreign exact setter frames preserve every observer, including absent and sleeping tasks, without introducing notification rules.',
        'Old-prefix initialization invokes B.protocol_reachable and B.tracked_reachable intact, retaining the latter Future/spawn proof. All fifteen old PCs plus absent tasks are handled; only PopRunning retains its ordinary protocol clause.',
        'done_read_facts derives actual count/current equality, retained count and false-stop replies, protection and tree-size agreement from the invariant and selected task PC. No eventual arrival or completed worker execution is asserted.',
        'The previously reported extra projection parenthesis and unbound L.inactive-state tactic were corrected before this candidate hash; no further semantic or obvious source-tactic blocker was found.',
    ],
    'independence_boundary':{
        'main_candidate_authored_by':'/root/obligation_audit',
        'reviewer_authored_core_helper_only':True,
        'core_helper_independently_reviewed_by_parent_before_separate_freeze':True,
        'this_receipt_does_not_claim_independent_review_of_own_core_authorship':True,
    },
    'scope_limits':[
        'Source reading and lexical/declaration checks do not establish ordinary elaboration or kernel acceptance.',
        'The complete new dependency map had not been produced for this source-review receipt; parent must generate and separately verify it before any launch.',
        'No exact legacy Pop residual, notifier/main/spawn extension, fairness, termination, native identity, old W recurrence or final checker correspondence is accepted.',
        'The old held-entry projection exclusion remains: the new relation targets the frozen refined machine and extended runtime, not an invented old C.Step or W.Step.',
    ],
    'complete_new_map_reviewed':False,
    'compiler_executed':False, 'coqdep_executed':False, 'kernel_executed':False,
    'proof_lock_acquired':False, 'actual_prefix_or_active_Main_accessed':False,
    'main_source_edited_by_reviewer':False,
    'execution_authorization':False, 'ready':False, 'proof_acceptance':False, 'full_port_complete':False,
}
for name,digest in inputs.items():
    need(sha(name) == digest, 'review input changed: '+name)
    need(str(Path(name).resolve(strict=True)) == resolved[name], 'review alias changed: '+name)
path = cloud / 'worker-refined-queue-count-invariant-independent-source-review-v1.json'
save(path,receipt)
Path(__file__).chmod(0o444)
print(json.dumps({'receipt_sha256':sha(path),'source_sha256':expected,
    'contracts':len(matches),'proofs':len(proofs),'pinned_inputs':len(inputs)},indent=2))
