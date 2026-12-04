"""Independent source/hash review only; never imports proof/build helpers."""
from pathlib import Path
import ast
import datetime
import hashlib
import json
import re

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
FROZEN = CLOUD / 'evidence/worker-refined-stop-source-v1'
checked = {}

def need(value, message):
    if not value:
        raise ValueError(message)

def read(path, expected=None):
    path = Path(path)
    path = path if path.is_absolute() else ROOT / path
    need(path.is_relative_to(ROOT) or path.is_relative_to(Path('/workspace/.proof-native/linux-generated')) or path == Path('/workspace/upstream-con-leche/ConLeche/Driver/ParInstall.lean'), 'out-of-scope path')
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    need(expected is None or digest == expected, 'hash mismatch: ' + str(path))
    checked[str(path)] = (digest, str(path.resolve()))
    return data

def obj(path, expected=None):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    return json.loads(read(path, expected), object_pairs_hook=pairs)

parser_path = CLOUD / 'evidence/review-worker-recurrent-stop-source-v1.py'
tree = ast.parse(read(parser_path).decode())
functions = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name in ('stripped', 'imports')]
need(len(functions) == 2, 'lexical helper selection')
env = {'re': re, 'need': need}
exec(compile(ast.Module(body=functions, type_ignores=[]), str(parser_path), 'exec'), env)
stripped, imports = env['stripped'], env['imports']

plan = obj(CLOUD / 'worker-refined-stop-linux-dependencies-v1.json', '192adffdf31fca1db7b49a4313a69bca6fbefdfbf60d9a2e7a0dde139823ac77')
pins = obj(CLOUD / 'worker-refined-stop-linux-source-pins-v1.json', '35720559f7f933a0e9f31e23eda08b4047b82f0997b33326722fdf50e8963117')
manifest = obj(FROZEN / 'manifest.json', 'c78701710e9397fe5fdd9dd6f638d7280fa4d457a5db3fc4611689c46da0e7e4')
prep = obj(FROZEN / 'source-preparation.json', '93dc7ba813dc29d6dd2103d4fa83bb8483a8cfefef1e5ce77f1fd0175cb50e02')
for path, digest in manifest['files_sha256'].items():
    read(path, digest)
for filename in ('preserved-inputs-sha256.json', 'current-source-sha256.json'):
    for path, digest in obj(FROZEN / filename).items():
        read(path, digest)
old = obj(CLOUD / 'worker-refined-foundation-linux-dependencies-v1.json', '87aab7df7124cc9f43dbe29e44aebf34bec7c5e9655a11011b746981c84f6dfb')
old_pins = obj(CLOUD / 'worker-refined-foundation-linux-source-pins-v1.json', 'b2bd7b868d03cbd9be3c3c15aac427380a9f95769cbbda0d81532305f5b4759a')
new_module = 'SourceParallelRefinedStopInvariant'
need(set(plan['modules']) == set(old['modules']) | {new_module}, 'module delta')
need(plan['targets'] == old['targets'] + [new_module], 'target delta')
need(plan['order'] == old['order'] + [new_module], 'order delta')
need(len(plan['modules']) == len(set(plan['order'])) == plan['module_count'] == 1727, 'module count')
need(set(plan['modules']) == set(pins) == set(plan['order']), 'complete coverage')
for name, row in old['modules'].items():
    need(plan['modules'][name] == row and pins[name] == old_pins[name], 'old row changed: ' + name)
positions = {name: pos for pos, name in enumerate(plan['order'])}
edges = 0
for name, row in plan['modules'].items():
    data = read(row['path'], row['sha256'])
    need(pins[name] == row['sha256'], 'pin mismatch: ' + name)
    actual = imports(data.decode())
    need(actual == row['imports'], 'import mismatch: ' + name)
    need(all(dep in positions and positions[dep] < positions[name] for dep in actual), 'topology mismatch: ' + name)
    edges += len(actual)
need(edges == 19775, 'edge count')
reached, pending = set(), list(plan['targets'])
while pending:
    name = pending.pop()
    if name not in reached:
        reached.add(name)
        pending.extend(plan['modules'][name]['imports'])
need(reached == set(plan['modules']), 'target reachability')
source = read(ROOT / 'rocq' / (new_module + '.v'), 'fce43e41f24d35f10cf3efb581514a66fc18736d27ad70be7840f26836c3106e').decode()
clean = stripped(source)
need(len(re.findall(r'\bProof\.', clean)) == len(re.findall(r'\bQed\.', clean)) == 23, 'proof/Qed count')
need(not re.search(r'\b(?:Admitted|Axiom|Axioms|Parameter|Parameters|admit|Abort)\b', clean), 'forbidden proof token')
anchors = {}
for match in re.finditer(r'^(?:Theorem|Lemma)\s+(\w+)\b.*?(?=\nProof\.)', source, re.M | re.S):
    statement = match.group(0).strip()
    anchors[match.group(1)] = {'line': source[:match.start()].count('\n') + 1, 'statement': statement, 'statement_sha256': hashlib.sha256(statement.encode()).hexdigest()}
need(anchors == obj(FROZEN / 'statement-anchors.json') and len(anchors) == 23, 'statement anchors')
for data in (plan, manifest, prep):
    need(data['full_port_complete'] is False and data['proof_acceptance'] is False, 'premature acceptance')
for name in ('ready', 'full_all_actor_resource_invariant_proved', 'full_worker_recurrence_proved', 'old_entry_to_C_Step_gap_closed', 'queue_count_notifier_global_closure_proved'):
    need(prep[name] is False, 'overstated scope: ' + name)
for path, (digest, resolved) in checked.copy().items():
    need(str(Path(path).resolve()) == resolved, 'input path changed')
    read(path, digest)

receipt = {
    'schema': 'worker_refined_stop_independent_source_review_v1',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'reviewer': '/root/obligation_audit/store_reflag',
    'status': 'stop_invariant_source_scope_and_complete_map_cleared_actual_elaboration_pending',
    'source_review_pass': True,
    'remaining_source_review_blockers': [],
    'source_sha256': 'fce43e41f24d35f10cf3efb581514a66fc18736d27ad70be7840f26836c3106e',
    'input_sha256': {path: digest for path, (digest, _) in checked.items() if str(CLOUD) in path and not path.endswith('.v') or path.endswith('/ParInstall.lean')},
    'source_map_review': {
        'modules': 1727, 'complete_pins': 1727, 'import_edges': edges,
        'old1726_rows_pins_targets_order_unchanged': True,
        'all_current_source_hashes_match': True,
        'all_local_imports_independently_parsed': True,
        'exact_unique_topology_and_target_reachability': True,
        'all_frozen_manifest_and_preservation_inventory_bytes_rehashed': True,
        'all_input_hashes_and_resolved_paths_rechecked_after': True,
        'files_checked': len(checked),
        'exact_statement_anchors': 23,
        'proof_qed_pairs': 23,
        'real_coqdep_reconciliation': False,
    },
    'source_proof_review': {
        'refined_rule_cases_checked': 16,
        'old_worker_rule_cases_checked': 24,
        'findings': [
            'pending classifies exactly legacy StopWaiting and refined LockedStopPending. Invariant requires physical Get fit there and availability for every other actor, including absent tasks. It does not equate retained values with current values.',
            'updated/unchanged_kind preserve the per-actor classifier with actual own requirements and foreign thread equalities. Invoke obtains Fits Get from the actual Get invocation, and tick derives its own fit from the invariant and preserves all other thread phases.',
            'Locked true, held false entry and recurrent reply transitions leave pending control only after consuming a retained physical reply, which directly supplies availability. Queue/mutex/count/local updates preserve the stop reference and their nonpending classification.',
            'All sixteen exact frozen R.Step cases are covered, including the explicit read_resume rule and the count-tick common-state update. The proof does not change R.Step or assume Invariant after as a transition premise.',
            'OldFits is a pending-only property proved by inspecting the twenty-four actual W.Step cases. stop_invoke uses Await.invoked and stop_tick uses Await.ticked plus the actual StopWaiting premise; other target PCs are nonpending or unchanged. Generic H.history is not used to infer request kind.',
            'No Future hypothesis is needed for pending-only OldFits, including spawn: the spawned Loop is nonpending and foreign reference threads are unchanged. Allocation validity is not inferred from this observation.',
            'old_initialized starts from the actual empty old worker table. embedded_busy proves pointwise classifier equality; embedded_initialized combines old pending fits with the existing S.reachable availability theorem on the same initialized old history.',
            'projection includes exactly the two actual Get-invoke cases and stop tick as H.Step; all other stop projections are exact equality. reference_history composes these operations, and Good is derived independently through H.trace.',
            'initialized_history consumes an actual initialized old W.Runs prefix followed by an actual R.Runs from its embedding. It concludes only this stop invariant and existence of Good, with no final value or completed worker endpoint supplied.',
            'No additional concrete source/elaboration hazard was identified. Source inspection cannot establish that the scripts elaborate or pass kernel auditing.',
        ],
    },
    'scope_limits': [
        'This review covers the new stop-reference slice, not full all-actor queue/count/mutex/record resource closure.',
        'No protected count freshness under all foreign steps, notification provider/synchronization, legacy/main integration, constructive holder schedule or full source recurrence is proved.',
        'The new HE runtime and prior old Entry/Runs-to-C.Step gap retain their independently recorded scope; this invariant does not change them.',
        'No ordinary compiler, actual coqdep, recursive kernel or assumption audit was run for this source.',
        'No active or terminal Main execution evidence was accessed; no fairness or native concurrency correspondence is accepted.',
    ],
    'proof_jobs_started': 0,
    'proof_lock_acquired': False,
    'compiler_executed': False,
    'coqdep_executed': False,
    'kernel_executed': False,
    'active_main_evidence_accessed': False,
    'existing_sources_plans_evidence_modified': False,
    'execution_authorization': False,
    'ready': False,
    'proof_acceptance': False,
    'full_port_complete': False,
}
output = CLOUD / 'worker-refined-stop-independent-source-review-v1.json'
with output.open('x') as stream:
    json.dump(receipt, stream, indent=2, sort_keys=True)
    stream.write('\n')
print(json.dumps({'receipt': str(output), 'sha256': hashlib.sha256(output.read_bytes()).hexdigest(), 'modules': 1727, 'edges': edges, 'files_checked': len(checked)}))
