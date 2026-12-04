"""Read/hash/source review only. No proof, build, process or lock helpers."""
from pathlib import Path
import ast
import datetime
import hashlib
import json
import re

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
FROZEN = CLOUD / 'evidence/worker-refined-foundation-source-v1'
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
    need(expected is None or expected == digest, 'hash differs: ' + str(path))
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

# Reuse only the independent lexical functions from the earlier reviewer.
# No top-level code, receipt writer, preparer or compiler helper is imported.
parser_path = CLOUD / 'evidence/review-worker-recurrent-stop-source-v1.py'
parser_tree = ast.parse(read(parser_path).decode())
functions = [node for node in parser_tree.body if isinstance(node, ast.FunctionDef) and node.name in ('stripped', 'imports')]
need(len(functions) == 2, 'parser function selection')
parser_env = {'re': re, 'need': need}
exec(compile(ast.Module(body=functions, type_ignores=[]), str(parser_path), 'exec'), parser_env)
stripped, imports = parser_env['stripped'], parser_env['imports']

plan = obj(CLOUD / 'worker-refined-foundation-linux-dependencies-v1.json', '87aab7df7124cc9f43dbe29e44aebf34bec7c5e9655a11011b746981c84f6dfb')
pins = obj(CLOUD / 'worker-refined-foundation-linux-source-pins-v1.json', 'b2bd7b868d03cbd9be3c3c15aac427380a9f95769cbbda0d81532305f5b4759a')
manifest = obj(FROZEN / 'manifest.json', '081da6253325ca558c39ffaaacaf6428c48bfdc3fa41fcf7819c74c20d2a342d')
prep = obj(FROZEN / 'source-preparation.json', '69ebae0b21801a1fc4569774c70839fdc8571a1ab60ba27b73cc0ad586a1f2a9')
for name, digest in manifest['files_sha256'].items():
    read(name, digest)
for filename in ('preserved-inputs-sha256.json', 'current-source-sha256.json'):
    for name, digest in obj(FROZEN / filename).items():
        read(name, digest)
old = obj(CLOUD / 'worker-recurrent-stop-linux-dependencies-v1.json', '7a06b76986ba73c5649c170e8fc4dc0d8b5549a463fbcd59b609339fd78fa100')
old_pins = obj(CLOUD / 'worker-recurrent-stop-linux-source-pins-v1.json', '080bc47598e1c8fb27a7664fd4f456f7f79d4896815a53f2eaaa8e68986c5277')
new_sources = {
    'SourceParallelHeldEntryRuntime': '7548a7f8c81a237223d95d8831b4c363718b7b0a3efb03ee588d386743e398f3',
    'SourceParallelWorkerRefinedFoundation': 'd757ca16717ccbc3231bbf42156f20ed39eee84f15049c4187141201e8993828',
}
need(set(plan['modules']) == set(old['modules']) | set(new_sources), 'unexpected source delta')
need(plan['targets'] == old['targets'] + list(new_sources), 'unexpected targets')
need(plan['order'] == old['order'] + list(new_sources), 'unexpected order')
need(set(plan['modules']) == set(pins) == set(plan['order']), 'incomplete source map')
need(len(plan['modules']) == len(set(plan['order'])) == plan['module_count'] == 1726, 'module count')
for name, row in old['modules'].items():
    need(plan['modules'][name] == row and pins[name] == old_pins[name], 'old row modified: ' + name)
positions = {name: pos for pos, name in enumerate(plan['order'])}
edge_count = 0
for name, row in plan['modules'].items():
    data = read(row['path'], row['sha256'])
    need(pins[name] == row['sha256'], 'pin differs: ' + name)
    actual = imports(data.decode())
    need(actual == row['imports'], 'imports differ: ' + name)
    edge_count += len(actual)
    need(all(dep in positions and positions[dep] < positions[name] for dep in actual), 'topology differs: ' + name)
need(edge_count == 19764, 'edge count')
reached, pending = set(), list(plan['targets'])
while pending:
    name = pending.pop()
    if name not in reached:
        reached.add(name)
        pending.extend(plan['modules'][name]['imports'])
need(reached == set(plan['modules']), 'target reachability')

anchors = obj(FROZEN / 'statement-anchors.json')
proof_counts = {}
for name, digest in new_sources.items():
    text = read(ROOT / 'rocq' / (name + '.v'), digest).decode()
    clean = stripped(text)
    proof_counts[name] = len(re.findall(r'\bProof\.', clean))
    need(proof_counts[name] == len(re.findall(r'\bQed\.', clean)), 'unclosed proof')
    need(not re.search(r'\b(?:Admitted|Axiom|Axioms|Parameter|Parameters|admit|Abort)\b', clean), 'forbidden proof-source token')
    actual_anchors = {}
    for match in re.finditer(r'^(?:Theorem|Lemma)\s+(\w+)\b.*?(?=\nProof\.)', text, re.M | re.S):
        statement = match.group(0).strip()
        actual_anchors[match.group(1)] = {'line': text[:match.start()].count('\n') + 1, 'statement': statement, 'statement_sha256': hashlib.sha256(statement.encode()).hexdigest()}
    need(actual_anchors == anchors[name], 'statement anchor mismatch: ' + name)
    if name == 'SourceParallelWorkerRefinedFoundation':
        rules = clean.split('Inductive Step:State->nat->State->Prop:=', 1)[1].split('Inductive Runs:', 1)[0]
        rule_names = re.findall(r'^\s*\|(\w+):', rules, re.M)
        need(len(rule_names) == 16 and 'read_resume' in rule_names, 'missing operational rule')
need(proof_counts == {'SourceParallelHeldEntryRuntime': 11, 'SourceParallelWorkerRefinedFoundation': 26}, 'proof counts')
for data in (plan, manifest, prep):
    need(data['full_port_complete'] is False and data['proof_acceptance'] is False, 'premature acceptance')
for name in ('ready', 'full_literal_loop_implemented', 'global_all_actor_invariant_proved', 'global_mixed_step_preservation_proved', 'legacy_prefix_execution_embedding_proved', 'notification_providers_implemented', 'old_entry_to_C_Step_gap_closed'):
    need(prep[name] is False, 'overstated foundation scope: ' + name)
for name, (digest, resolved) in checked.copy().items():
    need(str(Path(name).resolve()) == resolved, 'input alias changed during review')
    read(name, digest)

receipt = {
    'schema': 'worker_refined_foundation_independent_source_review_v1',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'reviewer': '/root/obligation_audit/store_reflag',
    'status': 'foundation_source_scope_and_complete_map_review_cleared_actual_elaboration_pending',
    'source_review_pass': True,
    'remaining_source_review_blockers': [],
    'source_sha256': new_sources,
    'input_sha256': {name: digest for name, (digest, _) in checked.items() if str(CLOUD) in name and not name.endswith('.v') or name.endswith('/ParInstall.lean')},
    'source_map_review': {
        'modules': 1726, 'complete_pins': 1726, 'import_edges': edge_count,
        'old1724_rows_targets_order_pins_unchanged': True,
        'all_current_source_hashes_match': True,
        'all_local_imports_independently_parsed': True,
        'exact_unique_topology_and_target_reachability': True,
        'prior1722_1723_1724_628_preservation_inventories_rehashed': True,
        'all_frozen_manifest_files_rehashed': True,
        'all_inputs_hash_and_resolved_paths_rechecked_after': True,
        'files_checked': len(checked),
        'proof_qed_pairs': proof_counts,
        'exact_statement_anchors': 37,
        'refined_step_constructors': rule_names,
        'real_coqdep_reconciliation': False,
    },
    'resolved_prefreeze_findings': [
        'Initial read_local excluded PendingRead and therefore excluded resume as well as ticks. The final explicit read_resume rule checks the exact pending local and retained reply and selects ResumeRead; the corresponding caller projection covers it.',
        'Potential erased W.State inference ambiguity was avoided by explicitly binding legacy_view s and actor in both HE.held_entry uses and E.idle_physical.',
    ],
    'mathematical_source_findings': [
        'HE.Ready requires a retained false stop reply, returned queue local, Held and no transaction. It is a runtime admissibility guard; source-PC selection and historical freshness are not claimed from this static predicate alone.',
        'HE.entered changes the selected queue-local residual on the same physical/shared state. Selected/other/common/outer/shared frames match the actual setters. It is never claimed equal to the old common caller.',
        'HE.pending_frame is definitionally sound: CallerScheduler.project contains publication records and pending calls, while IdleRead.enter leaves shared/routing/records and pending untouched. It is strictly weaker than whole caller equality.',
        'HE.entered_invariant uses E.count_entry from E.Locked. HE.pending_step/history preserve only the existing record-pending invariant, not blanket ordinary queue protocol during the exceptional reader.',
        'The refined state has one authoritative task table and a computed legacy_view. Embedded task agreement is pointwise and introduces no functional extensionality axiom.',
        'All sixteen rules inspect concrete refined task phases; there is no generic W.Step, C.Step, arbitrary notifier, callback or completed-call transition. Main/spawn and remaining legacy execution are absent rather than implicitly authorized.',
        'Stop ticks name the actual executing actor and require pending-stop classification and Get fit. Count ticks name the actual count actor and concrete observe_count. Generic read_local excludes PendingRead so foreign ticks cannot hide under the selected reader; explicit read_resume supplies the legitimate pending-to-resume path.',
        'Locked true and nonzero-count cases select unlock. Actual unlock rejoins Legacy StopBegin; recurrent invoke/reply consume a new physical reference call and select Returning/PopBoundary. No old W.Step out of WaitBoundary is asserted.',
        'Sleeping is constructible by actual M.wait, but no rule constructs a notification or reaches Reacquiring from Sleeping. The reacquire constructor is conditional on an already-present phase; no closed wake path follows.',
        'Acquisition/locked-frame/selected-entry facts use existing concrete invariants and primitive results. They are local facts, not a proof that every reachable mixed state satisfies all guards or global invariants.',
        'extended_or_local handles every constructor through a C primitive, explicit HE entry, or real common-state equality. extended_history targets only the new HE.Trace. It does not close whole old E/F Runs to C.Trace or W.Runs correspondence.',
        'The scope note accurately retains coarse CountPending authorization, future local/PC consistency and held-value coherence, foreign scheduling, global preservation, notifications, main/legacy integration and full nextReady as open obligations.',
    ],
    'scope_limits': [
        'Source review only: ordinary elaboration, actual dependency reconciliation, recursive kernel audit and assumption evidence are pending.',
        'No full all-actor invariant, initialization/preservation theorem, legacy-prefix execution embedding or fresh-reply history theorem is established.',
        'Static retained replies and coarse CountPending guards require the stated future global source/local correspondence; no arbitrary-interference current-count equality follows.',
        'The new extended runtime entry is an explicit semantic addition and does not retroactively prove the old seven-target entry-to-C.Step gap.',
        'No source-authorized notification provider, complete wait-resume cycle, full nextReady, final worker return, fairness or native identity is established.',
        'No active or terminal Main execution evidence was read; this review does not audit any actual proof run.',
    ],
    'proof_jobs_started': 0,
    'compiler_executed': False,
    'coqdep_executed': False,
    'kernel_executed': False,
    'proof_lock_acquired': False,
    'active_main_evidence_accessed': False,
    'existing_sources_plans_evidence_modified': False,
    'execution_authorization': False,
    'ready': False,
    'proof_acceptance': False,
    'full_port_complete': False,
}
output = CLOUD / 'worker-refined-foundation-independent-source-review-v1.json'
with output.open('x') as stream:
    json.dump(receipt, stream, indent=2, sort_keys=True)
    stream.write('\n')
print(json.dumps({'receipt': str(output), 'sha256': hashlib.sha256(output.read_bytes()).hexdigest(), 'files_checked': len(checked), 'modules': 1726, 'edges': edge_count}))
