"""Pure source/hash review; never imports or executes proof/build helpers."""
from pathlib import Path
import datetime
import hashlib
import json
import re

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
FROZEN = CLOUD / 'evidence/worker-recurrent-stop-source-v1'
checked = {}

def need(condition, message):
    if not condition:
        raise ValueError(message)

def read(path, expected=None):
    path = Path(path)
    if not path.is_absolute():
        path = ROOT / path
    need(path.is_relative_to(ROOT) or path.is_relative_to(Path('/workspace/.proof-native/linux-generated')) or path == Path('/workspace/upstream-con-leche/ConLeche/Driver/ParInstall.lean'), 'out-of-scope path: ' + str(path))
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    need(expected is None or digest == expected, 'hash mismatch: ' + str(path))
    checked[str(path)] = (digest, str(path.resolve()))
    return data

def obj(path, expected=None):
    def pairs(rows):
        out = {}
        for key, value in rows:
            need(key not in out, 'duplicate JSON key')
            out[key] = value
        return out
    return json.loads(read(path, expected), object_pairs_hook=pairs)

def stripped(text):
    """Independently remove nested comments and doubled-quote strings."""
    out = list(text)
    depth = 0
    string = False
    pos = 0
    while pos < len(text):
        pair = text[pos:pos+2]
        if depth:
            if pair == '(*':
                depth += 1
                out[pos:pos+2] = '  '
                pos += 2
            elif pair == '*)':
                depth -= 1
                out[pos:pos+2] = '  '
                pos += 2
            else:
                out[pos] = '\n' if text[pos] == '\n' else ' '
                pos += 1
        elif string:
            if pair == '""':
                out[pos:pos+2] = '  '
                pos += 2
            else:
                string = text[pos] != '"'
                out[pos] = '\n' if text[pos] == '\n' else ' '
                pos += 1
        elif pair == '(*':
            depth = 1
            out[pos:pos+2] = '  '
            pos += 2
        elif text[pos] == '"':
            string = True
            out[pos] = ' '
            pos += 1
        else:
            pos += 1
    need(not depth and not string, 'unterminated comment/string')
    return ''.join(out)

def imports(text):
    rows = set()
    for command in re.split(r'\.(?=\s|$)', stripped(text)):
        command = command.strip()
        if not re.match(r'(?:From\s+\S+\s+Require|Require|Load)\b', command):
            continue
        found = re.fullmatch(r'(?:From\s+(\S+)\s+)?Require\s+(?:Import|Export)\s+([\w.\s]+)', command)
        need(found is not None, 'unsupported dependency command: ' + command[:160])
        namespace, names = found.groups()
        if namespace == 'ConLeche':
            for name in names.split():
                need(re.fullmatch(r'\w+', name) is not None, 'unexpected qualified local import')
                rows.add(name)
        else:
            need(namespace in ('Stdlib', 'Coq'), 'unclassified import: ' + command[:160])
    return sorted(rows)

source = ROOT / 'rocq/SourceParallelWorkerRecurrentStopPhases.v'
source_text = read(source, '4decc0315445ed1a390481c9eb6fca751670941ccd18695c61d564934e7de2bd').decode()
plan = obj(CLOUD / 'worker-recurrent-stop-linux-dependencies-v1.json', '7a06b76986ba73c5649c170e8fc4dc0d8b5549a463fbcd59b609339fd78fa100')
pins = obj(CLOUD / 'worker-recurrent-stop-linux-source-pins-v1.json', '080bc47598e1c8fb27a7664fd4f456f7f79d4896815a53f2eaaa8e68986c5277')
manifest = obj(FROZEN / 'manifest.json', '33689cb21b6886adb85806bc94847b471df8904c3293c078baa105a337205e3a')
preparation = obj(FROZEN / 'source-preparation.json', '151e18827d35d7a4fa4a9e406fb0237c4a943da5100a6f408087a52a50557033')
for name, digest in manifest['files_sha256'].items():
    read(name, digest)
for filename in ('preserved-inputs-sha256.json', 'current-source-sha256.json'):
    for name, digest in obj(FROZEN / filename).items():
        read(name, digest)
old_plan = obj(CLOUD / 'worker-wait-resume-linux-dependencies-v1.json', 'e735f8b404aa7b515c23def4855d09ef25d4e2ee63cca1483f4a85832f26e3e2')
old_pins = obj(CLOUD / 'worker-wait-resume-linux-source-pins-v1.json', '27e1363fbb57f013bec8b808288c4f07669b530072004be0c416aa6e4a85e0ed')
new_name = 'SourceParallelWorkerRecurrentStopPhases'
need(set(plan['modules']) == set(old_plan['modules']) | {new_name}, 'module delta')
need(plan['targets'] == old_plan['targets'] + [new_name], 'target delta')
need(plan['order'] == old_plan['order'] + [new_name], 'order delta')
for name, row in old_plan['modules'].items():
    need(plan['modules'][name] == row and pins[name] == old_pins[name], 'old source row changed: ' + name)
need(len(plan['modules']) == len(pins) == plan['module_count'] == 1724, 'module count')
need(set(pins) == set(plan['modules']) == set(plan['order']), 'complete key coverage')
need(len(set(plan['order'])) == len(plan['order']), 'duplicate module order')
positions = {name: pos for pos, name in enumerate(plan['order'])}
edges = 0
for name, row in plan['modules'].items():
    data = read(row['path'], row['sha256'])
    need(pins[name] == row['sha256'], 'source pin mismatch')
    actual = imports(data.decode())
    need(actual == row['imports'], 'import mismatch: ' + name)
    edges += len(actual)
    need(all(dep in positions and positions[dep] < positions[name] for dep in actual), 'dependency topology: ' + name)
need(edges == 19712, 'edge count')
reached = set()
pending = list(plan['targets'])
while pending:
    name = pending.pop()
    if name not in reached:
        reached.add(name)
        pending.extend(plan['modules'][name]['imports'])
need(reached == set(plan['modules']), 'extraneous or missing reachable source')
clean = stripped(source_text)
need(len(re.findall(r'\bProof\.', clean)) == len(re.findall(r'\bQed\.', clean)) == 17, 'proof/Qed count')
need(not re.search(r'\b(?:Admitted|Axiom|Axioms|Parameter|Parameters|admit|Abort)\b', clean), 'forbidden proof-source token')
anchors = obj(FROZEN / 'statement-anchors.json')
actual_anchors = {}
for match in re.finditer(r'^(?:Theorem|Lemma)\s+(\w+)\b.*?(?=\nProof\.)', source_text, re.M | re.S):
    statement = match.group(0).strip()
    actual_anchors[match.group(1)] = {'line': source_text[:match.start()].count('\n') + 1, 'statement': statement, 'statement_sha256': hashlib.sha256(statement.encode()).hexdigest()}
need(actual_anchors == anchors and len(anchors) == 17, 'statement anchor mismatch')
for value in (plan, manifest, preparation):
    need(value['full_port_complete'] is False and value['proof_acceptance'] is False, 'premature acceptance')
need(preparation['ready'] is False, 'premature readiness')
for name, (digest, resolved) in checked.copy().items():
    need(str(Path(name).resolve()) == resolved, 'path changed during review')
    read(name, digest)

receipt = {
    'schema': 'worker_recurrent_stop_independent_source_review_v1',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'reviewer': '/root/obligation_audit/store_reflag',
    'source_review_pass': True,
    'status': 'source_scope_and_complete_map_review_cleared_actual_elaboration_pending',
    'remaining_source_review_blockers': [],
    'source_map_review': {
        'modules': 1724, 'complete_pins': 1724, 'import_edges': edges,
        'new_direct_imports': len(plan['modules'][new_name]['imports']),
        'prior1723_rows_pins_targets_order_unchanged': True,
        'all_current_source_bytes_match': True,
        'all_imports_independently_parsed': True,
        'complete_unique_topological_order_and_exact_target_reachability': True,
        'frozen_manifest_files_checked': len(manifest['files_sha256']),
        'preservation_maps_rehashed': True,
        'hash_and_resolved_paths_rechecked_after_review': True,
        'files_rehashed': len(checked),
        'parser_method': 'Independent nested-comment/doubled-string removal, vernacular command split, supported local Require Import/Export collection; unsupported Require/Load rejected.',
        'actual_coqdep_performed': False,
    },
    'statement_anchors_sha256': preparation['statement_anchors_sha256'],
    'source_bindings_sha256': {name: value[0] for name, value in checked.items() if name == str(source) or (str(CLOUD) in name and not name.endswith('.v')) or name.endswith('/ParInstall.lean')},
    'mathematical_source_findings': [
        'Only Z.StopAgain embeds as StopBegin; the identical W.State and worker table are retained. Existing W.Step has no selected-worker transition out of WaitBoundary. Actor-zero global constructors prevent stating an unconditional no-step lemma without worker/main separation.',
        'complete reuses G.complete on current Good and Available, extracts actual invocation/ticks/retained reply, and constructs invocation plus at most five ticks plus branch: at most seven overlay steps.',
        'prior_call_resources derives Good from G.actual and H.trace and Available from that same call\'s retained reply; it supplies no old/current-value equality or independent read endpoint.',
        'resume_reference projects the exact stop-reference conjunct from Z.frames and composes it along the finite supplied resume trace. Count and decision setters also preserve that exact reference.',
        'initialized_after_wait derives the earlier mutex/stop interval from E.initialized_ordered and the count interval from D.complete_decision. F.queue_twice proves the exact nested setter shape; original-memory reference Good and actual G.Call transfer definitionally across mutex setters.',
        'The false-stop/zero-count specialization derives Z.Sleeping resources through zero_decision_resources, then takes an actual finite Z.Runs to StopAgain as premise and constructs the NEW Get/branch as conclusion.',
        'control_step stutters for invoke/ticks and emits precisely ReadStop answer at reply, matching NC.Stop to Returned None or Pop. The actual new reply remains existential and may differ from the old false reply.',
        'caller projects actual reference operations to C.stopping and branches to physical equality; actual_call uses stop_lift to construct a RuntimeMachine.Trace on the same common state. Both preserve non-stop fields; no old W.Step recurrence is asserted.',
        'No specific source elaboration hazard was found in the inspected complete, prior_call_resources, resume_reference, initialized setter composition, or existing helper argument orders; actual elaboration remains untested.',
    ],
    'upstream_scope': {
        'source': '/workspace/upstream-con-leche/ConLeche/Driver/ParInstall.lean',
        'sha256': '81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787',
        'lines': [552, 553, 564, 565],
        'reviewed': 'After unlock, the recursive nextReady call performs a fresh stop.get; true returns none with the retained lo/hi, false reaches pop. Scope note matches the conditional formal statements.'
    },
    'scope_limits': [
        'Source inspection only; no compilation, coqdep, recursive kernel or assumption audit was performed.',
        'The seven-step bound covers only the new chosen finite read schedule, not notification, reacquisition, arbitrary interference, or whole worker progress.',
        'The supplied Z.Runs preserves the existing conditional notification/acquisition scope and excludes unmodeled external steps.',
        'A foreign held writer may advance during Get progress. No equality with invocation value, old reply, or later current shared state is claimed.',
        'Physical reference primitives and local overlay control do not establish foreign outer-PC authorization or old W.Step recurrence.',
        'True locked-stop and nonzero-count return paths, subsequent pop, full nextReady recursion, fairness and native implementation correspondence remain separate obligations.',
        'This is not a new mathematical review of every dependency or a review of active Main execution evidence.'
    ],
    'proof_qed_pairs': 17,
    'active_main_build_evidence_inspected': False,
    'proof_jobs_started': 0,
    'compiler_executed': False,
    'coqdep_executed': False,
    'kernel_executed': False,
    'proof_lock_acquired': False,
    'source_files_modified': False,
    'existing_plans_or_evidence_modified': False,
    'execution_authorization': False,
    'ready': False,
    'proof_acceptance': False,
    'full_port_complete': False,
}
output = CLOUD / 'worker-recurrent-stop-independent-source-review-v1.json'
with output.open('x') as stream:
    json.dump(receipt, stream, indent=2, sort_keys=True)
    stream.write('\n')
print(json.dumps({'receipt': str(output), 'sha256': hashlib.sha256(output.read_bytes()).hexdigest(), 'files_checked': len(checked), 'modules': 1724, 'edges': edges}))
