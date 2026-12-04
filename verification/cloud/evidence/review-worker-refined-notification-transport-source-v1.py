#!/usr/bin/env python3
"""Independent refined-transport source/map review; never runs proof tools."""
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
    raise RuntimeError('source review forbids child processes and proof locks')


subprocess.Popen = forbidden
os.system = forbidden
fcntl.flock = forbidden
ROOT = Path(__file__).resolve().parents[3]
C = ROOT / 'verification/cloud'
E = C / 'evidence/worker-refined-notification-transport-source-v1'
checked = {}
resolved = {}


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def pin(path, expected=None):
    path = Path(path)
    if not path.is_absolute():
        path = ROOT / path
    target = path.resolve(strict=True)
    allowed = (ROOT, Path('/workspace/.proof-native/linux-generated'), Path('/workspace/upstream-con-leche'))
    need(any(path.is_relative_to(base) for base in allowed) and
         any(target.is_relative_to(base) for base in allowed), 'outside source-only roots')
    got = sha(path)
    need(expected is None or got == expected, 'hash mismatch: '+str(path))
    need(str(path) not in checked or checked[str(path)] == got, 'source changed during review')
    checked[str(path)] = got
    resolved[str(path)] = str(target)
    return path


def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, 'duplicate JSON key')
        result[key] = value
    return result


def read_json(path, expected=None):
    return json.loads(pin(path,expected).read_bytes(), object_pairs_hook=unique)


def clean_rocq(text):
    chars = list(text)
    depth = 0
    quoted = False
    index = 0
    while index < len(chars):
        pair = text[index:index+2]
        if quoted:
            width = 2 if pair == '""' else 1
            if text[index] == '"' and pair != '""': quoted = False
        elif text[index] == '"':
            quoted = True
            width = 1
        elif depth:
            width = 2 if pair in ('(*','*)') else 1
            if pair == '(*': depth += 1
            if pair == '*)': depth -= 1
        elif pair == '(*':
            depth = 1
            width = 2
        else:
            index += 1
            continue
        for offset in range(width):
            if chars[index+offset] != '\n': chars[index+offset] = ' '
        index += width
    need(depth == 0 and not quoted, 'unterminated lexical construct')
    return ''.join(chars)


def local_imports(source):
    found = set()
    for command in re.split(r'\.(?=\s|$)', clean_rocq(source)):
        tokens = command.split()
        if not tokens:
            continue
        if tokens[0] not in ('From','Require','Load'):
            need(not(tokens[0] in ('Time','Timeout','Fail','Succeed','Redirect') and
                     any(word in ('Require','Load') for word in tokens)), 'wrapped dependency command')
            continue
        need(len(tokens) >= 5 and tokens[0] == 'From' and tokens[1] in ('ConLeche','Coq','Stdlib') and
             tokens[2] == 'Require' and tokens[3] in ('Import','Export'), 'unsupported dependency command')
        if tokens[1] == 'ConLeche':
            need(all(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', name) for name in tokens[4:]), 'qualified local import')
            found.update(tokens[4:])
    return sorted(found)


plan_sha = 'c90ab5f8b15a91347602c8377cf6a733a49dc86d4d3ae52a382524ffd0f00199'
pins_sha = '5d55e5e95e13c6692ccf1532a442a11a3ef83c80bb5915979257172e0bcc6cec'
plan = read_json(C/'worker-refined-notification-transport-linux-dependencies-v1.json',plan_sha)
pins = read_json(C/'worker-refined-notification-transport-linux-source-pins-v1.json',pins_sha)
old = read_json(C/'worker-refined-queue-count-linux-dependencies-v1.json',
    '2d617283d0547eb447e31c58162bfce9f43021ac32f5345e70a408be79e2e127')
oldpins = read_json(C/'worker-refined-queue-count-linux-source-pins-v1.json',
    '79ef28f74e94c76712ef728bb9ffa67a002993b45755a4bbb779162a97d2c5a2')
names = ['SourceSchedulerQueueActorNotificationTransport','SourceParallelRefinedNotificationTransport']
sources = {names[0]:'a0237fba4df8a26c016d847faf9855742ef193a7e1e722737438bfacb652f8c6',
           names[1]:'7d64ad36fa0be3e82eea00e21bf46f859c68d34ba23c7b832f53e3e53b950d46'}
modules, order = plan['modules'], plan['order']
need(plan['module_count'] == len(modules) == len(order) == len(pins) == 1732, 'module count mismatch')
need(len(set(order)) == 1732 and set(order) == set(modules) == set(pins), 'map membership mismatch')
need(set(modules)-set(old['modules']) == set(names) and len(old['modules']) == 1730, 'unexpected map increment')
need(order == old['order']+names and plan['targets'] == old['targets']+names, 'prior target/order mismatch')
need(all(modules[name] == row and pins[name] == oldpins[name] for name,row in old['modules'].items()), 'prior row/pin changed')
need(plan['proof_acceptance'] is False and plan['full_port_complete'] is False, 'map claims acceptance')
positions = {name:index for index,name in enumerate(order)}
edges = 0
for name,row in modules.items():
    path = pin(row['path'],row['sha256'])
    need(path.stem == name and path.suffix == '.v' and pins[name] == row['sha256'], 'source identity mismatch')
    imports = local_imports(path.read_text())
    need(imports == row['imports'], 'independent import mismatch: '+name)
    need(all(dep in modules and positions[dep] < positions[name] for dep in imports), 'invalid topology')
    edges += len(imports)
need(edges == 19910, 'edge count mismatch')
reached = set()
work = list(plan['targets'])
while work:
    name = work.pop()
    if name in reached:
        continue
    need(name in modules, 'missing target')
    reached.add(name)
    work.extend(modules[name]['imports'])
need(reached == set(modules), 'unreachable or missing module')

promotion = read_json(C/'name-physical-reflag-linux-dependencies-v1.json',
    '5478c9e4ee053625b71e2ca53aaf8c35e3abe597cc05b07625f671c9a485ce78')
promotion_pins = read_json(C/'name-physical-reflag-linux-source-pins-v1.json',
    '33f4cd56ae3b5cccc179ef02eb81475cff35b022c729ec593716c8e669d35668')
need(len(promotion['modules']) == 628 and set(promotion['modules']) == set(promotion_pins), 'queued628 map differs')
for name,row in promotion['modules'].items():
    need(row['sha256'] == promotion_pins[name], 'queued628 pin differs')
    pin(row['path'],row['sha256'])

manifest = read_json(E/'manifest.json','041b9d81915986ca27e52665a81a27c27743fe4b3f7f8a0ad1c152eab7afc752')
for path,digest in manifest['files_sha256'].items():
    pin(path,digest)
prep = read_json(E/'source-preparation.json','86c66ef0e263c80e0b522cf7e17a188f2163dbb62b1dd8c77e6b6baa3778826b')
for inventory in ('current-source-sha256.json','preserved-inputs-sha256.json'):
    entries = read_json(E/inventory)
    if inventory.startswith('preserved'):
        need(len(entries) == 2380, 'preservation count mismatch')
    for path,digest in entries.items():
        pin(path,digest)
anchors = read_json(E/'statement-anchors.json')
need(set(anchors) == set(names), 'statement modules differ')
for name in names:
    source = pin(ROOT/'rocq'/(name+'.v'),sources[name]).read_text()
    actual = []
    for match in re.finditer(r'(?m)^(?:Lemma|Theorem)\s+(\w+)\b[\s\S]*?(?=\nProof\.)',source):
        text = match.group()
        actual.append({'name':match.group(1),'line':source[:match.start()].count('\n')+1,
                       'statement':text,'sha256':hashlib.sha256(text.encode()).hexdigest()})
    need(actual == anchors[name], 'statement anchors differ')
    need(not re.search(r'\b(?:Admitted|admit|Axiom|Axioms|Parameter|Parameters|functional_extensionality)\b',clean_rocq(source)), 'forbidden source shortcut')
    need(not re.search(r'(?m)^Inductive\b',clean_rocq(source)), 'unexpected new execution/data relation')
need([len(anchors[name]) for name in names] == [22,30], 'proof statement counts differ')
interfaces = ['sleeping_iff','wake_one_tasks','wake_all_tasks','wake_one_invariant',
              'wake_all_invariant','notification_frames','stop_fit_transport','finite_notification_choice']
main_by_name = {item['name']:item for item in anchors[names[1]]}
need(read_json(E/'authorized-interface-statements.json') == [main_by_name[name] for name in interfaces], 'public interface anchors differ')
design_review = read_json(C/'worker-refined-notification-independent-source-design-review-v1.json',
    '6b6c0b046e5ffb5fb7784f9fd5f3725467aec01cec39d0cf4d0d400e7e30ddda')
pin(C/'WORKER_REFINED_NOTIFICATION_DESIGN_V1.md','7b1dc1bb9e5947da7c59c5c82530a60a5a2a0467b6551a73a75f35b3efcf8d26')
parent = read_json(C/'worker-notification-helper-parent-source-review-v1.json',
    '5a161fccb795afce77ca98e0643147ded8e7acbae4263cf6c64e4c63aaa819fe')
need(parent['source_scope_cleared'] is True and parent['source']['sha256'] == sources[names[0]], 'helper independent review differs')
for entry in parent['inputs']:
    pin(entry['path'],entry['sha256'])
helper_manifest = read_json(C/'evidence/queue-notification-transport-source-v1/manifest.json',
    '2f9a1c1f48d623bfa868c32560aa759184097645cce118ceb162e929a15878ab')
for path,digest in helper_manifest['files_sha256'].items():
    pin(path,digest)
for key in ('compiler_executed','coqdep_executed','kernel_executed','proof_lock_acquired',
            'execution_authorization','proof_acceptance','full_port_complete','ready',
            'new_Step_or_provider_main_control','old_entry_to_C_Step_gap_closed'):
    need(prep[key] is False, 'preparation has unsupported claim')
pin(Path(__file__))
for path,digest in checked.items():
    need(sha(path) == digest and str(Path(path).resolve(strict=True)) == resolved[path], 'input changed/alias retargeted')

receipt = {
    'schema':'worker_refined_notification_transport_independent_source_review_v1',
    'reviewer':'/root/obligation_audit/queue_count_peer',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source_scope_review_pass':True,'complete_source_map_review_pass':True,
    'independence':'Reviewer authored only the22-proof physical helper, independently source-reviewed by parent in5a161fcc. Parent authored the30-proof refined module independently read in full by this reviewer. Helper self-authorship is not represented as independent review.',
    'source_sha256':sources,'plan_sha256':plan_sha,'source_pins_sha256':pins_sha,
    'frozen_manifest_sha256':'041b9d81915986ca27e52665a81a27c27743fe4b3f7f8a0ad1c152eab7afc752',
    'authorized_interfaces':interfaces,'statement_counts':{'physical_helper':22,'refined_transport':30},
    'interface_findings':{
        'sleeping_iff':'Exhaustive None/all15 legacy/all8 idle TaskFit cases derive exact authoritative Sleeping task; ordinary PopRunning is excluded only via genuine MP.not_sleeping, without assuming exact pop residual.',
        'wake_one_tasks':'Actual M.wake forces selected physical Sleeping, derives task provenance, and updates only that task to Reacquiring with identical origin/timing/range. Owner unchanged, no acquired lock manufactured.',
        'wake_all_tasks':'All sleeping tasks are updated pointwise, nonsleepers retained under existing fit; both task and physical Sleeping absence are immediate conclusions only.',
        'wake_one_invariant':'Selected task uses its previous Returned local and actual new Reacquiring phase. Every other actor uses unchanged task plus concrete G.mutex_frame/G.task_frame, preserving held-reader coherence, count reply, protection and separate false-stop reply.',
        'wake_all_invariant':'Constructive phase discrimination updates every actual sleeper; nonsleepers retain their exact physical phase via MF.notified_all and concrete G.ActorFrame. Shared queue preservation uses independently reviewed global rebase without selected Returned actor or AM.Valid.',
        'notification_frames':'All19 fields are literal setter equations, including full outer stop, separate Body.waiting/Body.mutex, all queue locals, routing/records, references, queue/active/transaction, promises/installer states/pending and runtime/origin/drain/main fields.',
        'stop_fit_transport':'wake_task preserves stop pending classifier since Sleeping/Reacquiring both nonpending. Full reference unchanged. Arbitrary supplied mutex occurs only in this stop-fit theorem; no queue validity or physical execution follows for that arbitrary state.',
        'finite_notification_choice':'FM.notify uses existing finite support. Nonempty branch derives real wake and exact task/invariant result; empty branch gives all-actor no-sleepers and pointwise task/thread identity, without functional extensionality or consuming a source notification.',
    },
    'scope_limits':[
        'No new execution constructor, source-selected provider, Main control, completed-call premise or stronger initialized endpoint premise.',
        'Raw physical projection does not authorize a notifier; ignored NotifyAll helper actor0 is not a source-main event.',
        'Source-selected release/defer/stop entry, actor0 main queue/Swap classifiers, enclosing commit/catch/report/install paths and exact old Pop residual remain open.',
        'The old E.branch/IdleRead.enter-to-C.Step gap is preserved. No whole Entry/Runs projection, old W recurrence, wait return, fairness, native identity or full-port correspondence accepted.',
        'Import analysis and source proof review do not establish ordinary elaboration, actual coqdep agreement, recursive kernel acceptance or assumption audit.',
    ],
    'blocking_findings':[],
    'module_count':1732,'independently_parsed_import_edges':19910,'complete_pins':1732,
    'old1730_rows_order_targets_pins_unchanged':True,'queued628_source_map_and_pins_unchanged':True,
    'exact_topology_and_target_reachability_checked':True,
    'all_manifest_members_and2380_preserved_inputs_rehashed':True,
    'all52_statement_and8_interface_anchors_matched':True,
    'input_files_rehashed_before_and_after':len(checked),'input_sha256':checked,'resolved_input_paths':resolved,
    'compiler_executed':False,'coqdep_executed':False,'kernel_executed':False,'proof_lock_acquired':False,
    'active_Main_or_actual_prefix_accessed':False,'prior_source_or_evidence_modified':False,
    'ready':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
}
output = C/'worker-refined-notification-transport-independent-source-review-v1.json'
with output.open('x') as stream:
    json.dump(receipt,stream,indent=2,sort_keys=True)
    stream.write('\n')
output.chmod(0o444)
Path(__file__).chmod(0o444)
print(json.dumps({'receipt':str(output),'sha256':sha(output),'inputs':len(checked),
                  'modules':1732,'edges':edges,'statements':52},indent=2))
