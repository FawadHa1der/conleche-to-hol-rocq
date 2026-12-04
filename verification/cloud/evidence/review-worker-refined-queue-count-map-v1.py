#!/usr/bin/env python3
"""Independent source-only verification of the frozen 1730-module map."""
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
    raise RuntimeError('source-map review forbids subprocesses and proof locks')


subprocess.Popen = forbidden
os.system = forbidden
fcntl.flock = forbidden
ROOT = Path(__file__).resolve().parents[3]
C = ROOT / 'verification/cloud'
E = C / 'evidence/worker-refined-queue-count-source-v1'
checked = {}
resolved = {}


def need(ok, why):
    if not ok:
        raise RuntimeError(why)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def pin(path, expected=None):
    path = Path(path)
    if not path.is_absolute():
        path = ROOT / path
    allowed = (ROOT, Path('/workspace/.proof-native/linux-generated'), Path('/workspace/upstream-con-leche'))
    need(any(path.is_relative_to(base) for base in allowed), 'outside source-only roots: '+str(path))
    target = path.resolve(strict=True)
    need(any(target.is_relative_to(base) for base in allowed), 'resolved input outside source-only roots: '+str(path))
    digest = sha(path)
    if expected is not None:
        need(digest == expected, 'source/hash mismatch: '+str(path))
    need(str(path) not in checked or checked[str(path)] == digest, 'conflicting input pin')
    checked[str(path)] = digest
    resolved[str(path)] = str(target)
    return path


def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, 'duplicate JSON key: '+key)
        result[key] = value
    return result


def read_json(path, expected=None):
    path = pin(path, expected)
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def clean_rocq(text):
    # Independently scan nested comments and doubled-quote strings. Only
    # surviving vernacular text participates in dependency extraction.
    chars = list(text)
    depth = 0
    quoted = False
    index = 0
    while index < len(chars):
        pair = text[index:index+2]
        if depth:
            width = 2 if pair in ('(*', '*)') else 1
            if pair == '(*': depth += 1
            if pair == '*)': depth -= 1
        elif quoted:
            width = 2 if pair == '""' else 1
            if text[index] == '"' and pair != '""': quoted = False
        elif pair == '(*':
            depth = 1
            width = 2
        elif text[index] == '"':
            quoted = True
            width = 1
        else:
            index += 1
            continue
        for offset in range(width):
            if chars[index+offset] != '\n': chars[index+offset] = ' '
        index += width
    need(depth == 0 and not quoted, 'unterminated source lexical construct')
    return ''.join(chars)


def local_imports(text):
    result = set()
    for command in re.split(r'\.(?=\s|$)', clean_rocq(text)):
        tokens = command.split()
        if not tokens:
            continue
        # Constructor names such as `Arguments Load ...` are not vernacular
        # dependency commands. The command head, rather than arbitrary later
        # identifiers, determines this source-only dependency grammar.
        if tokens[0] not in ('From','Require','Load'):
            need(not (tokens[0] in ('Time','Timeout','Fail','Succeed','Redirect')
                      and any(word in ('Require','Load') for word in tokens)),
                 'unsupported wrapped dependency command: '+command[:160])
            continue
        need(len(tokens) >= 5 and tokens[0] == 'From' and tokens[1] in ('ConLeche','Stdlib','Coq')
             and tokens[2] == 'Require' and tokens[3] in ('Import','Export'),
             'unsupported dependency command: '+command[:160])
        if tokens[1] == 'ConLeche':
            need(all(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', token) for token in tokens[4:]),
                 'qualified/unsupported local import')
            result.update(tokens[4:])
    return sorted(result)


plan = read_json(C / 'worker-refined-queue-count-linux-dependencies-v1.json',
    '2d617283d0547eb447e31c58162bfce9f43021ac32f5345e70a408be79e2e127')
pins = read_json(C / 'worker-refined-queue-count-linux-source-pins-v1.json',
    '79ef28f74e94c76712ef728bb9ffa67a002993b45755a4bbb779162a97d2c5a2')
old = read_json(C / 'worker-held-count-interference-linux-dependencies-v1.json',
    'd44f80e8e66cb8b547f9cd8a910ea8d38652dee7300f291bb1b524c00c344faf')
oldpins = read_json(C / 'worker-held-count-interference-linux-source-pins-v1.json',
    '1a5a922e58bdb45ceb8a7a743c1ec2397722f1dfdd66eb56a8995d7a1fd5285d')
modules, order = plan['modules'], plan['order']
new = {'SourceParallelRefinedQueueCore','SourceParallelRefinedQueueCountInvariant'}
need(plan['module_count'] == len(modules) == len(order) == 1730, 'closure size mismatch')
need(len(set(order)) == 1730 and set(order) == set(modules) == set(pins), 'map/order/pin membership mismatch')
need(set(modules)-set(old['modules']) == new, 'unexpected new module')
need(len(old['modules']) == 1728 and order[:-2] == old['order'], 'old order changed')
need(plan['targets'] == old['targets']+['SourceParallelRefinedQueueCore','SourceParallelRefinedQueueCountInvariant'], 'old/new targets changed')
need(all(modules[name] == row and pins[name] == oldpins[name] for name,row in old['modules'].items()), 'old row or pin changed')
need(plan['proof_acceptance'] is False and plan['full_port_complete'] is False, 'provisional map claims acceptance')

positions = {name:index for index,name in enumerate(order)}
paths = {}
edge_count = 0
for name,row in modules.items():
    path = pin(row['path'], row['sha256'])
    need(path.suffix == '.v' and path.stem == name, 'module/source identity mismatch')
    need(pins[name] == row['sha256'], 'complete source pin mismatch')
    parsed = local_imports(path.read_text())
    need(parsed == row['imports'], 'independently parsed imports differ: '+name)
    need(all(dep in modules and positions[dep] < positions[name] for dep in parsed), 'invalid topological order: '+name)
    paths[name] = path
    edge_count += len(parsed)
need(edge_count == 19872, 'edge count differs')
reached = set()
work = list(plan['targets'])
while work:
    name = work.pop()
    if name in reached:
        continue
    need(name in modules, 'missing target dependency')
    reached.add(name)
    work.extend(modules[name]['imports'])
need(reached == set(modules), 'map includes unreachable or missing module')

promotion = read_json(C / 'name-physical-reflag-linux-dependencies-v1.json',
    '5478c9e4ee053625b71e2ca53aaf8c35e3abe597cc05b07625f671c9a485ce78')
promotion_pins = read_json(C / 'name-physical-reflag-linux-source-pins-v1.json',
    '33f4cd56ae3b5cccc179ef02eb81475cff35b022c729ec593716c8e669d35668')
need(len(promotion['modules']) == len(promotion_pins) == 628, 'queued promotion map differs')
for name,row in promotion['modules'].items():
    need(promotion_pins[name] == row['sha256'], 'queued source pin differs')
    pin(row['path'], row['sha256'])

manifest = read_json(E / 'manifest.json', 'bc00c36f07a3dca2b9cca6af8acc2822bef29e19f41cdb2d18e5b9de3ffdf2cd')
for name,digest in manifest['files_sha256'].items():
    pin(name,digest)
preparation = read_json(E / 'source-preparation.json', '4b5a539c2c4be608db65ecf809eb5cdfd135ef76d7d75024ce57c0df920b6108')
for inventory in ('current-source-sha256.json','preserved-inputs-sha256.json'):
    for name,digest in read_json(E / inventory).items():
        pin(name,digest)
statements = read_json(E / 'statement-anchors.json')
statement_count = 0
for module,anchors in statements.items():
    need(module in new, 'unexpected new-source statement module')
    text = paths[module].read_text()
    actual = []
    for match in re.finditer(r'(?m)^(?:Lemma|Theorem)\s+(\w+)\b[\s\S]*?(?=\nProof\.)',text):
        actual.append({'line':text[:match.start()].count('\n')+1,'name':match.group(1),
            'sha256':hashlib.sha256(match.group().encode()).hexdigest(),'statement':match.group()})
    need(actual == anchors, 'new statement anchors differ: '+module)
    statement_count += len(actual)
need(statement_count == 46, 'new helper/main statement count differs')
main_review = read_json(C / 'worker-refined-queue-count-invariant-independent-source-review-v1.json',
    '7e65c88a40d2ca07b7a9c59752f88b1f9c859429156c6719ffeb3be8bf9aff26')
core_review = read_json(C / 'worker-refined-queue-core-parent-source-review-v1.json',
    '943d5a84f55bc5317967d7ddcd69fe9fefc21069386db4469003cab7087ab641')
need(main_review['source_review_pass'] is True and len(main_review['approved_contract_matches']) == 20, 'source review linkage differs')
need(core_review['source_sha256'] == modules['SourceParallelRefinedQueueCore']['sha256'], 'Core parent review linkage differs')
pin(Path(__file__))
for name,digest in checked.items():
    need(sha(name) == digest, 'input changed during map review: '+name)
    need(str(Path(name).resolve(strict=True)) == resolved[name], 'input alias retargeted: '+name)
receipt = {
    'schema':'worker_refined_queue_count_independent_map_review_v1',
    'reviewer':'/root/obligation_audit/queue_count_peer',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source_map_review_pass':True,
    'module_count':1730, 'complete_source_pins':1730, 'independently_parsed_import_edges':19872,
    'new_source_statement_anchors':46, 'new_modules':sorted(new),
    'old1728_rows_pins_targets_order_unchanged':True,
    'queued628_map_pins_and_sources_unchanged':True,
    'exact_unique_topology_and_target_reachability':True,
    'all_freeze_members_and_preservation_inventories_rehashed':True,
    'source_and_parent_core_review_linkage_checked':True,
    'input_files_rehashed_before_and_after':len(checked),
    'input_sha256':checked, 'resolved_input_paths':resolved,
    'source_review_sha256':'7e65c88a40d2ca07b7a9c59752f88b1f9c859429156c6719ffeb3be8bf9aff26',
    'remaining_source_map_blockers':[],
    'scope_limits':[
        'Dependency parsing is source-only and must be reconciled with actual coqdep before building.',
        'Neither this map review nor the separately preserved proof-source review establishes ordinary elaboration or kernel acceptance.',
        'No full native/worker/checker correspondence, notification/main integration, fairness or old W recurrence is accepted.',
    ],
    'compiler_executed':False,'coqdep_executed':False,'kernel_executed':False,
    'proof_lock_acquired':False,'actual_prefix_or_active_Main_accessed':False,
    'source_or_prior_evidence_modified':False,
    'execution_authorization':False,'ready':False,'proof_acceptance':False,'full_port_complete':False,
}
output = C / 'worker-refined-queue-count-independent-map-review-v1.json'
with output.open('x') as handle:
    json.dump(receipt,handle,indent=2,sort_keys=True)
    handle.write('\n')
output.chmod(0o444)
Path(__file__).chmod(0o444)
print(json.dumps({'receipt_sha256':sha(output),'modules':1730,'edges':edge_count,
    'files_rehashed':len(checked)},indent=2))
