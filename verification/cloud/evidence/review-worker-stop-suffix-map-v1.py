#!/usr/bin/env python3
"""Independent, read-only source-map checks; no proof or execution evidence reads."""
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
    raise RuntimeError('child processes and proof locks forbidden')


subprocess.Popen = forbidden
os.system = forbidden
fcntl.flock = forbidden
ROOT = Path(__file__).resolve().parents[3]
C = ROOT / 'verification/cloud'
E = C / 'evidence/worker-stop-suffix-source-v1'
checked, resolved = {}, {}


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
    allowed = (ROOT, Path('/workspace/.proof-native/linux-generated'))
    need(any(path.is_relative_to(base) for base in allowed) and
         any(target.is_relative_to(base) for base in allowed), 'outside source-only roots: '+str(path))
    if path.is_relative_to(allowed[1]):
        need(path.suffix == '.v' and target.suffix == '.v', 'generated source only')
    got = sha(path)
    need(expected is None or got == expected, 'hash mismatch: '+str(path))
    need(str(path) not in checked or checked[str(path)] == got, 'input changed: '+str(path))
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
    return json.loads(pin(path, expected).read_bytes(), object_pairs_hook=unique)


def clean_rocq(text):
    chars, depth, quoted, index = list(text), 0, False, 0
    while index < len(chars):
        pair = text[index:index+2]
        if quoted:
            width = 2 if pair == '""' else 1
            if text[index] == '"' and pair != '""':
                quoted = False
        elif text[index] == '"':
            quoted, width = True, 1
        elif depth:
            width = 2 if pair in ('(*', '*)') else 1
            if pair == '(*':
                depth += 1
            if pair == '*)':
                depth -= 1
        elif pair == '(*':
            depth, width = 1, 2
        else:
            index += 1
            continue
        for offset in range(width):
            if chars[index+offset] != '\n':
                chars[index+offset] = ' '
        index += width
    need(depth == 0 and not quoted, 'unterminated lexical construct')
    return ''.join(chars)


def local_imports(source):
    found = set()
    for command in re.split(r'\.(?=\s|$)', clean_rocq(source)):
        tokens = command.split()
        if not tokens:
            continue
        if tokens[0] not in ('From', 'Require', 'Load'):
            need(not(tokens[0] in ('Time', 'Timeout', 'Fail', 'Succeed', 'Redirect') and
                     any(word in ('Require', 'Load') for word in tokens)), 'wrapped dependency command')
            continue
        need(len(tokens) >= 5 and tokens[0] == 'From' and tokens[1] in ('ConLeche', 'Coq', 'Stdlib') and
             tokens[2] == 'Require' and tokens[3] in ('Import', 'Export'), 'unsupported dependency command')
        if tokens[1] == 'ConLeche':
            need(all(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', name) for name in tokens[4:]), 'qualified local import')
            found.update(tokens[4:])
    return sorted(found)


def verify_plan(plan, pins, count, edge_count, current_overrides=None):
    current_overrides = current_overrides or {}
    modules, order = plan['modules'], plan['order']
    need(plan['module_count'] == len(modules) == len(order) == len(pins) == count, 'module count mismatch')
    need(len(set(order)) == count and set(order) == set(modules) == set(pins), 'map membership mismatch')
    positions, edges, sources = {name:i for i,name in enumerate(order)}, 0, {}
    for name,row in modules.items():
        path = pin(row['path'], current_overrides.get(name, row['sha256']))
        need(path.stem == name and path.suffix == '.v' and pins[name] == row['sha256'], 'source identity mismatch')
        imports = local_imports(path.read_text())
        need(imports == row['imports'], 'independent import mismatch: '+name)
        need(all(dep in modules and positions[dep] < positions[name] for dep in imports), 'invalid topology')
        sources[str(path)] = row['sha256']
        edges += len(imports)
    need(edges == edge_count, 'edge count mismatch')
    reached, work = set(), list(plan['targets'])
    while work:
        name = work.pop()
        if name in reached:
            continue
        need(name in modules, 'missing target')
        reached.add(name)
        work.extend(modules[name]['imports'])
    need(reached == set(modules), 'unreachable or missing module')
    return sources


plan_sha = '63f36e8f8fa7195a0f95a03506689205efa83d6c6e6b7b8d8dd1da7fa06bb1dd'
pins_sha = '2f0c0dfea53d8ef7f7b201180475cbca9f44e15d7950d34df415f12667015566'
manifest_sha = '40501cd9f9f5dfd61d11fbf5016d7fd6a196e22cfaef86093ec687a0c23afc70'
prep_sha = 'da778a2ccf71ec8a0f89e209e4c40f83924744a8b87e00849239f9228bec6918'
source_review_sha = '93290d354bd2ece56ba2bb6d108f5a5dba7b6e185f367f7c831d044e8094065e'
repair_review_sha = 'c4856b37ef0dfbc2d36d3423b80ee7a91e3a00014bf7194d21d355c4f6d3f2a3'
plan = read_json(C/'worker-stop-suffix-linux-dependencies-v1.json', plan_sha)
pins = read_json(C/'worker-stop-suffix-linux-source-pins-v1.json', pins_sha)
old = read_json(C/'worker-refined-notification-transport-linux-dependencies-v1.json',
                'c90ab5f8b15a91347602c8377cf6a733a49dc86d4d3ae52a382524ffd0f00199')
oldpins = read_json(C/'worker-refined-notification-transport-linux-source-pins-v1.json',
                    '5d55e5e95e13c6692ccf1532a442a11a3ef83c80bb5915979257172e0bcc6cec')
sources = {
 'SourceParallelRefinedMainQueueInvariant':'6d6276d4e75b17682c93feb6a74ebda50b91e59b7df2615a6432eaf5ed11ef22',
 'SourceParallelRefinedStopWorkerFrames':'c505614ec2efe7c975e80b8130f805a1bb3b77de5457d9b877b56973cf042ee9',
 'SourceParallelWorkerStopSuffix':'704418882aaf4373c9573e195776bc39ef378dfd156d7ad918c9ba9868252233',
 'SourceParallelWorkerStopSuffixInvariant':'34fe9b7f42221ff55f401c7b353eb4fadd80b07a2fdd0aeb24c3b3c387313648'}
names = list(sources)
exception = 'SourceParallelWorkerQueueMutexAvailability'
old_sha = 'fb07e024922de49bbb5a14d7a76cb87bb44902ebb277e2e37d4b7b05915a53e4'
new_sha = 'a0cd01bf4a4a17b8cb6295ea0b54e0ad6cb5cf764c511c9fc7e44f239466f4da'
need(len(old['modules']) == len(oldpins) == 1732 and set(old['modules']) == set(oldpins), 'old map membership mismatch')
need(set(plan['modules'])-set(old['modules']) == set(names), 'unexpected additions')
need(plan['order'] == old['order']+names and plan['targets'] == old['targets']+names, 'old order/targets not exact prefix')
for name,row in old['modules'].items():
    expected = dict(row)
    need(row['sha256'] == oldpins[name], 'old row/pin mismatch')
    if name == exception:
        need(row['sha256'] == old_sha, 'old exception pin differs')
        expected['sha256'] = new_sha
    need(plan['modules'][name] == expected and pins[name] == expected['sha256'], 'unexpected old-row change: '+name)
need(all(plan['modules'][name]['sha256'] == digest for name,digest in sources.items()), 'new source pins differ')
need(plan['proof_acceptance'] is False and plan['full_port_complete'] is False, 'map acceptance claim')
current_sources = verify_plan(plan, pins, 1736, 19979)
promotion = read_json(C/'name-physical-reflag-linux-dependencies-v1.json',
                      '5478c9e4ee053625b71e2ca53aaf8c35e3abe597cc05b07625f671c9a485ce78')
promotion_pins = read_json(C/'name-physical-reflag-linux-source-pins-v1.json',
                           '33f4cd56ae3b5cccc179ef02eb81475cff35b022c729ec593716c8e669d35668')
addendum_sha = 'b973803b346151b60c4dbb6339cf47d16df86505fcf80c99c158d02b55bf44b7'
addendum = read_json(C/'worker-stop-suffix-crosslane-change-addendum-v1.json', addendum_sha)
crosslane = addendum['crosslane_changes']
need(set(crosslane) == {'AguaLArenaPoolCopy0','AguaLArenaPoolCopy0Loop','AguaLArenaPoolCopy0Memory'}, 'cross-lane set differs')
overrides, override_paths = {}, {}
for name,row in crosslane.items():
    need(name not in plan['modules'] and row['present_in1736'] is False, 'cross-lane change affects1736')
    need(promotion['modules'][name]['sha256'] == row['old628_sha256'] and
         str((ROOT/Path(promotion['modules'][name]['path']))) == row['path'], 'cross-lane historical pin/path differs')
    pin(row['path'],row['current_sha256'])
    overrides[name] = row['current_sha256']
    override_paths[row['path']] = row['current_sha256']
need(addendum['plan_sha256'] == plan_sha and addendum['source_pins_sha256'] == pins_sha and
     addendum['original_source_manifest_sha256'] == manifest_sha and
     addendum['original_source_preparation_sha256'] == prep_sha, 'cross-lane anchors differ')
for path,digest in verify_plan(promotion, promotion_pins, 628, 5776, overrides).items():
    need(path not in current_sources or current_sources[path] == digest, 'cross-map source conflict')
    current_sources[path] = digest
need(len(current_sources) == 2344, 'current source union mismatch')
manifest = read_json(E/'manifest.json', manifest_sha)
for path,digest in manifest['files_sha256'].items():
    pin(path,digest)
prep = read_json(E/'source-preparation.json', prep_sha)
for kind, count in [('current-source',2344), ('preserved-inputs',125)]:
    before = read_json(E/(kind+'-before.json'))
    after = read_json(E/(kind+'-after.json'))
    need(before == after and len(before) == count, 'before/after inventory mismatch')
    if kind == 'current-source':
        need(before == current_sources, 'current source inventory not exact union')
    for path,digest in before.items():
        if path in override_paths:
            need(kind == 'current-source' and digest == current_sources[path], 'unexpected preserved cross-lane change')
            pin(path,override_paths[path])
        else:
            pin(path,digest)
draft = C/'evidence/worker-stop-suffix-draft-source-v1'
draft_manifest = read_json(draft/'manifest.json', 'b695479449c30980e2132fe1ef8485f9b73227ffaa8e12172f758df818545dcb')
need(draft_manifest['complete_dependency_map_frozen'] is False, 'historical map pause changed')
for path,digest in draft_manifest['files_sha256'].items():
    pin(path,digest)
source_review = read_json(C/'worker-refined-stop-suffix-independent-source-review-v1.json', source_review_sha)
need(source_review['source_scope_review_pass'] is True and source_review['final_complete_map_freeze_deferred'] is True,
     'historical source review/pause changed')
anchors = read_json(E/'statement-anchors.json', '4e859a87bb6b2d45418ad0030c8fe2345c65011cb539027e2a3905b48dd20d5e')
need(anchors == read_json(draft/'statement-anchors.json') == source_review['source_statement_anchors'], 'statement anchors changed')
for name,digest in sources.items():
    source = pin(ROOT/'rocq'/(name+'.v'),digest).read_text()
    actual = []
    for match in re.finditer(r'(?m)^(?:Lemma|Theorem)\s+(\w+)\b[\s\S]*?(?=\nProof\.)',source):
        text = match.group()
        actual.append({'name':match.group(1),'line':source[:match.start()].count('\n')+1,
                       'statement':text,'sha256':hashlib.sha256(text.encode()).hexdigest()})
    need(actual == anchors[name] and source_review['sources'][name]['sha256'] == digest, 'new source/statement lineage mismatch')
need([len(anchors[name]) for name in names] == [21,16,13,26], 'statement counts differ')
parent_review = read_json(C/'worker-stop-suffix-main-queue-parent-source-review-v1.json',
                         '1a804b035f6f7bae37c91e5e9a49436b4d917ec27bc8707c6b2bdc9430fa57fb')
need(parent_review['source_scope_cleared'] is True and parent_review['source']['sha256'] == sources[names[0]], 'helper peer chain differs')
repair = read_json(C/'worker-queue-mutex-availability-repair-root-source-review-v1.json', repair_review_sha)
need(repair['source_before']['sha256'] == old_sha and repair['source_after']['sha256'] == new_sha and
     repair['source_before']['path'] == repair['source_after']['path'] and
     repair['all_text_outside_proof_bodies_identical'] is True and repair['only_selected_proof_body_changed'] is True,
     'repair metadata does not authorize exact exception')
need(prep['source_modules'] == 1736 and prep['import_edges'] == 19979 and prep['source_sha256'] == sources and
     prep['plan_sha256'] == plan_sha and prep['source_pins_sha256'] == pins_sha and prep['new_modules'] == names and
     prep['independent_source_review_sha256'] == source_review_sha and
     prep['authorized_prior_row_exception'] == {'module':exception,'new_sha256':new_sha,'old_sha256':old_sha,
       'path_and_imports_unchanged':True,'root_repair_review_sha256':repair_review_sha}, 'preparation differs')
for key in ('actual_Main_or_native_artifacts_read','compiler_or_coqdep_or_kernel_executed','execution_authorization',
            'full_port_complete','new_origin_or_launch_created','proof_acceptance','proof_lock_acquired','ready'):
    need(prep[key] is False, 'preparation makes unsupported claim: '+key)
pin(C/'WORKER_STOP_SUFFIX_MAP_SCOPE_V1.md', '1cafa072637ca7872e7ab5e120598fb8083e7ec02d6f50d5f45cf8b6bdc68c24')
pin(Path(__file__))
for path,digest in checked.items():
    need(sha(path) == digest and str(Path(path).resolve(strict=True)) == resolved[path], 'input changed or alias retargeted')
receipt = {
 'schema':'worker_stop_suffix_independent_map_review_v1',
 'reviewer':'/root/obligation_audit/queue_count_peer',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'complete_source_map_review_pass':True,'blocking_findings':[],
 'plan_sha256':plan_sha,'source_pins_sha256':pins_sha,'manifest_sha256':manifest_sha,'preparation_sha256':prep_sha,
 'source_modules':1736,'local_import_edges':19979,'new_modules':names,'new_source_sha256':sources,
 'exact_old_order_and_targets_prefix':True,'unchanged_old_rows_and_pins':1731,
 'sole_old_row_exception':prep['authorized_prior_row_exception'],
 'all_source_hashes_and_independent_lexical_imports_match':True,'topological_order_and_exact_target_reachability_pass':True,
 'promotion_closure':{'modules':628,'edges':5776,'frozen_map_and_pins_unchanged':True,
    'unchanged_current_sources_rehashed':625,'later_separate_source_changes':crosslane,
    'all_current_import_lists_still_match_historical_map':True},
 'crosslane_change_addendum_sha256':addendum_sha,
 'current_source_union_paths':2344,'preserved_control_and_freeze_paths':125,
 'all76_statement_anchors_unchanged':True,'historical_source_review_sha256':source_review_sha,
 'historical_draft_manifest_sha256':'b695479449c30980e2132fe1ef8485f9b73227ffaa8e12172f758df818545dcb',
 'historical_map_pause_preserved':True,'root_repair_review_sha256':repair_review_sha,
 'independence':'This is an independent complete-map review. Prior source review93290 covers the55 parent-authored proofs; parent review1a804 covers this reviewer-authored21-proof helper. Their immutable source judgments are linked, not reissued as self-review.',
 'repair_scope':'Only root source-review metadata and repaired repository bytes were checked here. The failed Main build/archive and actual execution evidence were not opened; no independent new proof-repair or kernel judgment is claimed.',
 'crosslane_scope':'Historical2344-source inventories remain unmodified and are exact frozen1736+628 unions. Three later root-reported Pool syntax repairs are outside1736 and pinned separately by addendum; this review does not claim current628 matches all historical bytes or independently accept those Pool repairs.',
 'limits':['Provisional lexical dependency analysis; actual coqdep, elaboration and whole-closure kernel checking remain pending.',
           'Source-entry from commit/catch/report, optional cleanup afterNext, old Entry-to-C.Step composition and whole-worker recurrence remain open.',
           'No failed-prefix certificate, launch authorization, liveness, fairness, native identity or full-port claim is created.'],
 'input_files_rehashed_before_and_after':len(checked),'input_sha256':checked,'resolved_input_paths':resolved,
 'compiler_executed':False,'coqdep_executed':False,'kernel_executed':False,'proof_lock_acquired':False,
 'actual_Main_or_execution_artifacts_accessed':False,'old_source_or_evidence_modified':False,
 'execution_authorization':False,'proof_acceptance':False,'ready':False,'full_port_complete':False}
output = C/'worker-stop-suffix-independent-map-review-v1.json'
with output.open('x') as stream:
    json.dump(receipt,stream,indent=2,sort_keys=True)
    stream.write('\n')
output.chmod(0o444)
print(json.dumps({'review':str(output),'sha256':sha(output),'checked_paths':len(checked),
                  'modules':1736,'edges':19979,'script_sha256':sha(__file__)}))
