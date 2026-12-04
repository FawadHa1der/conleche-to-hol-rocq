#!/usr/bin/env python3
"""Independent promotion-map check only; no proof tools or execution evidence reads."""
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
E = C / 'evidence/persistent-string-promotion-source-v1'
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
    allowed = (ROOT, Path('/workspace/.proof-native/linux-generated'), Path('/workspace/upstream-con-agua'))
    need(any(path.is_relative_to(base) for base in allowed) and
         any(target.is_relative_to(base) for base in allowed), 'outside source-only roots: '+str(path))
    if path.is_relative_to(allowed[1]):
        need(path.suffix == '.v' and target.suffix == '.v', 'generated source only')
    if path.is_relative_to(allowed[2]):
        need(path.suffix == '.lean' and target.suffix == '.lean', 'upstream source only')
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


plan_sha = '14148af783dbc1a0e3ba20bba62814054593725bce09fa2fd44030deb24d2fcb'
pins_sha = 'b9e253015bb7cc778edb6a4f19435ff458835f933da23ce9b14c5a23e1fdd73e'
manifest_sha = 'f1f2aa974e625f5bbb21392ab1ce33ac9005158c05629c57f281fccb715a510b'
prep_sha = 'c2d04adee650b0b4f2de4a595304adf10df75e6945f2bacf3f9d141d72a883a6'
base_plan_sha = '3634487922c10dde4324cc64e185cbd77136ff55a301393474d7de34ff98dee4'
base_pins_sha = '8145e657f18f48ad2c55dd696ed5218d9d39b7babd3bd064a8d4c20dfc0ec7ba'
plan = read_json(C/'persistent-string-promotion-linux-dependencies-v1.json',plan_sha)
pins = read_json(C/'persistent-string-promotion-linux-source-pins-v1.json',pins_sha)
base = read_json(C/'name-physical-reflag-linux-dependencies-v2.json',base_plan_sha)
basepins = read_json(C/'name-physical-reflag-linux-source-pins-v2.json',base_pins_sha)
prep = read_json(C/'persistent-string-promotion-source-preparation-v1.json',prep_sha)
manifest = read_json(E/'manifest.json',manifest_sha)
sources = {
 'AguaLArenaTypedNamePersistentOps':'d888115241b22c1cfad175bf0dd973c9343d11eab162e0fd7ad5042b5f1a289a',
 'AguaLArenaTypedNamePersistentWF':'2e54293eca472d4b11e6d76b4d550bda359c0715d602ee682a3eb0e276e25acc',
 'AguaLArenaPersistentStringPoolFrame':'0c2ce27d3367cfa0bad7dc068200dcb8d38169d8a41f052618c21df8095fd818',
 'AguaLArenaPersistentStringPromotion':'6efc3afc35608e8998dcd9fe69773022cb6870fa799284428eaab307e5a3a995'}
names = list(sources)
need(plan['order'][:628] == base['order'] and plan['targets'] == base['targets']+names,
     'base order/targets not exact prefix')
need(len(base['modules']) == len(basepins) == 628 and set(base['modules']) == set(basepins), 'base membership differs')
for name,row in base['modules'].items():
    need(plan['modules'][name] == row and pins[name] == basepins[name] == row['sha256'], 'base row/pin changed: '+name)
need(all(name not in base['modules'] and plan['modules'][name]['sha256'] == digest for name,digest in sources.items()),
     'new source membership or digest differs')
extra = set(plan['modules'])-set(base['modules'])
existing = extra-set(names)
need(len(extra) == 66 and len(existing) == 62, 'unexpected new closure size')
current = verify_plan(plan,pins,694,6675)
need(len(current) == 694, 'source alias collision')
for path,digest in manifest['files'].items():
    pin(path,digest)
for path,digest in prep['frozen_controls'].items():
    pin(path,digest)
for key in ('scanner_source','scope_document','old_design_current_source_delta'):
    pin(prep[key]['path'],prep[key]['sha256'])
before = read_json(E/'closure-source-before.json','9b6ab0c4ac437ab203b7cab1a44c3fe32d5976d7f42dbaa2bd2bd975f29719c0')
after = read_json(E/'closure-source-after.json','9b6ab0c4ac437ab203b7cab1a44c3fe32d5976d7f42dbaa2bd2bd975f29719c0')
need(before == after == {str(Path(path).resolve(strict=True)):digest for path,digest in current.items()},
     'closure inventory not exact plan source set')
for path,digest in before.items():
    pin(path,digest)
design_sha = 'c9e4f889a35aa14be402289fcc3cdbc884a955cbaf73eea392ea578070ee6a81'
design = read_json(C/'name-string-persistent-promotion-design-v1.json',design_sha)
prior_ref = design['preserved_prior_inputs']
need(prior_ref['sha256'] == '7ceb10939ec9a4217437134e3348db485361c3edde047c031e1f536852267959', 'historical inventory differs')
prior = read_json(prior_ref['path'],prior_ref['sha256'])['sha256']
need(len(prior) == 1179, 'historical source/control count differs')
delta = read_json(E/'design-current-source-delta.json','8dcb3f91d06e9440d51ac6161e585c4f3b8101bc32afcdcc668874ad5aa3b521')
repairs = {row['path']:row for row in delta['source_differences']}
repair_names = {'AguaLArenaPoolCopy0','AguaLArenaPoolCopy0Loop','AguaLArenaPoolCopy0Memory'}
need(len(repairs) == 3 and {Path(path).stem for path in repairs} == repair_names, 'unexpected design delta')
need(delta['base_v2_plan']['sha256'] == base_plan_sha and delta['base_v2_pins']['sha256'] == base_pins_sha and
     delta['old_design_preserved_paths'] == len(prior), 'design delta anchors differ')
for path,digest in prior.items():
    if path in repairs:
        row = repairs[path]
        name = Path(path).stem
        need(row['old_design_sha256'] == digest and row['current_v2_sha256'] == basepins[name], 'delta source hash differs')
        pin(path,row['current_v2_sha256'])
    else:
        pin(path,digest)
for name in existing:
    row = plan['modules'][name]
    need(prior[str((ROOT/row['path']).resolve(strict=True))] == row['sha256'], 'prerequisite not in unchanged old inventory: '+name)
old = read_json(C/'name-physical-reflag-linux-dependencies-v1.json',
                '5478c9e4ee053625b71e2ca53aaf8c35e3abe597cc05b07625f671c9a485ce78')
oldpins = read_json(C/'name-physical-reflag-linux-source-pins-v1.json',
                    '33f4cd56ae3b5cccc179ef02eb81475cff35b022c729ec593716c8e669d35668')
need(old['order'] == base['order'] and old['targets'] == base['targets'] and
     set(old['modules']) == set(base['modules']) == set(oldpins), 'historical628 structure changed')
changed = []
for name,row in old['modules'].items():
    need(row['sha256'] == oldpins[name], 'historical row/pin mismatch')
    expected = dict(row)
    if name in repair_names:
        expected['sha256'] = basepins[name]
        need(row['sha256'] != expected['sha256'], 'missing authorized repair')
        changed.append(name)
    need(base['modules'][name] == expected, 'additional historical628 row change: '+name)
need(set(changed) == repair_names, 'historical repair set differs')
counts = [23,2,5,1]
need(set(prep['source_modules']) == set(names), 'preparation source set differs')
for name,count in zip(names,counts):
    meta = prep['source_modules'][name]
    digest = sources[name]
    source = pin(meta['path'],digest).read_text()
    need(pin(meta['snapshot'],digest).read_text() == source and meta['sha256'] == digest,
         'frozen source snapshot differs')
    need(meta['direct_imports'] == local_imports(source) == plan['modules'][name]['imports'], 'new source imports differ')
    actual = {}
    for match in re.finditer(r'(?m)^(?:Lemma|Theorem)\s+(\w+)\b[\s\S]*?(?=\nProof\.)',source):
        text = match.group()
        need(match.group(1) not in actual, 'duplicate statement name')
        actual[match.group(1)] = {'text':text,'sha256':hashlib.sha256(text.encode()).hexdigest()}
    lexical = clean_rocq(source)
    need(actual == meta['statements'] and len(actual) == meta['proof_qed_pairs'] == count and
         len(re.findall(r'\bProof\.',lexical)) == len(re.findall(r'\bQed\.',lexical)) == count,
         'statement/proof count mismatch: '+name)
    need(meta['lines'] == len(source.splitlines()), 'line count mismatch')
    need(not re.search(r'\b(?:Admitted|admit|Axiom|Axioms|Parameter|Parameters|functional_extensionality)\b',lexical),
         'forbidden source shortcut')
need(prep['plan']['source_modules'] == 694 and prep['plan']['local_import_edges'] == 6675 and
     prep['plan']['sha256'] == plan_sha and prep['pins']['sha256'] == pins_sha and
     prep['plan']['added_modules'] == sorted(extra) and prep['plan']['new_authored_modules'] == names and
     prep['total_new_lines'] == 530 and prep['total_new_proof_scripts'] == 31, 'preparation summary differs')
for key in ('actual_coqdep_executed','actual_output_or_prefix_read','compiler_or_kernel_executed',
            'execution_authorization','full_port_complete','launch_created','proof_acceptance','proof_lock_acquired','ready'):
    need(prep[key] is False, 'preparation acceptance claim: '+key)
for key in ('execution_authorization','full_port_complete','proof_acceptance','ready'):
    need(manifest[key] is False, 'manifest acceptance claim')
need(plan['proof_acceptance'] is False and plan['full_port_complete'] is False, 'plan acceptance claim')
pin(Path(__file__))
for path,digest in checked.items():
    need(sha(path) == digest and str(Path(path).resolve(strict=True)) == resolved[path], 'input changed or alias retargeted')
receipt = {
 'schema':'persistent_string_promotion_independent_map_review_v1',
 'reviewer':'/root/obligation_audit/queue_count_peer',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'complete_source_map_and_freeze_review_pass':True,'blocking_findings':[],
 'plan_sha256':plan_sha,'source_pins_sha256':pins_sha,'manifest_sha256':manifest_sha,'preparation_sha256':prep_sha,
 'base628_v2_plan_sha256':base_plan_sha,'base628_v2_pins_sha256':base_pins_sha,
 'source_modules':694,'local_import_edges':6675,'exact_base628_rows_pins_and_order_prefix':True,
 'targets_exactly_base_targets_plus_four_new_modules':True,'new_authored_module_sha256':sources,
 'existing_added_prerequisites':sorted(existing),'existing_prerequisite_count':62,
 'all62_existing_prerequisites_match_historical_design_inventory':True,
 'all694_source_hashes_and_independent_lexical_imports_match':True,
 'topological_order_and_exact_target_reachability_pass':True,
 'all694_before_after_inventory_entries_exact':True,'all31_statement_anchors_and_four_snapshots_match':True,
 'historical_design_sha256':design_sha,'historical_preserved_input_count':1179,
 'historical_design_current_source_delta_sha256':'8dcb3f91d06e9440d51ac6161e585c4f3b8101bc32afcdcc668874ad5aa3b521',
 'historical_628_v1_to_v2_changes_only_three_pool_hashes':True,
 'historical_source_changes':delta['source_differences'],
 'input_files_rehashed_before_and_after':len(checked),'input_sha256':checked,'resolved_input_paths':resolved,
 'scope':'Independent source map/freeze review only. Mathematical reading of the530 new lines and31 proofs belongs to the separate parent review; this receipt does not assert theorem correctness or source acceptance.',
 'limits':['Lexical import reconstruction is provisional; actual coqdep, compilation and recursive kernel checking remain pending.',
           'The three preexisting Pool qualifications are linked as exact source-map changes, not independently proof-reviewed or actual-failure-archive-audited here.',
           'Full12-clause NWF, recursive persistent-parent promotion, physical scratch reset, failure restoration and whole compiler/native correspondence remain outside this map review.'],
 'mathematical_proof_review_performed':False,'actual_Main_or_Pool_or_execution_artifacts_accessed':False,
 'compiler_executed':False,'coqdep_executed':False,'kernel_executed':False,'proof_lock_acquired':False,
 'old_source_or_evidence_modified':False,'execution_authorization':False,'proof_acceptance':False,'ready':False,'full_port_complete':False}
output = C/'persistent-string-promotion-independent-map-review-v1.json'
with output.open('x') as stream:
    json.dump(receipt,stream,indent=2,sort_keys=True)
    stream.write('\n')
output.chmod(0o444)
print(json.dumps({'review':str(output),'sha256':sha(output),'checked_paths':len(checked),
                  'modules':694,'edges':6675,'script_sha256':sha(__file__)}))

