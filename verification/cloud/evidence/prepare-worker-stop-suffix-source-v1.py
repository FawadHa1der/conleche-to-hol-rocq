#!/usr/bin/env python3
"""Freeze complete source-only suffix map with one explicit repaired old row."""
import sys
sys.dont_write_bytecode = True
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
C = ROOT / 'verification/cloud'
E = C / 'evidence/worker-stop-suffix-source-v1'

def denied(*args, **kwargs):
    raise RuntimeError('source-only preparation forbids subprocesses and locks')

subprocess.Popen = denied
os.system = denied
fcntl.flock = denied

def need(ok, why):
    if not ok:
        raise RuntimeError(why)

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def put(path, value):
    raw = value if isinstance(value, bytes) else (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with path.open('xb') as out:
        out.write(raw)
    path.chmod(0o444)

def source_path(path):
    p = Path(path)
    p = p if p.is_absolute() else ROOT / p
    need(not p.is_symlink(), 'symlink source: ' + str(p))
    resolved = p.resolve(strict=True)
    need(any(resolved.is_relative_to(base) for base in
             (ROOT, Path('/workspace/.proof-native/linux-generated'), Path('/workspace/upstream-con-leche'))),
         'outside source-only roots: ' + str(p))
    return p

targets = ['SourceParallelRefinedMainQueueInvariant', 'SourceParallelRefinedStopWorkerFrames',
           'SourceParallelWorkerStopSuffix', 'SourceParallelWorkerStopSuffixInvariant']
source_hashes = [
    '6d6276d4e75b17682c93feb6a74ebda50b91e59b7df2615a6432eaf5ed11ef22',
    'c505614ec2efe7c975e80b8130f805a1bb3b77de5457d9b877b56973cf042ee9',
    '704418882aaf4373c9573e195776bc39ef378dfd156d7ad918c9ba9868252233',
    '34fe9b7f42221ff55f401c7b353eb4fadd80b07a2fdd0aeb24c3b3c387313648']
oldmap = C / 'worker-refined-notification-transport-linux-dependencies-v1.json'
oldpins = C / 'worker-refined-notification-transport-linux-source-pins-v1.json'
repair = C / 'worker-queue-mutex-availability-repair-root-source-review-v1.json'
draft = C / 'evidence/worker-stop-suffix-draft-source-v1'
scope = C / 'WORKER_STOP_SUFFIX_MAP_SCOPE_V1.md'
old_name = 'SourceParallelWorkerQueueMutexAvailability'
old_hash = 'fb07e024922de49bbb5a14d7a76cb87bb44902ebb277e2e37d4b7b05915a53e4'
new_hash = 'a0cd01bf4a4a17b8cb6295ea0b54e0ad6cb5cf764c511c9fc7e44f239466f4da'
required = {
    oldmap: 'c90ab5f8b15a91347602c8377cf6a733a49dc86d4d3ae52a382524ffd0f00199',
    oldpins: '5d55e5e95e13c6692ccf1532a442a11a3ef83c80bb5915979257172e0bcc6cec',
    repair: 'c4856b37ef0dfbc2d36d3423b80ee7a91e3a00014bf7194d21d355c4f6d3f2a3',
    draft / 'manifest.json': 'b695479449c30980e2132fe1ef8485f9b73227ffaa8e12172f758df818545dcb',
    draft / 'source-preparation.json': 'd6a4c228938b6ba1b3ccf3d0bf657a9b44e412077fb29789842479ea173ab364',
    C / 'worker-refined-stop-suffix-independent-source-review-v1.json': '93290d354bd2ece56ba2bb6d108f5a5dba7b6e185f367f7c831d044e8094065e',
    C / 'worker-stop-suffix-main-queue-parent-source-review-v1.json': '1a804b035f6f7bae37c91e5e9a49436b4d917ec27bc8707c6b2bdc9430fa57fb',
    C / 'rocq_dependencies.py': 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
    C / 'name-physical-reflag-linux-dependencies-v1.json': '5478c9e4ee053625b71e2ca53aaf8c35e3abe597cc05b07625f671c9a485ce78',
    C / 'name-physical-reflag-linux-source-pins-v1.json': '33f4cd56ae3b5cccc179ef02eb81475cff35b022c729ec593716c8e669d35668',
}
for name, digest in zip(targets, source_hashes):
    required[ROOT / 'rocq' / (name + '.v')] = digest
preserved = {str(p): digest for p, digest in required.items()}
for manifest in (draft / 'manifest.json', C / 'evidence/worker-refined-notification-transport-source-v1/manifest.json'):
    preserved[str(manifest)] = sha(manifest)
    for name, digest in json.loads(manifest.read_bytes())['files_sha256'].items():
        path = source_path(name)
        need(str(path) not in preserved or preserved[str(path)] == digest, 'conflicting immutable input')
        preserved[str(path)] = digest
for pattern in ('*-linux-dependencies-v*.json', '*-linux-source-pins-v*.json'):
    for path in C.glob(pattern):
        need(str(path) not in preserved or preserved[str(path)] == sha(path), 'conflicting historical plan')
        preserved[str(path)] = sha(path)
preserved[str(scope)] = sha(scope)
preserved[str(Path(__file__))] = sha(__file__)
for name, digest in preserved.items():
    source_path(name)
    need(sha(name) == digest, 'frozen input mismatch: ' + name)
root_review = json.loads(repair.read_bytes())
need(root_review['source_before']['sha256'] == old_hash and root_review['source_after']['sha256'] == new_hash,
     'root repair lineage differs')
need(root_review['all_text_outside_proof_bodies_identical'] and root_review['only_selected_proof_body_changed'],
     'root review does not certify narrow source repair')
old = json.loads(oldmap.read_bytes())
old_pins = json.loads(oldpins.read_bytes())
need(old['module_count'] == 1732 and old['modules'][old_name]['sha256'] == old_hash,
     'historical source plan differs')
need(old_pins == {n: r['sha256'] for n, r in old['modules'].items()}, 'historical pins incomplete')
sys.path.insert(0, str(C))
import rocq_dependencies as deps
plan = deps.plan(old['targets'] + targets)
need(plan['module_count'] == 1736 and len(plan['modules']) == 1736, 'wrong closure count')
need(sum(len(r['imports']) for r in plan['modules'].values()) == 19979, 'wrong edge count')
need(set(plan['modules']) - set(old['modules']) == set(targets), 'unexpected additional module')
need(plan['order'][:-4] == old['order'] and plan['order'][-4:] == targets, 'prior order changed')
need(plan['targets'][:-4] == old['targets'] and plan['targets'][-4:] == targets, 'prior targets changed')
expected_row = dict(old['modules'][old_name], sha256=new_hash)
need(plan['modules'][old_name] == expected_row, 'repair changes path/imports or wrong source')
need([n for n in old['modules'] if old['modules'][n] != plan['modules'][n]] == [old_name],
     'old-row exception is not exactly the authorized repair')
pins = {name: row['sha256'] for name, row in plan['modules'].items()}
need([n for n in old_pins if old_pins[n] != pins[n]] == [old_name], 'old-pin exception differs')
current = {}
for mapped in (plan, json.loads((C / 'name-physical-reflag-linux-dependencies-v1.json').read_bytes())):
    for name, row in mapped['modules'].items():
        path = source_path(row['path'])
        need(sha(path) == row['sha256'], 'source SHA differs: ' + name)
        need(deps.imports(path) == row['imports'], 'source imports differ: ' + name)
        need(str(path) not in current or current[str(path)] == row['sha256'], 'conflicting source closure')
        current[str(path)] = row['sha256']
positions = {name: i for i, name in enumerate(plan['order'])}
need(len(positions) == len(plan['modules']), 'duplicate/missing order item')
need(all(positions[d] < positions[n] for n, row in plan['modules'].items() for d in row['imports']),
     'non-topological source plan')
E.mkdir(exist_ok=False)
planpath = C / 'worker-stop-suffix-linux-dependencies-v1.json'
pinpath = C / 'worker-stop-suffix-linux-source-pins-v1.json'
put(planpath, plan)
put(pinpath, pins)
for path in [scope, oldmap, oldpins, repair, draft / 'statement-anchors.json',
             *(ROOT / 'rocq' / (name + '.v') for name in targets)]:
    put(E / path.name, path.read_bytes())
put(E / 'preserved-inputs-before.json', preserved)
put(E / 'current-source-before.json', current)
for name, digest in {**preserved, **current}.items():
    need(sha(name) == digest, 'input changed while preparing: ' + name)
put(E / 'preserved-inputs-after.json', {name: sha(name) for name in preserved})
put(E / 'current-source-after.json', {name: sha(name) for name in current})
report = {
    'schema': 'worker-stop-suffix-source-preparation-v1',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source_sha256': dict(zip(targets, source_hashes)), 'proof_qed_counts': [21, 16, 13, 26],
    'plan_sha256': sha(planpath), 'source_pins_sha256': sha(pinpath),
    'draft_source_freeze_sha256': sha(draft / 'manifest.json'),
    'independent_source_review_sha256': sha(C / 'worker-refined-stop-suffix-independent-source-review-v1.json'),
    'scope_addendum_sha256': sha(scope), 'preparer_sha256': sha(__file__),
    'source_modules': 1736, 'import_edges': 19979, 'new_modules': targets,
    'authorized_prior_row_exception': {'module': old_name, 'old_sha256': old_hash, 'new_sha256': new_hash,
        'path_and_imports_unchanged': True, 'root_repair_review_sha256': sha(repair)},
    'prior1731_other_rows_and_pins_unchanged': True, 'prior_order_and_targets_preserved_as_prefix': True,
    'prior1732_files_and_draft_freeze_preserved': True, 'all628_map_sources_unchanged': True,
    'preserved_input_count': len(preserved), 'current_source_count': len(current),
    'all_before_after_hashes_equal': True, 'source_dependency_analysis_provisional': True,
    'no_failed_Main_prefix_certificate_exists': True,
    'compiler_or_coqdep_or_kernel_executed': False, 'proof_lock_acquired': False,
    'actual_Main_or_native_artifacts_read': False, 'new_origin_or_launch_created': False,
    'execution_authorization': False, 'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
}
put(E / 'source-preparation.json', report)
members = [planpath, pinpath, scope, Path(__file__),
           *(ROOT / 'rocq' / (name + '.v') for name in targets), *E.iterdir()]
put(E / 'manifest.json', {'schema': 'worker-stop-suffix-source-freeze-v1',
    'files_sha256': {str(path.relative_to(ROOT)): sha(path) for path in members},
    'proof_acceptance': False, 'full_port_complete': False})
for path in members:
    path.chmod(0o444)
print(json.dumps({'plan_sha256': sha(planpath), 'source_pins_sha256': sha(pinpath),
    'preparation_sha256': sha(E / 'source-preparation.json'), 'manifest_sha256': sha(E / 'manifest.json'),
    'source_modules': 1736, 'import_edges': 19979, 'preserved_input_count': len(preserved),
    'current_source_count': len(current)}, indent=2))
