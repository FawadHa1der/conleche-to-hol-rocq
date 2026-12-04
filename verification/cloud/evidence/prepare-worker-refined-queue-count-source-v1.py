#!/usr/bin/env python3
"""Freeze the additive Core/task-invariant source, never run proof tools."""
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
E = C / 'evidence/worker-refined-queue-count-source-v1'


def forbidden(*args, **kwargs):
    raise RuntimeError('source-only freeze forbids subprocesses and locks')


subprocess.Popen = forbidden
os.system = forbidden
fcntl.flock = forbidden


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def need(value, message):
    if not value:
        raise RuntimeError(message)


def approved(path):
    resolved = Path(path).resolve(strict=True)
    need(any(resolved.is_relative_to(root) for root in (
        ROOT, Path('/workspace/.proof-native/linux-generated'),
        Path('/workspace/upstream-con-leche'),
    )), 'outside source-only roots: '+str(path))


def save(path, raw):
    with path.open('xb') as handle:
        handle.write(raw)
    path.chmod(0o444)


def write(path, value):
    save(path, (json.dumps(value,indent=2,sort_keys=True)+'\n').encode())


targets = ['SourceParallelRefinedQueueCore', 'SourceParallelRefinedQueueCountInvariant']
paths = [ROOT/'rocq'/(name+'.v') for name in targets]
scope = C/'WORKER_REFINED_QUEUE_COUNT_INVARIANT_SCOPE_V1.md'
oldmap = C/'worker-held-count-interference-linux-dependencies-v1.json'
oldpins = C/'worker-held-count-interference-linux-source-pins-v1.json'
required = {
    paths[0]:'1566b041e2c31cd6a2dcdc875e60f3f13989ed7a59314870d0493ee39bb9bf5c',
    paths[1]:'59a766fd3b33dee77505956bfc3e0bb73bd940f7efc092e7c9c8e16235468544',
    oldmap:'d44f80e8e66cb8b547f9cd8a910ea8d38652dee7300f291bb1b524c00c344faf',
    oldpins:'1a5a922e58bdb45ceb8a7a743c1ec2397722f1dfdd66eb56a8995d7a1fd5285d',
    C/'WORKER_REFINED_QUEUE_COUNT_STATEMENTS_V1.md':'f63d12514780f92ad34daa8f49153c139e0b7fe7d01f1dbc1bb96da25b71911b',
    C/'worker-refined-queue-count-statements-root-design-review-v1.json':'812e2f5d69495c3508bd1dc9e594892f3881637abe93dfc4573e893147691e14',
    C/'worker-refined-queue-count-statements-independent-design-review-v1.json':'d33f7031a3525eb06e3209110bc86313098052a6d45d31967060e5d6d4a7452b',
    C/'worker-held-count-interference-independent-source-review-v1.json':'088e4b64461b420028e4a10e410a8193e7c723f328125b7d57214e568d4c6b30',
    C/'evidence/worker-refined-queue-core-source-v1/manifest.json':'adf4d7b4d2d38ee5b3f67f493410bda04c398ab11df3bde395b6ff090b8813b4',
    C/'rocq_dependencies.py':'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
}
preserved = {str(path):expected for path,expected in required.items()}
for name,expected in json.loads((C/'evidence/worker-refined-queue-count-statements-v1/preserved-inputs-sha256.json').read_bytes()).items():
    need(name not in preserved or preserved[name] == expected, 'conflicting source pin: '+name)
    preserved[name] = expected
for directory in ('worker-refined-queue-count-statements-v1','worker-refined-queue-core-source-v1'):
    manifest = C/'evidence'/directory/'manifest.json'
    preserved[str(manifest)] = sha(manifest)
    data = json.loads(manifest.read_bytes())
    members = data.get('files_sha256', data.get('files'))
    need(isinstance(members,dict), 'unknown source freeze format')
    for name,expected in members.items():
        path = Path(name) if Path(name).is_absolute() else ROOT/name
        need(isinstance(expected,str), 'unknown member pin format')
        preserved[str(path)] = expected
preserved[str(scope)] = sha(scope)
for name,expected in preserved.items():
    approved(name)
    need(sha(name) == expected, 'preserved input changed: '+name)

sys.path.insert(0,str(C))
sys.path.insert(0,str(ROOT/'verification'))
import rocq_dependencies as deps
import check_rocq_tokens as scanner
old = json.loads(oldmap.read_bytes())
plan = deps.plan(old['targets']+targets)
need(plan['module_count'] == 1730, 'closure count differs')
need(sum(len(row['imports']) for row in plan['modules'].values()) == 19872, 'edge count differs')
need(set(plan['modules'])-set(old['modules']) == set(targets), 'new modules differ')
need(all(plan['modules'][name] == row for name,row in old['modules'].items()), 'old1728 row changed')
need(plan['order'][:-2] == old['order'] and plan['targets'][:-2] == old['targets'], 'old order/targets changed')
pins = {name:row['sha256'] for name,row in plan['modules'].items()}
need(all(pins[name] == value for name,value in json.loads(oldpins.read_bytes()).items()), 'old pin changed')
sources = {}
for item in (plan,json.loads((C/'name-physical-reflag-linux-dependencies-v1.json').read_bytes())):
    for name,row in item['modules'].items():
        path = ROOT/row['path']
        approved(path)
        need(sha(path) == row['sha256'], 'current source changed: '+name)
        sources[str(path)] = row['sha256']
headers = {}
for path, count in zip(paths,(9,37)):
    text = path.read_text()
    need(text.count('Proof.') == text.count('Qed.') == count, 'proof count differs: '+path.name)
    need(not scanner.forbidden_tokens(text), 'lexical gate failed: '+path.name)
    need(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?|Abort)\b',text), 'forbidden proof command')
    found = []
    for match in re.finditer(r'(?m)^(?:Lemma|Theorem)\s+(\w+)\b[\s\S]*?(?=\nProof\.)',text):
        found.append({'name':match.group(1),'line':text[:match.start()].count('\n')+1,
            'statement':match.group(),'sha256':hashlib.sha256(match.group().encode()).hexdigest()})
    need(len(found) == count, 'statement count differs')
    headers[path.stem] = found
main = paths[1].read_text()
contracts = []
normalize = lambda text:re.sub(r'\s+','',text)
for item in json.loads((C/'evidence/worker-refined-queue-count-statements-v1/proposed-declarations.json').read_bytes()):
    stop = r'(?=\nProof\.)' if item['kind']=='Theorem' else r'(?=\n(?:Definition|Lemma|Theorem))'
    match = re.search(r'^'+item['kind']+r'\s+'+re.escape(item['name'])+r'\b[\s\S]*?'+stop,main,re.M)
    need(match is not None and normalize(match.group()) == normalize(item['proposed_text']), 'contract differs: '+item['name'])
    contracts.append({'name':item['name'],'kind':item['kind'],'design_sha256':item['sha256'],
        'source_sha256':hashlib.sha256(match.group().encode()).hexdigest(),'equal_ignoring_whitespace':True})
need(len(contracts) == 20, 'contract count differs')
E.mkdir(exist_ok=False)
for path in [*paths,scope,oldmap,oldpins,C/'WORKER_REFINED_QUEUE_COUNT_STATEMENTS_V1.md']:
    save(E/path.name,path.read_bytes())
planpath = C/'worker-refined-queue-count-linux-dependencies-v1.json'
pinpath = C/'worker-refined-queue-count-linux-source-pins-v1.json'
write(planpath,plan)
write(pinpath,pins)
write(E/'statement-anchors.json',headers)
write(E/'exact-contract-comparison.json',contracts)
write(E/'preserved-inputs-sha256.json',preserved)
write(E/'current-source-sha256.json',sources)
core_review = {
    'schema':'worker_refined_queue_core_parent_source_review_v1',
    'reviewer':'/root/obligation_audit','source_sha256':sha(paths[0]),
    'status':'nine_proof_scripts_and_exact_sixteen_rule_core_projection_source_reviewed',
    'findings':['Core retains exactly the four frozen physical fields.',
        'All16 constructors use actual physical/idle/entry guards.',
        'Held entry consumes actual returned local from HE.Ready.',
        'No TaskFit or blanket ambient Valid premise is introduced.'],
    'compiler_executed':False,'kernel_executed':False,'proof_acceptance':False,'full_port_complete':False,
}
write(C/'worker-refined-queue-core-parent-source-review-v1.json',core_review)
report = {
    'schema':'worker_refined_queue_count_source_preparation_v1',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status':'additive_safety_invariant_source_uncompiled_pending_final_independent_map_review',
    'source_sha256':{p.stem:sha(p) for p in paths},'scope_sha256':sha(scope),'preparer_sha256':sha(__file__),
    'plan_sha256':sha(planpath),'source_pins_sha256':sha(pinpath),
    'core_proof_qed_pairs':9,'main_proof_qed_pairs':37,'source_modules':1730,'import_edges':19872,
    'exact_eleven_definitions_nine_interfaces_unchanged':True,
    'contract_comparison_sha256':sha(E/'exact-contract-comparison.json'),
    'prior1728_rows_pins_targets_order_and628_sources_unchanged':True,
    'selected_stop_tick_uses_actual_nonheld_task_case':True,
    'old_future_spawn_proof_retained':True,
    'additional_initialized_endpoint_premise':False,
    'old_entry_to_C_Step_gap_closed':False,'full_worker_recurrence_proved':False,
    'lexical_preflight_passed':True,'proof_tools_executed':False,'proof_lock_acquired':False,
    'active_Main_evidence_accessed':False,'execution_authorization':False,
    'ready':False,'proof_acceptance':False,'full_port_complete':False,
}
for name,expected in {**preserved,**sources}.items():
    need(sha(name) == expected, 'input changed during source freeze: '+name)
write(E/'source-preparation.json',report)
members = [*paths,scope,planpath,pinpath,Path(__file__),C/'worker-refined-queue-core-parent-source-review-v1.json',*E.iterdir()]
write(E/'manifest.json',{'schema':'worker_refined_queue_count_source_freeze_v1',
    'files_sha256':{str(path.relative_to(ROOT)):sha(path) for path in members},
    'proof_acceptance':False,'full_port_complete':False})
for path in members:
    path.chmod(0o444)
print(json.dumps({'plan_sha256':sha(planpath),'pins_sha256':sha(pinpath),
    'preparation_sha256':sha(E/'source-preparation.json'),'manifest_sha256':sha(E/'manifest.json'),
    'core_parent_review_sha256':sha(C/'worker-refined-queue-core-parent-source-review-v1.json')},indent=2))
