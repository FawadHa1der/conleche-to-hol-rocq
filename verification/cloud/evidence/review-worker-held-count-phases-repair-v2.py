#!/usr/bin/env python3
"""Source-only review of one tactic normalization and two complete pin maps."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
C = ROOT / 'verification/cloud'
E = C / 'evidence/worker-held-count-phases-repair-v2'
sys.path.insert(0, str(C))
import rocq_dependencies as dep
def need(x, why):
    if not x:
        raise RuntimeError(why)
def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):
    return json.loads(Path(p).read_text())
inputs = {}
def pin(p, expected):
    need(sha(p) == expected, 'changed input: ' + str(p))
    inputs[str(p)] = expected

pin(E/'source-preparation.json', '5484fe88677fcbe031ab07262dbaa112bcbb0d012653dee2ec6ca2c32c80bab2')
prep = read(E/'source-preparation.json')
pin(E/'before-manifest.json', prep['before_manifest_sha256'])
before = read(E/'before-manifest.json')
for path, row in before.items():
    if 'copy' in row:
        pin(E/row['copy'], row['sha256'])
        if path != prep['source']:
            pin(ROOT/path, row['sha256'])
    else:
        pin(ROOT/row['path'], row['sha256'])
for row in prep['frozen_after_files']:
    pin(E/row['copy'], row['sha256'])
    pin(ROOT/row['path'], row['sha256'])
old = (E/'before-SourceSchedulerQueueActorHeldReadPhases.v').read_text()
new = (ROOT/prep['source']).read_text()
need(old.count(prep['old_line']) == 1, 'old tactic is not unique')
need(old.replace(prep['old_line'], prep['new_line']) == new, 'more than exact tactic normalization changed')
erase = lambda s: re.sub(r'(?s)\bProof\..*?\bQed\.', '<PROOF>', s)
need(erase(old) == erase(new), 'statement/definition/command changed')
need(len(re.findall(r'\bProof\.', dep.uncomment(new))) == len(re.findall(r'\bQed\.', dep.uncomment(new))) == 21, 'proof count')
pin(E/'tactic-only.diff', prep['exact_diff_sha256'])
pin(E/'diagnosis-v1.json', prep['diagnosis_sha256'])
diagnosis = read(E/'diagnosis-v1.json')
pin(Path(diagnosis['failed_build'])/'SourceSchedulerQueueActorHeldReadPhases.v', prep['old_source_sha256'])
pin(Path(diagnosis['failed_evidence'])/'command.log', diagnosis['failed_log_sha256'])
pin(Path(diagnosis['failed_evidence'])/'receipt.json', diagnosis['failed_receipt_sha256'])
variants = []
for row in prep['complete_plan_variants']:
    p = ROOT/row['plan']; pins_path = ROOT/row['pins']
    old_path = Path(str(p).replace('-v2.json', '-v1.json'))
    old_pins_path = Path(str(pins_path).replace('-v2.json', '-v1.json'))
    pin(p, row['plan_sha256']); pin(pins_path, row['pins_sha256'])
    pin(old_path, row['old_plan_sha256']); pin(old_pins_path, row['old_pins_sha256'])
    plan, pins, previous, previous_pins = read(p), read(pins_path), read(old_path), read(old_pins_path)
    need(plan == dep.plan(plan['targets']), 'independent plan regeneration differs')
    need(len(plan['modules']) == len(plan['order']) == row['modules'], 'module count')
    need(sum(len(x['imports']) for x in plan['modules'].values()) == row['import_edges'], 'edge count')
    need(pins == {n:x['sha256'] for n,x in plan['modules'].items()}, 'complete source pins')
    previous['modules']['SourceSchedulerQueueActorHeldReadPhases']['sha256'] = prep['new_source_sha256']
    previous_pins['SourceSchedulerQueueActorHeldReadPhases'] = prep['new_source_sha256']
    need(previous == plan and previous_pins == pins, 'unexpected map/pin changes')
    for name, source in plan['modules'].items():
        pin(ROOT/source['path'], source['sha256'])
    need(plan['proof_acceptance'] is False and plan['full_port_complete'] is False, 'acceptance flag')
    variants.append({'modules':row['modules'], 'import_edges':row['import_edges'], 'plan_sha256':row['plan_sha256'], 'source_pins_sha256':row['pins_sha256'], 'only_changed_source_hash':'SourceSchedulerQueueActorHeldReadPhases'})
history = ROOT/'verification/logs/rocq-parallel-worker-claim-machine-closure-checkpoint.json'
pin(history, 'e1dc5419c741e412f9c1c0631de22b3559946065bd3634b541bb48f346cdec7d')
historical = read(history)['objects']
need(len(historical) == 4440, 'historical count')
for name, row in historical.items():
    pin(ROOT/'rocq'/(name+'.v'), row['source_sha256'])
for p, value in inputs.items():
    need(sha(p) == value, 'input changed during review: '+p)
report = {
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'reviewer':'/root/obligation_audit',
    'status':'exact_tactic_only_repair_and_complete_maps_source_cleared_pending_actual_elaboration',
    'review_script_sha256':sha(__file__),
    'source_preparation_sha256':sha(E/'source-preparation.json'),
    'old_source_sha256':prep['old_source_sha256'],
    'new_source_sha256':prep['new_source_sha256'],
    'source_proofs':21,
    'changed_theorem':'returned_protocol',
    'source_diagnosis':'At still contains runtime(mkState q (DoneRead value)) and wanted(phase(...)), whereas Active is directly on q. The added change exposes the definitionally identical equality Q.actors V q who = Q.Ready(next value). Rewriting then reduces Active of a Return to False; the foreign-observer branch is unchanged.',
    'no_changed_statements_definitions_imports_or_premises':True,
    'one_source_line_changed':True,
    'complete_plan_variants':variants,
    'old_plans_and_failed_staged_source_preserved':True,
    'failed_archive_hash_checked':prep['failed_archive_sha256'],
    'failed_archive_review_hash_checked':prep['failed_archive_review_sha256'],
    'historical_main4440_sources_rehashed_unchanged':True,
    'other_six_draft_sources_unchanged':True,
    'all_inputs_stable_at_end':True,
    'scope':'Same held read microstep interval; repair changes only rewrite matching, not the semantics or claimed correspondence.',
    'limits':['No compiler, coqdep or kernel check was launched for this review. Later unexecuted tactic lines can still fail.', 'The 269 previous compile markers are not a completed recursive kernel certificate; partial certification/reuse must be separately validated.', 'Old v1 plans intentionally remain bound to the old source; only these separately named v2 complete maps bind the repair.'],
    'proof_tools_launched':False,
    'proof_lock_acquired':False,
    'proof_acceptance':False,
    'full_port_complete':False,
}
out = C/'worker-held-count-phases-repair-independent-source-review-v2.json'
with out.open('x') as stream:
    json.dump(report, stream, indent=2, sort_keys=True); stream.write('\n')
print(json.dumps({'review':str(out), 'sha256':sha(out), 'source_sha256':prep['new_source_sha256']}))
