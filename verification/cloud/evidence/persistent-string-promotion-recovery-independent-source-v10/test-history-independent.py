"""Independent adversarial history tests using named fictional fixture builders.

The template and receipt validators are mocked only for history-linkage cases.
Receipt cases exercise the exact helper separately. No actual inputs are read.
"""
import ast
import copy
import datetime
import hashlib
import json
from pathlib import Path
import re
import shlex

E = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
H = E / 'persistent-string-promotion-recovery-gate-source-v10'
P = E / 'persistent-string-promotion-recovery-independent-source-v10'
checked = {}
def source(path, sha):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == sha
    checked[str(path)] = sha
    return raw
helper = source(H/'recovery_operational_v10.py', '424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685')
test = source(H/'test_history_v10.py', 'd840510c0960feaefee748fbb3ed57e15d2e677b9176f18bfe550e17f5e4e62b')
post = source(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py', '35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
outer = source(E/'launch-persistent-string-promotion-actual-v9.py', 'c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f')
namespace = {'__name__': '_independent_fictional_history'}
exec(compile(helper, '<checked pure history helper>', 'exec'), namespace)
names = {'stamp', 'outcome', 'full_collection', 'FictionalInputs', 'add_job', 'history_case', 'receipt_case'}
selected = [n for n in ast.parse(test).body if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name in names]
assert {n.name for n in selected} == names
fixture = {'namespace': namespace, 'copy': copy, 'json': json, 'hashlib': hashlib, 'post': post, 'shlex': shlex,
           'argv': ['/fictional/python','-I','-B','-c','fictional exact loader','/fictional/outer.py','a'*64,'/fictional/root.json','b'*64]}
exec(compile(ast.Module(body=selected,type_ignores=[]), '<selected fictional fixture builders>', 'exec'), fixture)
legacy_names = {'require','integer','timestamp','prefix_timestamp','false_flags','validate_leader','leader_union','collected_pair'}
legacy_nodes = [n for n in ast.parse(outer).body if isinstance(n, ast.FunctionDef) and n.name in legacy_names]
legacy = {'datetime': datetime, 're': re, 'same_json': namespace['same'], 'strict_json_loads': json.loads,
          'RUNNER_SHA': 'fictional-runner'}
exec(compile(ast.Module(body=legacy_nodes,type_ignores=[]), '<unchanged source predicates>', 'exec'), legacy)
checks = []
def accept(label, call):
    call(); checks.append({'name': label, 'expected': 'pass'})
def refuse(label, call):
    try: call()
    except (ValueError, KeyError, TypeError): checks.append({'name': label, 'expected': 'refusal'}); return
    raise AssertionError('unexpected fictional acceptance: '+label)

template_helper = namespace['v10_template_argv']
receipt_helper = namespace['v10_preservation_receipt']
def fictional_template(inputs, specification, old, history):
    if specification != namespace['V10_TEMPLATE_SPECS'][0]: raise ValueError('fictional unmatched template')
    return fixture['argv']
namespace['v10_template_argv'] = fictional_template
namespace['v10_preservation_receipt'] = lambda *args: None

def check_history(inputs, history, context):
    return namespace['later_history'](inputs, inputs.add('/fictional/history.json', history), context, legacy, json.loads)
def record_edit(inputs, history, edit):
    job = history['jobs'][0]
    value = inputs.doc(job['preservation']); edit(value)
    job['preservation'] = inputs.add(job['preservation']['path'], value)
def review_edit(inputs, history, edit):
    job = history['jobs'][0]; record = inputs.doc(job['preservation'])
    value = inputs.doc(record['independent_review']); edit(value)
    record['independent_review'] = inputs.add(record['independent_review']['path'], value)
    job['preservation'] = inputs.add(job['preservation']['path'], record)
def receipt_edit(inputs, history, index, edit):
    job = history['jobs'][index]; value = inputs.doc(job['receipt_refs'][0]); edit(value)
    job['receipt_refs'] = [inputs.add(job['receipt_refs'][0]['path'], value)]

try:
    inputs, history, context = fixture['history_case'](None, None)
    original = copy.deepcopy((history, inputs.docs))
    result = check_history(inputs, history, context)
    accept('two null jobs retain separate exact collection identities', lambda: namespace['need'](len(result[0]) == 2 and result[3] == [], 'invented null session'))
    accept('history rows remain unchanged by validation', lambda: namespace['need'](history == original[0], 'history normalized'))
    mutations = [
        ('null session outside full11 route', lambda i,h: h['jobs'][0].update(collection_schema='fictional generic')),
        ('boolean session refused', lambda i,h: h['jobs'][0].update(session_id=True)),
        ('boolean exit refused', lambda i,h: h['jobs'][0].update(exit_code=True)),
        ('false complete receipt assertion', lambda i,h: h['jobs'][0].update(all_command_receipts_listed=False)),
        ('successful job with failure preservation', lambda i,h: h['jobs'][1].update(preservation=h['jobs'][0]['preservation'])),
        ('failed job without preservation', lambda i,h: h['jobs'][0].update(preservation=None)),
        ('invented failed preservation session', lambda i,h: record_edit(i,h,lambda v:v.update(failed_session=1))),
        ('unlisted preservation collection', lambda i,h: review_edit(i,h,lambda v:v.update(preservation_collections=[{'path':'/fictional/missing','sha256':'e'*64}]))),
        ('ambiguous duplicate null preservation', lambda i,h: (record_edit(i,h,lambda v:v.update(preserved_by_sessions=[None,None])), review_edit(i,h,lambda v:v.update(preservation_collections=[h['jobs'][1]['collection']]*2)))),
        ('review claims reusable origin', lambda i,h: review_edit(i,h,lambda v:v.update(usable_as_origin=True))),
        ('review predates preservation terminal', lambda i,h: review_edit(i,h,lambda v:v.update(recorded_utc=fixture['stamp'](1)))),
        ('receipt parent omitted despite honest control union', lambda i,h: receipt_edit(i,h,0,lambda v:v['leader'].update(ppid=999))),
        ('receipt success status inconsistent with failure code', lambda i,h: receipt_edit(i,h,0,lambda v:v.update(status='command_passed_not_proof_accepted'))),
        ('duplicate process leader across exact collections', lambda i,h: receipt_edit(i,h,1,lambda v:v['leader'].update(pid=901,pgrp=901))),
    ]
    for label, mutate in mutations:
        inputs, history, context = fixture['history_case'](None, None)
        mutate(inputs, history)
        refuse(label, lambda: check_history(inputs, history, context))
finally:
    namespace['v10_template_argv'] = template_helper
    namespace['v10_preservation_receipt'] = receipt_helper

legacy['v10_provenance'] = lambda inputs, history: inputs.provenance
def receipt_call(inputs, job, outcome, argv):
    return receipt_helper(inputs, job, outcome, argv, legacy, {})
for label, mutate in [
    ('predecessor missing-output-map witness now refused', lambda j,o,r:r.pop('outputs')),
    ('predecessor failed-outer successful-runner witness now refused', lambda j,o,r:(j.update(exit_code=1),o.update(status='preservation_failed'))),
    ('extra successful output refused', lambda j,o,r:r['outputs'].update({'/fictional/unexpected':'f'*64})),
    ('archive digest cannot be swapped with inventory digest', lambda j,o,r:r['outputs'].update({next(k for k in r['outputs'] if k.endswith('.tar.gz')):'f'*64})),
]:
    inputs, job, outcome, argv, receipt = fixture['receipt_case']()
    mutate(job, outcome, receipt)
    updated = inputs.add(outcome['attempt']+'/receipt.json',receipt)
    job['receipt_refs'] = [updated]; outcome['receipt_sha256'] = updated['sha256']
    refuse(label, lambda: receipt_call(inputs, job, outcome, argv))

inputs, job, outcome, argv, receipt = fixture['receipt_case']()
accept('complete success outputs authenticated through fictional provenance', lambda:receipt_call(inputs, job, outcome, argv))
inputs, job, outcome, argv, receipt = fixture['receipt_case']()
job['exit_code']=1; outcome.update(status='preservation_failed',runner_status='command_failed')
receipt.update(status='command_failed',outputs={})
updated=inputs.add(outcome['attempt']+'/receipt.json',receipt);job['receipt_refs']=[updated];outcome['receipt_sha256']=updated['sha256']
accept('failed archive keeps honest empty output map',lambda:receipt_call(inputs,job,outcome,argv))
mapping={namespace['ROOT']+'/rocq/AguaLArenaPoolCopy0Loop.v':'5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'}
refuse('historical same-digest alternative path refused locally',lambda:namespace['v10_historical_checked_map'](inputs,mapping,{'v10_provenance':lambda i,h:{'before_source':{'path':'/fictional/alternate-before.v','sha256':next(iter(mapping.values()))}}},{}))

result={'schema':'v10_independent_history_adversarial_cases_v1','checked_files':checked,'checks':checks,'passed':len(checks),
        'history_cases_mock_template_and_receipt_helpers':True,'receipt_cases_mock_provenance_with_fictional_buffers':True,
        'fixture_builders_selected_from_author_test_source':True,'actual_payload_archive_process_or_job_reads':False,
        'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with (P/'history-independent-results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'passed':len(checks),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
