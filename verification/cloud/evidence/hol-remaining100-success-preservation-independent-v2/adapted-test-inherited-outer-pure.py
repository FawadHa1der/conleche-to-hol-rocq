"""Synthetic scheduling and provenance refusals; no live I/O or execution surfaces."""
import ast, copy, datetime, hashlib, json, re
from pathlib import Path
H = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-source-v1')

def select(tree, names, ns):
    nodes = [n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name in names]
    assert {n.name for n in nodes} == set(names)
    exec(compile(ast.Module(body=nodes, type_ignores=[]), 'pure-outer', 'exec', dont_inherit=True, optimize=0), ns)
outer = ast.parse((H.parent / 'hol-remaining100-success-preservation-outer-source-v2/launcher.py').read_bytes())
ns = {'Path': Path, 'datetime': datetime, 're': re}
for n in outer.body:
    if isinstance(n, ast.Assign):
        exec(compile(ast.Module(body=[n], type_ignores=[]), 'pure-constants', 'exec'), ns)
select(outer, ('require', 'validate_disposition', 'validate_retained_absence', 'validate_receipt'), ns)
guard = ast.parse((H.parent / 'guard-hol-remaining100-completed-audit-v3.py').read_bytes())
g = {'datetime': datetime, 're': re}
select(guard, ('require', 'integer', 'timestamp', 'leader', 'identity_key', 'parse_observation'), g)
g['same'] = lambda a, b: type(a) is type(b) and a == b
g['strict_json'] = json.loads
peer = {'source_review_passed': True, 'blocking_findings': [], 'proof_acceptance': False, 'full_port_complete': False}
g['file_bytes'] = lambda path, digest: json.dumps(peer).encode()
now = datetime.datetime(2030, 1, 1, tzinfo=datetime.timezone.utc)
sha = 'a' * 64
pins = {str(ns[k]): sha if k == 'SELF' else ns[k + '_SHA'] for k in ('SELF', 'RECIPE', 'WORKER', 'GUARD', 'RUNNER', 'ABSENCE', 'ROOT_ACCEPTANCE')}
peer_ref = {'path': '/workspace/fictional-independent-source-review.json', 'sha256': 'b' * 64}
pins[peer_ref['path']] = peer_ref['sha256']
review = {'schema': 'hol_remaining100_success_preservation_outer_root_disposition_v1', 'issuer': 'root', 'issued_utc': now.isoformat(), 'source_review_passed': True, 'blocking_findings': [], 'checked_files': pins, 'independent_source_review': peer_ref, 'one_shot': True, 'serial_slot_assigned': True, 'no_intervening_actual_jobs_since_pinned_absence': True, 'proof_acceptance': False, 'full_port_complete': False}
labels = []
counts = {'positive': 0, 'refusal': 0}

def check(label, fn, refuse=False):
    try:
        fn()
    except (ValueError, RuntimeError, KeyError, TypeError):
        assert refuse, label
        counts['refusal'] += 1
    else:
        assert not refuse, label
        counts['positive'] += 1
    labels.append(label)
check('closed fresh synthetic root disposition', lambda: ns['validate_disposition'](review, sha, g, now))
check('exact120second boundary', lambda: ns['validate_disposition'](review, sha, g, now + datetime.timedelta(seconds=120)))
check('stale after input hashing', lambda: ns['validate_disposition'](review, sha, g, now + datetime.timedelta(seconds=120, microseconds=1)), True)
check('future timestamp', lambda: ns['validate_disposition'](review, sha, g, now - datetime.timedelta(microseconds=1)), True)

def mutate_review(fn):
    v = copy.deepcopy(review)
    fn(v)
    ns['validate_disposition'](v, sha, g, now)
for label, fn in {'missing serial assignment': lambda v: v.update(serial_slot_assigned=False), 'not one-shot': lambda v: v.update(one_shot=False), 'intervening job': lambda v: v.update(no_intervening_actual_jobs_since_pinned_absence=False), 'root not reviewed': lambda v: v.update(source_review_passed=False), 'blocking root finding': lambda v: v.update(blocking_findings=['pending']), 'wrong issuer': lambda v: v.update(issuer='other'), 'proof authorization injected': lambda v: v.update(proof_acceptance=True), 'full-port authority injected': lambda v: v.update(full_port_complete=True), 'extra activation field': lambda v: v.update(unknown=True), 'worker substitution': lambda v: v['checked_files'].update({str(ns['WORKER']): 'c' * 64}), 'runner substitution': lambda v: v['checked_files'].update({str(ns['RUNNER']): 'c' * 64}), 'recipe substitution': lambda v: v['checked_files'].update({str(ns['RECIPE']): 'c' * 64}), 'absence substitution': lambda v: v['checked_files'].update({str(ns['ABSENCE']): 'c' * 64}), 'peer unpinned': lambda v: v['checked_files'].pop(peer_ref['path']), 'peer descriptor extra key': lambda v: v['independent_source_review'].update(extra=True)}.items():
    check(label, lambda fn=fn: mutate_review(fn), True)
for key, value in [('source_review_passed', False), ('blocking_findings', ['blocked']), ('proof_acceptance', True), ('full_port_complete', True)]:
    old = peer[key]
    peer[key] = value
    check('peer ' + key, lambda: ns['validate_disposition'](review, sha, g, now), True)
    peer[key] = old
leaders = [{'pid': 1000 + i, 'pgrp': 1000 + i, 'ppid': 500, 'start_ticks': 100 + i, 'rss_bytes': 0, 'state': 'S'} for i in range(234)]
fields = ['S'] + ['0'] * 49
fields[1] = '1'
fields[2] = '9000'
fields[3] = '9000'
fields[19] = '400'
observation = {'pid': 9000, 'pgrp': 9000, 'start_ticks': 400, 'state': 'S', 'raw_stat': '9000 (synthetic) ' + ' '.join(fields) + '\n'}
absence = {'schema': 'hol_remaining100_completed_audit_root_absence_v3', 'proof_acceptance': False, 'full_port_complete': False, 'leaders': leaders, 'groups': [x['pgrp'] for x in leaders], 'all_known_launcher_pids': list(range(500, 516)), 'members': [], 'errors': [], 'disappeared': [], 'observations': [observation]}
check('complete23416synthetic absence', lambda: ns['validate_retained_absence'](absence, g))

def mutate_absence(fn):
    v = copy.deepcopy(absence)
    fn(v)
    ns['validate_retained_absence'](v, g)
for label, fn in {'omitted group': lambda v: v['leaders'].pop(), 'duplicate leader': lambda v: v['leaders'].__setitem__(0, v['leaders'][1]), 'wrong group vector': lambda v: v['groups'].pop(), 'omitted known control': lambda v: v['all_known_launcher_pids'].pop(), 'duplicate control': lambda v: v['all_known_launcher_pids'].__setitem__(0, 501), 'boolean control': lambda v: v['all_known_launcher_pids'].__setitem__(0, True), 'visible prior group': lambda v: v['groups'].__setitem__(0, 9000), 'empty observations': lambda v: v.update(observations=[]), 'partial scan': lambda v: v.update(errors=[{'error': 'fixture'}]), 'disappeared proc row': lambda v: v.update(disappeared=[9001]), 'live member': lambda v: v.update(members=[9000])}.items():
    check(label, lambda fn=fn: mutate_absence(fn), True)
result = {'schema': 'hol_remaining100_success_preservation_outer_pure_results_v1', 'counts': counts, 'total': sum(counts.values()), 'cases': labels, 'only_synthetic_values': True, 'actual_process_resource_lock_runner_or_archive_calls': False, 'proof_acceptance': False, 'full_port_complete': False}
with Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-independent-v2/reproduced-outer-results.json').open('x') as f:
    json.dump(result, f, sort_keys=True, indent=2)
    f.write('\n')
print(json.dumps({'counts': counts, 'total': result['total'], 'actual_operational_calls': False}, sort_keys=True))
