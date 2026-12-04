"""Independent source-only fixtures. Never import or run a launcher/preflight.

Only selected repository JSON/log/source reads, AST-extracted predicates, and
fictional process entries are used. Existing evidence is never rewritten.
"""
import ast
import copy
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
E = C / 'evidence/hol-remaining100-outer-source-v4'
OUT = Path(__file__).absolute().parent
HARNESS = E / 'test-failure-gates-v1.py'
EXPECTED = {
    C / 'evidence/launch-hol-remaining100-actual-v4.py': 'f7c1233d704fa553f9595da13c10d0378bac5ac510afb70d30c2175d19034990',
    C / 'remaining100-outer-launch-candidate-v4.json': '6bb77664c89260ff432e9c3abf6ba3b29def7f5ddffc9b580d01243b8c111ab7',
    E / 'source-freeze.json': 'ff176701a125f783e3e2f891d52f4f84d2ae1d4a34b9c19fa8f93d43408d3b1d',
}
original_bytes, original_text = Path.read_bytes, Path.read_text
inputs = {}


def guarded_bytes(path):
    p = path.absolute()
    assert p.is_relative_to(C) and p.suffix in ('.py', '.json', '.md', '.log'), p
    assert all(not q.is_symlink() for q in (p, *p.parents)), p
    data = original_bytes(p)
    row = {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}
    assert str(p) not in inputs or inputs[str(p)] == row, ('changed input', p)
    inputs[str(p)] = row
    return data


def guarded_text(path, encoding=None, errors=None):
    return guarded_bytes(path).decode(encoding or 'utf-8', errors or 'strict')


Path.read_bytes, Path.read_text = guarded_bytes, guarded_text
for p, h in EXPECTED.items():
    assert hashlib.sha256(p.read_bytes()).hexdigest() == h, p
freeze = json.loads((E / 'source-freeze.json').read_text())
for p, h in freeze['checked_inputs'].items():
    assert hashlib.sha256(Path(p).read_bytes()).hexdigest() == h, p
for p, h in freeze['preserved_earlier_candidates'].items():
    assert hashlib.sha256(Path(p).read_bytes()).hexdigest() == h, p
selected_metadata = json.loads((E / 'selected-archive-metadata-sha256.json').read_text())
assert len(selected_metadata) == 41
for name, h in selected_metadata.items():
    assert not Path(name).is_absolute() and '..' not in Path(name).parts
    assert hashlib.sha256((E / 'source694' / name).read_bytes()).hexdigest() == h
producer_plan = json.loads((C / 'remaining100-linux-plan-v2.json').read_text())
assert producer_plan['accepted_mathematical_prefix'] == 242
assert producer_plan['command_count'] == len(producer_plan['recipe']) == 106
assert producer_plan['expected_export_count'] == 516

# Rerun every author fixture, removing only the final output writer and print.
# Source bytes, predicates, fixture inputs and assertions are unchanged.
tree = ast.parse(HARNESS.read_text())
assert isinstance(tree.body[-2], ast.With)
assert isinstance(tree.body[-1], ast.Expr) and isinstance(tree.body[-1].value, ast.Call)
assert isinstance(tree.body[-1].value.func, ast.Name) and tree.body[-1].value.func.id == 'print'
tree.body = tree.body[:-2]
g = {'__file__': str(HARNESS), '__name__': 'independent_fictional_fixture_rerun'}
exec(compile(tree, str(HARNESS), 'exec'), g)
author = g['record']
assert author['baseline_count'] == 4 and author['negative_count'] == 76
ns, records, plan = g['ns'], g['records'], g['plan']
FakeSnapshot = g['FakeSnapshot']
native, promotion = g['native'], g['promotion']
leaders = g['leaders']
cases = []


def trial(label, thunk, expected_reject=True, category='semantic_negative'):
    try:
        value = thunk()
    except (ValueError, KeyError, TypeError, IndexError, OverflowError) as error:
        row = {'case': label, 'category': category, 'rejected': True,
               'exception_type': type(error).__name__, 'message': str(error)}
    else:
        row = {'case': label, 'category': category, 'rejected': False}
        if category == 'fresh_fake_proc':
            row['returned'] = value
    row['expected_reject'] = expected_reject
    row['matched_expectation'] = row['rejected'] == expected_reject
    cases.append(row)


def mutate(gate, function, path, keys, value, sync=False):
    data = copy.deepcopy(records)
    target = data[path]
    for key in keys[:-1]:
        target = target[key]
    target[keys[-1]] = value
    if sync:
        data[gate['collection_path']]['tool_result']['output'] = json.dumps(data[gate['outcome_path']])
    return ns[function](FakeSnapshot(data), gate)


for label, gate, function in [('native', native, 'failed_native'), ('694', promotion, 'failed_promotion')]:
    cp, op = gate['collection_path'], gate['outcome_path']
    rp = gate.get('receipt_path', gate.get('failed_command_reference', {}).get('receipt'))
    for suffix, path, keys, value, sync in [
        ('schema-null', cp, ['schema'], None, False),
        ('schema-wrong-version', cp, ['schema'], 'wrong_schema_v99', False),
        ('session-float', cp, ['session_id'], float(records[cp]['session_id']), False),
        ('session-bool', cp, ['session_id'], True, False),
        ('wall-bool', cp, ['tool_result', 'wall_time_seconds'], False, False),
        ('wall-infinity', cp, ['tool_result', 'wall_time_seconds'], float('inf'), False),
        ('wall-negative', cp, ['tool_result', 'wall_time_seconds'], -1, False),
        ('output-list', cp, ['tool_result', 'output'], [], False),
        ('chunk-number', cp, ['tool_result', 'chunk_id'], 123, False),
        ('proof-int-zero', cp, ['proof_acceptance'], 0, False),
        ('full-port-int-zero', cp, ['full_port_complete'], 0, False),
        ('outcome-schema-mismatch', op, ['schema'], 'wrong_schema', True),
        ('outcome-acceptance-waiver', op, ['proof_acceptance'], True, True),
        ('outcome-zero-exit-waiver', op, ['outer_exit_code'], 0, True),
        ('receipt-schema-float', rp, ['schema'], 1.0, False),
        ('receipt-exit-float', rp, ['exit_code'], 1.0, False),
    ]:
        trial(label+'-'+suffix, lambda gate=gate, function=function, path=path, keys=keys, value=value, sync=sync:
              mutate(gate, function, path, keys, value, sync))

for label, raw in [
    ('duplicate-top', '{"a":1,"a":1}'),
    ('duplicate-nested', '{"a":{"b":1,"b":2}}'),
    ('nonfinite-nan', '{"a":NaN}'),
    ('nonfinite-positive-infinity', '{"a":Infinity}'),
    ('nonfinite-negative-infinity', '{"a":-Infinity}'),
    ('exponent-overflow', '{"a":1e999}'),
    ('trailing-document', '{} {}'),
    ('truncated-document', '{"a":'),
]:
    trial('strict-json-'+label, lambda raw=raw: ns['strict_json_loads'](raw), category='strict_json')
for label, a, b in [('bool-int', False, 0), ('int-float', 1, 1.0),
                    ('nested-bool-int', {'x': [False]}, {'x': [0]}),
                    ('nested-int-float', [1], [1.0])]:
    assert ns['same_json'](a, b) is False
    cases.append({'case': 'typed-equality-'+label, 'category': 'typed_comparison',
                  'matched_expectation': True, 'equal': False})

# Pinned recorded observations: independently check the raw stat/structured row
# relation on repository copies, without reading /proc or following runtime paths.
def parse_stat(raw, pid):
    assert type(raw) is str
    match = re.fullmatch(r'([1-9][0-9]*) \((.*)\) ([RSDZTWtXxKWPIN]) (.*)\n?', raw, re.DOTALL)
    if not match or int(match[1]) != pid:
        raise ValueError('malformed PID/state/header')
    tail = raw[raw.rindex(')') + 2:].split()
    if len(tail) < 20 or any(type(x) is not int or x < 0 for x in (pid, int(tail[2]), int(tail[19]))):
        raise ValueError('malformed stat numeric domain')
    return {'pid': pid, 'pgrp': int(tail[2]), 'start_ticks': int(tail[19]), 'state': tail[0], 'raw_stat': raw}

recorded_counts = {}
for label, gate in [('native', native), ('promotion694', promotion)]:
    absence = records[gate['recorded_absence_path']]
    seen = set()
    for row in absence['observations']:
        assert set(row) == {'pid', 'pgrp', 'start_ticks', 'state', 'raw_stat'}
        assert all(type(row[key]) is int and row[key] >= 0 for key in ('pid', 'pgrp', 'start_ticks'))
        assert row['pid'] > 0 and row['pid'] not in seen
        seen.add(row['pid'])
        assert ns['same_json'](row, parse_stat(row['raw_stat'], row['pid']))
    recorded_counts[label] = len(seen)

# Tamper tests intentionally bypass the immutable digest layer in FakeSnapshot.
# Acceptance here indicates missing semantic redundancy, not an actual hash bypass.
for label, gate, function in [('native', native, 'failed_native'), ('694', promotion, 'failed_promotion')]:
    ap = gate['recorded_absence_path']
    for suffix, keys, value in [('raw-stat-conflict', ['observations', 0, 'raw_stat'], 'malformed'),
                                ('state-invalid', ['observations', 0, 'state'], 'INVALID'),
                                ('pgrp-bool', ['observations', 0, 'pgrp'], False),
                                ('pid-float', ['observations', 0, 'pid'], 1.0)]:
        trial(label+'-recorded-'+suffix,
              lambda gate=gate, function=function, ap=ap, keys=keys, value=value: mutate(gate, function, ap, keys, value),
              category='digest_bypassed_record_semantics')

class Entry:
    def __init__(self, name='100', raw=None, error=None):
        self.name, self.raw, self.error = name, raw, error
    def __truediv__(self, key):
        assert key == 'stat'
        return self
    def read_text(self):
        if self.error:
            raise self.error
        return self.raw


class Proc:
    def __init__(self, rows): self.rows = rows
    def iterdir(self): return iter(self.rows)


def stat_text(pid='100', state='S', group='100', start='123', comm='fixture process'):
    fields = [state, '1', group] + ['0'] * 16 + [start, '0']
    return pid + ' (' + comm + ') ' + ' '.join(fields) + '\n'


for label, entry, should_reject in [
    ('ordinary-unrelated', Entry(raw=stat_text()), False),
    ('comm-containing-close-paren', Entry(raw=stat_text(comm='fixture ) process')), False),
    ('native-member', Entry(raw=stat_text(group=str(leaders[0]['pgrp']))), True),
    ('earliest694-member', Entry(raw=stat_text(group=str(leaders[1]['pgrp']))), True),
    ('final694-zombie-member', Entry(raw=stat_text(state='Z', group=str(leaders[-1]['pgrp']))), True),
    ('malformed-short', Entry(raw='malformed'), True),
    ('malformed-nonnumeric-pgrp', Entry(raw=stat_text(group='bad')), True),
    ('read-permission-error', Entry(error=PermissionError('synthetic denied')), True),
    ('disappeared-file-not-found', Entry(error=FileNotFoundError('synthetic disappearance')), True),
    ('disappeared-process-lookup', Entry(error=ProcessLookupError('synthetic disappearance')), True),
    ('raw-pid-mismatch', Entry(raw=stat_text(pid='999')), True),
    ('raw-header-nonnumeric', Entry(raw=stat_text(pid='bad')), True),
    ('raw-state-unknown', Entry(raw=stat_text(state='UNKNOWN')), True),
    ('raw-negative-pgrp', Entry(raw=stat_text(group='-1')), True),
    ('raw-negative-start-ticks', Entry(raw=stat_text(start='-1')), True),
]:
    trial('fresh-'+label, lambda entry=entry: ns['scan_groups'](leaders, Proc([entry])),
          expected_reject=should_reject, category='fresh_fake_proc')

prior = dict(inputs)
for p in prior:
    Path(p).read_bytes()
assert prior == inputs
Path.read_bytes, Path.read_text = original_bytes, original_text
result = {
    'schema': 'hol_remaining100_independent_v4_pure_fixtures',
    'scope': 'source and fictional fixtures only; no launcher import/preflight/runtime observations',
    'candidate_sha256': {str(p): h for p, h in EXPECTED.items()},
    'author_baselines_rerun': 4, 'author_negative_cases_rerun': 76,
    'freeze_checked_input_count': len(freeze['checked_inputs']),
    'selected_archive_metadata_copies_verified': len(selected_metadata),
    'unchanged_producer_origin': 242, 'unchanged_producer_commands': 106,
    'unchanged_producer_exact_exports': 516,
    'author_result': author,
    'independent_cases': cases, 'independent_case_count': len(cases),
    'unexpected_acceptances': [x['case'] for x in cases if not x['matched_expectation']],
    'pinned_recorded_raw_stat_rows_independently_validated': recorded_counts,
    'fresh_group_inputs': len(leaders),
    'record_tampering_bypassed_hash_layer': True,
    'no_actual_digest_bypass_claim': True,
    'inputs': inputs, 'inputs_unchanged_after_check': True,
    'actual_launcher_import_or_execution': False, 'actual_preflight': False,
    'actual_proc_or_native_or_proof_artifact_read': False,
    'proof_tools_or_lock': False, 'execution_authorized': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
(OUT / 'fixture-results.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
print(json.dumps({k: result[k] for k in ('author_baselines_rerun', 'author_negative_cases_rerun', 'independent_case_count', 'unexpected_acceptances', 'pinned_recorded_raw_stat_rows_independently_validated')}, sort_keys=True))
