"""Pure regression over retained repository metadata; no actual runtime invocation."""
from pathlib import Path
import ast
import builtins
import copy
import datetime
import hashlib
import json
import re

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
P = C / 'evidence/hol-remaining100-completed-audit-independent-v3'
old_bytes = (C / 'evidence/guard-hol-remaining100-completed-audit-v2.py').read_bytes()
new_bytes = (C / 'evidence/guard-hol-remaining100-completed-audit-v3.py').read_bytes()
original = (C / 'evidence/hol-remaining100-reconnect-v1/tool-recovery-observations.json').read_bytes()
record = json.loads(original)
old_tree, new_tree = ast.parse(old_bytes), ast.parse(new_bytes)
old_functions = {n.name: n for n in old_tree.body if isinstance(n, ast.FunctionDef)}
new_functions = {n.name: n for n in new_tree.body if isinstance(n, ast.FunctionDef)}
selected = {'require', 'timestamp', 'missing_collection_timestamp', 'exact', 'false_flags', 'validate_missing_collection'}
attempts = []
def blocked(*args, **kwargs):
    attempts.append('forbidden operation')
    raise AssertionError('no runtime or I/O in pure fixture')
safe = dict(vars(builtins))
for name in ('open', 'eval', 'exec', 'compile', '__import__'):
    safe[name] = blocked
environment = {'__builtins__': safe, 'datetime': datetime, 're': re}
exec(compile(ast.Module(body=[n for n in new_tree.body if isinstance(n, ast.FunctionDef) and n.name in selected], type_ignores=[]), '<selected-pure-v3>', 'exec'), environment)
old_environment = {'__builtins__': safe, 'datetime': datetime}
exec(compile(ast.Module(body=[n for n in old_tree.body if isinstance(n, ast.FunctionDef) and n.name in selected], type_ignores=[]), '<selected-pure-v2>', 'exec'), old_environment)
def same(a, b):
    return json.dumps(a, sort_keys=True, separators=(',', ':')) == json.dumps(b, sort_keys=True, separators=(',', ':'))
results = []
def check(name, fn, accepted):
    try:
        fn()
        actual, error = True, None
    except (ValueError, TypeError, KeyError) as exc:
        actual, error = False, type(exc).__name__ + ': ' + str(exc)
    results.append({'name': name, 'expected_accept': accepted, 'actual_accept': actual,
                    'passed': actual == accepted, 'error': error})
check('old V2 rejects exact retained missing-session timestamp', lambda: old_environment['validate_missing_collection'](record, same), False)
expected = datetime.datetime(2026, 12, 10, 13, 53, 49, tzinfo=datetime.timezone.utc)
def exact_actual():
    assert environment['validate_missing_collection'](record, same) == expected
check('V3 accepts entire exact immutable missing-session record', exact_actual, True)
check('canonical leap date', lambda: environment['missing_collection_timestamp']('2024-02-29 23:59:59 UTC'), True)
for value in [None, 0, True, '', '2026-12-10T13:53:49+00:00', '2026-12-10T13:53:49Z',
              '2026-12-10 13:53:49 GMT', '2026-12-10 13:53:49 utc', '2026-12-10 13:53:49 UTC ',
              ' 2026-12-10 13:53:49 UTC', '2026-12-10 13:53:49 UTC\n', '2026-12-10 13:53:49+00:00',
              '2026-2-10 13:53:49 UTC', '2026-12-1 13:53:49 UTC', '2026-12-10 3:53:49 UTC',
              '2026-12-10 13:3:49 UTC', '2026-12-10 13:53:9 UTC', '2026-12-10 13:53:49.000 UTC',
              '2026-12-10 13:53:60 UTC', '2026-12-10 24:00:00 UTC', '2026-12-10 13:60:00 UTC',
              '2026-00-10 13:53:49 UTC', '2026-13-10 13:53:49 UTC', '2026-12-00 13:53:49 UTC',
              '2026-12-32 13:53:49 UTC', '2026-02-29 13:53:49 UTC', '0000-12-10 13:53:49 UTC',
              '２０２６-12-10 13:53:49 UTC']:
    changed = copy.deepcopy(record); changed['recorded_utc'] = value
    check('missing timestamp rejects ' + repr(value), lambda changed=changed: environment['validate_missing_collection'](changed, same), False)
for key in record:
    changed = copy.deepcopy(record); del changed[key]
    check('missing record still requires ' + key, lambda changed=changed: environment['validate_missing_collection'](changed, same), False)
for key in ('direct_tool_terminal_collected', 'parent_exit_reobserved', 'proof_acceptance', 'full_port_complete'):
    changed = copy.deepcopy(record); changed[key] = True
    check('unchanged false flag ' + key, lambda changed=changed: environment['validate_missing_collection'](changed, same), False)
changed = copy.deepcopy(record); changed['accepted'] = True
check('unknown missing-record field rejected', lambda: environment['validate_missing_collection'](changed, same), False)
check('global ISO UTC remains accepted', lambda: environment['timestamp']('2026-12-10T13:53:49+00:00'), True)
for value in ('2026-12-10 13:53:49 UTC', '2026-12-10T13:53:49', '2026-12-10T13:53:49+01:00'):
    check('global ISO restriction ' + value, lambda value=value: environment['timestamp'](value), False)

assert ast.dump(old_functions['timestamp'], include_attributes=False) == ast.dump(new_functions['timestamp'], include_attributes=False)
assert set(new_functions) == set(old_functions) | {'missing_collection_timestamp'}
unchanged = []
for name, old in old_functions.items():
    new = ast.unparse(new_functions[name])
    for suffix in ('launch_recipe', 'root_activation', 'root_absence', 'root_source_review', 'admission', 'guard_failure'):
        new = new.replace('hol_remaining100_completed_audit_' + suffix + '_v3', 'hol_remaining100_completed_audit_' + suffix + '_v2')
    if name == 'validate_missing_collection':
        new = new.replace("return missing_collection_timestamp(value['recorded_utc'])", "return timestamp(value['recorded_utc'])")
    assert ast.dump(ast.parse(new).body[0], include_attributes=False) == ast.dump(old, include_attributes=False), name
    unchanged.append(name)
assert not attempts
result = {'schema': 'hol_remaining100_v3_timestamp_delta_pure_result_v1',
          'source_sha256': hashlib.sha256(new_bytes).hexdigest(), 'old_guard_sha256': hashlib.sha256(old_bytes).hexdigest(),
          'original_missing_record_sha256': hashlib.sha256(original).hexdigest(),
          'cases': len(results), 'passed': sum(x['passed'] for x in results),
          'positive': sum(x['expected_accept'] for x in results),
          'negative': sum(not x['expected_accept'] for x in results), 'results': results,
          'inherited_functions_equal_after_declared_schema_and_single_call_normalization': unchanged,
          'global_ISO_timestamp_AST_unchanged': True, 'forbidden_operation_attempts': attempts,
          'actual_guard_or_launcher_or_auditor_executed': False, 'proof_acceptance': False, 'full_port_complete': False}
with (P / 'timestamp-delta-result.json').open('x') as stream:
    json.dump(result, stream, indent=2, sort_keys=True); stream.write('\n')
print(json.dumps({key: result[key] for key in ('cases', 'passed', 'positive', 'negative', 'source_sha256')}))
if result['cases'] != result['passed']:
    raise SystemExit(1)
