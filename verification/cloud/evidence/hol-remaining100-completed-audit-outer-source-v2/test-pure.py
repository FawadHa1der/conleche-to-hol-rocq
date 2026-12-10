"""Source-only fixtures: selected pure functions and AST checks; never main/loaders."""
import ast
import base64
import builtins
import copy
import datetime
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
source = (HERE / 'launcher.py').read_bytes()
tree = ast.parse(source)
names = {'require', 'canonical', 'strict_json', 'parse_process_identity', 'validate_outer_review', 'validate_guard_review', 'validate_activation', 'make_outcome'}
constants = {'ROOT', 'CLOUD', 'RECIPE', 'GUARD_REVIEW_PATH', 'OUT'}
nodes = [node for node in tree.body if
         isinstance(node, ast.FunctionDef) and node.name in names or
         isinstance(node, ast.Assign) and all(isinstance(t, ast.Name) and t.id in constants for t in node.targets)]
blocked = []
def forbid(*args, **kwargs):
    blocked.append('forbidden operation')
    raise AssertionError('pure function attempted I/O, eval, compile or import')
safe = dict(vars(builtins))
for name in ('open', 'exec', 'eval', 'compile', '__import__'):
    safe[name] = forbid
namespace = {'__builtins__': safe, 'Path': Path, 'json': json, 'base64': base64,
             'hashlib': hashlib, 'datetime': datetime}
exec(compile(ast.Module(body=nodes, type_ignores=[]), '<pure-selected-functions>', 'exec'), namespace)
count = {'positive': 0, 'negative': 0, 'structural': 0}
def succeeds(fn):
    fn()
    count['positive'] += 1
def rejects(fn):
    try:
        fn()
    except (ValueError, TypeError, KeyError):
        count['negative'] += 1
    else:
        raise AssertionError('invalid pure fixture accepted')
def structural(value):
    assert value
    count['structural'] += 1

ref = {'path': '/fictional/source.py', 'sha256': 'a' * 64}
peer = {'path': '/fictional/review.json', 'sha256': 'b' * 64}
review = {'schema': 'hol_remaining100_completed_audit_outer_root_source_review_v2', 'issuer': 'root',
          'recorded_utc': '2026-01-01T00:00:00+00:00', 'source_review_passed': True,
          'blocking_findings': [], 'checked_files': {ref['path']: ref['sha256'], peer['path']: peer['sha256']},
          'independent_source_review': peer, 'execution_authorization': False,
          'proof_acceptance': False, 'full_port_complete': False}
succeeds(lambda: namespace['validate_outer_review'](review, [ref]))
for key, value in [('schema', 'wrong'), ('issuer', 'peer'), ('source_review_passed', 1),
                   ('blocking_findings', ['pending']), ('execution_authorization', True),
                   ('proof_acceptance', True), ('full_port_complete', True), ('checked_files', {}),
                   ('independent_source_review', {'path': '/elsewhere', 'sha256': 'c' * 64})]:
    changed = copy.deepcopy(review)
    changed[key] = value
    rejects(lambda value=changed: namespace['validate_outer_review'](value, [ref]))
changed = copy.deepcopy(review); changed['extra'] = None
rejects(lambda: namespace['validate_outer_review'](changed, [ref]))

recipe = {'guard': ref, 'resource_policy': {'rss_cap_bytes': 2147483648}, 'report': '/fictional/report.json'}
guard_ref = {'path': namespace['GUARD_REVIEW_PATH'], 'sha256': 'c' * 64}
concrete = {'bindings': {'root_recovery_certificate': peer, 'root_source_review': guard_ref}}
recipe['pure_helper_pins'] = {'/fictional/helper.py': 'd' * 64}
guard_review = {'schema': 'hol_remaining100_completed_audit_root_source_review_v3',
                'source_review_passed': True, 'blocking_findings': [], 'execution_authorization': False,
                'proof_acceptance': False, 'full_port_complete': False,
                'checked_files': {**recipe['pure_helper_pins'], ref['path']: ref['sha256'],
                                  namespace['RECIPE']['path']: namespace['RECIPE']['sha256']}}
succeeds(lambda: namespace['validate_guard_review'](guard_ref, guard_review, recipe))
for key, value in [('schema', 'hol_remaining100_completed_audit_root_source_review_v2'),
                   ('source_review_passed', 1), ('blocking_findings', ['pending']),
                   ('execution_authorization', True), ('proof_acceptance', True), ('full_port_complete', True),
                   ('checked_files', {})]:
    changed = copy.deepcopy(guard_review); changed[key] = value
    rejects(lambda value=changed: namespace['validate_guard_review'](guard_ref, value, recipe))
for value in [{'path': '/old/guard-review.json', 'sha256': 'c' * 64},
              {'path': namespace['GUARD_REVIEW_PATH'], 'sha256': None},
              {'path': namespace['GUARD_REVIEW_PATH'], 'sha256': 'C' * 64},
              {**guard_ref, 'launchable': True}]:
    rejects(lambda value=value: namespace['validate_guard_review'](value, guard_review, recipe))
changed = copy.deepcopy(review); changed['checked_files'].update({guard_ref['path']: 'e' * 64})
rejects(lambda: namespace['validate_outer_review'](changed, [ref, guard_ref]))
instant = datetime.datetime(2026, 1, 1, tzinfo=datetime.timezone.utc)
activation = dict.fromkeys('schema issuer one_shot serial_slot_assigned all_jobs_since_recovery_listed '
                          'issued_utc recipe guard root_source_review recovery_certificate baseline_activation '
                          'producer_plan fresh_absence resource_policy report proof_acceptance full_port_complete'.split())
activation.update(schema='hol_remaining100_completed_audit_root_activation_v3', issuer='root', one_shot=True,
                  serial_slot_assigned=True, all_jobs_since_recovery_listed=True, issued_utc=instant.isoformat(),
                  recipe=namespace['RECIPE'], guard=ref, root_source_review=guard_ref,
                  recovery_certificate=peer, resource_policy=recipe['resource_policy'], report=recipe['report'],
                  proof_acceptance=False, full_port_complete=False)
for seconds in (0, 120):
    succeeds(lambda seconds=seconds: namespace['validate_activation'](
        activation, concrete, recipe, instant + datetime.timedelta(seconds=seconds)))
for seconds in (-0.001, 120.001):
    rejects(lambda seconds=seconds: namespace['validate_activation'](
        activation, concrete, recipe, instant + datetime.timedelta(seconds=seconds)))
for key, value in [('schema', 'wrong'), ('issuer', 'peer'), ('one_shot', 1), ('serial_slot_assigned', False),
                   ('all_jobs_since_recovery_listed', False), ('proof_acceptance', True), ('full_port_complete', True),
                   ('recipe', ref), ('guard', peer), ('root_source_review', peer), ('recovery_certificate', ref),
                   ('resource_policy', {}), ('report', '/elsewhere'), ('issued_utc', '2026-01-01T00:00:00')]:
    changed = copy.deepcopy(activation); changed[key] = value
    rejects(lambda value=changed: namespace['validate_activation'](value, concrete, recipe, instant))
changed = copy.deepcopy(activation); changed['extra'] = None
rejects(lambda: namespace['validate_activation'](changed, concrete, recipe, instant))
for raw in ('{"x":1,"x":2}', '{"x":NaN}', '{"x":Infinity}', '{"x":-Infinity}'):
    rejects(lambda raw=raw: namespace['strict_json'](raw))
raw_stat = '123 (fictional (name)) S 99 123 123 ' + '0 ' * 15 + '456 0\n'
def identity_check():
    identity = namespace['parse_process_identity'](raw_stat, 123)
    assert identity == {'pid': 123, 'parent_pid': 99, 'process_group': 123,
                        'session': 123, 'start_ticks': 456, 'raw_proc_stat': raw_stat}
succeeds(identity_check)
rejects(lambda: namespace['parse_process_identity'](raw_stat, 999))
rejects(lambda: namespace['parse_process_identity'](raw_stat.replace('456', '-1'), 123))
rejects(lambda: namespace['parse_process_identity']('123 (missing fields) S', 123))

for raw, code, error, exists in [(b'', 0, None, True), (b'\x00\xff\xfe\n', 0, None, True),
                                ('plain\n\u2603'.encode(), 7, None, True), (b'', None, {'type': 'OSError'}, False),
                                (b'partial', -9, {'type': 'InterruptedError'}, True)]:
    outcome = namespace['make_outcome']('start', 'finish', 123, None if code is None else 456,
                                      code, error, ref, ref, peer, exists, raw)
    def check(outcome=outcome, raw=raw, code=code, error=error, exists=exists):
        encoded = namespace['canonical'](outcome)
        persisted = (encoded + '\n').encode('utf-8')
        printed = (namespace['canonical'](outcome) + '\n').encode('utf-8')
        assert printed == persisted
        decoded = namespace['strict_json'](persisted)
        stream = decoded['runner_combined_output']
        assert base64.b64decode(stream['data'], validate=True) == raw
        assert stream['byte_count'] == len(raw) and stream['sha256'] == hashlib.sha256(raw).hexdigest()
        assert stream['exists'] is exists and stream['encoding'] == 'base64'
        assert decoded['outer_exit_code'] == (0 if code == 0 and error is None else 1)
        assert decoded['runner_exit_code'] == code and decoded['root_terminal_verification'] is None
        assert all(decoded[k] is False for k in ('direct_tool_terminal_collected', 'proof_acceptance', 'full_port_complete'))
    succeeds(check)

main = next(node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == 'main')
calls = [node for node in ast.walk(main) if isinstance(node, ast.Call)]
popen = [node for node in calls if isinstance(node.func, ast.Attribute) and node.func.attr == 'Popen']
structural(len(popen) == 1 and ast.unparse(popen[0].args[0]) == "concrete['command_argv']")
structural({kw.arg for kw in popen[0].keywords} == {'cwd', 'stdout', 'stderr'})
structural(ast.unparse(next(kw.value for kw in popen[0].keywords if kw.arg == 'stderr')) == 'subprocess.STDOUT')
structural('runner.wait()' in ast.unparse(main) and 'runner.kill' not in ast.unparse(main))
structural('canonical(concrete) == canonical(expected)' in ast.unparse(main))
structural("expected = namespace['instantiate'](recipe, concrete['bindings'])" in ast.unparse(main))
structural("save('outer-outcome.json', outcome)" in ast.unparse(main) and 'print(canonical(outcome), flush=True)' in ast.unparse(main))
structural(ast.unparse(main).index('validate_activation(activation, concrete, recipe, now())') < ast.unparse(main).index('subprocess.Popen('))
structural(len([n for n in ast.walk(main) if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and n.func.attr == 'mkdir']) == 1)
loader = ast.parse((HERE / 'outer-exact-buffer-loader.py').read_bytes())
assignments = {node.targets[0].id: node.value for node in loader.body if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name)}
structural(ast.literal_eval(assignments['TARGET_SHA']) == hashlib.sha256(source).hexdigest())
structural("'_READ_CHECKED': regular_bytes" in ast.unparse(loader) and "'_OUTER_CHECKED_REF'" in ast.unparse(loader))
structural(not blocked)
result = {'schema': 'hol_remaining100_outer_source_pure_tests_v1', 'source_only': True, 'counts': count,
          'total': sum(count.values()), 'forbidden_operation_attempts': blocked,
          'actual_wrapper_loader_runner_guard_or_auditor_executed': False,
          'proof_acceptance': False, 'full_port_complete': False}
print(json.dumps(result, sort_keys=True))
