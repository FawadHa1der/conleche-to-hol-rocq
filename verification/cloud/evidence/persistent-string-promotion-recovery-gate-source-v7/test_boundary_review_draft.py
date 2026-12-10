"""Fictional boundary-peer component checks; no actual process or file evidence."""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
helper_path = HERE / 'test_disposition_shape_draft.py'
helper_raw = helper_path.read_bytes()
# Extract only the already authored source-test utilities; do not execute its
# tests or create/overwrite any prior result. No operational module is imported.
import ast
tree = ast.parse(helper_raw)
names = {'ident', 'read_source', 'check', 'forbidden'}
utilities = ast.Module(body=[node for node in tree.body if isinstance(node, (ast.Import, ast.ImportFrom))
                            or isinstance(node, ast.FunctionDef) and node.name in names], type_ignores=[])
h = {'PINS': {}, 'CASES': [], 'ATTEMPTS': []}
exec(compile(utilities, 'retained guarded test utilities', 'exec'), h)
h['read_source'](helper_path)
h['read_source'](Path(__file__))
raw = h['read_source'](HERE / 'boundary_review_draft.py')
check = h['check']
with h['contextlib'].ExitStack() as guards:
    for owner, name in [(h['builtins'], 'open'), (h['io'], 'open'), (h['os'], 'open'), (h['os'], 'stat'),
                        (h['os'], 'lstat'), (h['os'], 'getenv'), (h['os'], 'getpid'), (h['os'], 'system'),
                        (h['os'], 'popen'), (h['os'], 'listdir'), (h['os'], 'scandir'),
                        (Path, 'open'), (Path, 'exists'), (Path, 'resolve'),
                        (h['subprocess'], 'Popen'), (h['subprocess'], 'run'),
                        (h['socket'], 'socket'), (h['socket'], 'create_connection')]:
        guards.enter_context(h['patch'].object(owner, name, h['forbidden']))
    guards.enter_context(h['patch'].object(h['os'], 'environ', {}))
    ns = {}
    exec(compile(raw, 'unfrozen boundary component', 'exec'), ns)
    refs = {key: {'path': '/synthetic-only/V7-boundary/' + key + '.json',
                  'sha256': hashlib.sha256(key.encode()).hexdigest()} for key in ns['REF_KEYS']}
    pins = {row['path']: row['sha256'] for row in refs.values()}
    pins['/synthetic-only/V7-boundary/complete-receipt.json'] = 'a' * 64
    base = {'schema': 'persistent_string_promotion_v7_independent_final_boundary_review_v1',
            'reviewer': 'fictional-independent-peer', 'recorded_utc': '2040-01-01T01:01:00+00:00',
            'scope': ns['SCOPE'], 'actual_boundary_review_passed': True, 'blocking_findings': [],
            'checked_files': dict(pins), **refs, 'all_jobs_since_disposition_listed': True,
            'all_command_receipts_listed': True, 'complete_leader_and_control_union_verified': True,
            'raw_absence_reparsed': True, 'failed_generations_preserved_and_unusable': True,
            'compiler_launch_authorized': False, 'proof_acceptance': False, 'full_port_complete': False}
    def validate(record, expected=refs, complete=pins, earliest='2040-01-01T01:00:00+00:00', issued='2040-01-01T01:02:00+00:00'):
        return ns['check_boundary_review'](record, expected, complete, earliest, issued)
    def refuses(record=base, **args):
        try:
            validate(record, **args)
        except ValueError:
            return True
        return False
    result = validate(base)
    check('fictional complete record retains all acceptance false', lambda:
          result['compiler_launch_authorized'] is False and result['proof_acceptance'] is False and result['full_port_complete'] is False)
    for key in sorted(base):
        missing = dict(base)
        del missing[key]
        check('missing boundary field ' + key, lambda v=missing: refuses(v))
    check('unknown boundary field', lambda: refuses(dict(base, actual_gate_issued=True)))
    for key in ['actual_boundary_review_passed', 'all_jobs_since_disposition_listed', 'all_command_receipts_listed',
                'complete_leader_and_control_union_verified', 'raw_absence_reparsed', 'failed_generations_preserved_and_unusable']:
        for value in [False, 1, None]:
            check('strict complete fact ' + key + ':' + repr(value), lambda k=key, v=value: refuses(dict(base, **{k: v})))
    for key in ['compiler_launch_authorized', 'proof_acceptance', 'full_port_complete']:
        for value in [True, 0, None]:
            check('strict false authority ' + key + ':' + repr(value), lambda k=key, v=value: refuses(dict(base, **{k: v})))
    check('reviewer cannot be root', lambda: refuses(dict(base, reviewer='root')))
    check('empty reviewer refused', lambda: refuses(dict(base, reviewer='  ')))
    check('blocking finding refused', lambda: refuses(dict(base, blocking_findings=['unresolved'])))
    check('map omission refused', lambda: refuses(dict(base, checked_files={k: v for k, v in pins.items() if 'complete-receipt' not in k})))
    check('map widening refused', lambda: refuses(dict(base, checked_files={**pins, '/synthetic-only/unreviewed': 'b' * 64})))
    check('claimed map cannot define the expected map', lambda: refuses(dict(base, checked_files={})))
    for key in sorted(refs):
        check('descriptor substitution ' + key, lambda k=key: refuses(dict(base, **{k: dict(refs[k], sha256='0' * 64)})))
    check('review predates absence', lambda: refuses(dict(base, recorded_utc='2040-01-01T00:59:00+00:00')))
    check('review follows issued gate', lambda: refuses(dict(base, recorded_utc='2040-01-01T01:03:00+00:00')))
    check('non-UTC review refused', lambda: refuses(dict(base, recorded_utc='2040-01-01T01:01:00+01:00')))
    check('unknown expected ref name refused', lambda: refuses(expected={**refs, 'unknown': next(iter(refs.values()))}))
    check('empty expected complete map refused', lambda: refuses(complete={}))
    check('prohibited operations not attempted', lambda: h['ATTEMPTS'] == [])
for path in list(h['PINS']):
    h['read_source'](Path(path))
failed = [row for row in h['CASES'] if not row['passed']]
report = {'schema': 'persistent_string_promotion_v7_unfrozen_boundary_shape_cases_v1',
          'total': len(h['CASES']), 'passed': len(h['CASES']) - len(failed), 'failed': failed,
          'cases': h['CASES'], 'source_inputs': h['PINS'], 'prohibited_operation_attempts': h['ATTEMPTS'],
          'all_inputs_rehashed': True, 'fictional_only': True, 'operational_gate_implemented': False,
          'source_interfaces_final': False, 'actual_success_anchors': None,
          'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
with (HERE / 'draft-boundary-results-v1.json').open('x') as f:
    json.dump(report, f, indent=2, sort_keys=True)
    f.write('\n')
print(json.dumps({'cases': len(h['CASES']), 'passed': len(h['CASES']) - len(failed), 'failed': failed,
                  'operational_gate_implemented': False, 'full_port_complete': False}, sort_keys=True))
assert not failed
