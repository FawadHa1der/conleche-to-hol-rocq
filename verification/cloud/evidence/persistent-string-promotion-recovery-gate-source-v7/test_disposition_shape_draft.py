"""Fictional component checks only; this never executes an operational gate."""
from pathlib import Path
import builtins
import contextlib
import hashlib
import io
import json
import os
import socket
import stat
import subprocess
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
PINS, CASES, ATTEMPTS = {}, [], []


def ident(s):
    return [s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns]


def read_source(path):
    a = path.lstat()
    assert path.resolve() == path and stat.S_ISREG(a.st_mode) and a.st_nlink == 1 and a.st_size < 1024 * 1024
    with path.open('rb') as f:
        assert ident(os.fstat(f.fileno())) == ident(a)
        raw = f.read()
        assert ident(os.fstat(f.fileno())) == ident(a)
    assert ident(path.lstat()) == ident(a)
    row = {'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw), 'identity': ident(a)}
    assert str(path) not in PINS or PINS[str(path)] == row
    PINS[str(path)] = row
    return raw


def wire(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()


def check(name, function):
    try:
        assert function()
        CASES.append({'name': name, 'passed': True})
    except Exception as error:
        CASES.append({'name': name, 'passed': False, 'error': type(error).__name__ + ': ' + str(error)})


def forbidden(*args, **kwargs):
    ATTEMPTS.append('guarded operation attempted')
    raise RuntimeError('fictional source-only test')


source = read_source(HERE / 'recovery_lane_draft.py')
read_source(Path(__file__))
with contextlib.ExitStack() as guards:
    for owner, name in [(builtins, 'open'), (io, 'open'), (os, 'open'), (os, 'stat'), (os, 'lstat'),
                        (os, 'getenv'), (os, 'getpid'), (os, 'system'), (os, 'popen'), (os, 'listdir'),
                        (os, 'scandir'), (Path, 'open'), (Path, 'exists'), (Path, 'resolve'),
                        (subprocess, 'Popen'), (subprocess, 'run'), (socket, 'socket'), (socket, 'create_connection')]:
        guards.enter_context(patch.object(owner, name, forbidden))
    guards.enter_context(patch.object(os, 'environ', {}))
    ns = {}
    exec(compile(source, 'unfrozen pure shape component', 'exec'), ns)
    shape = ns['check_root_disposition_shape']
    base = {'schema': 'hol_remaining100_completed_audit_root_terminal_disposition_v1', 'issuer': 'root',
            'recorded_utc': '2040-01-01T01:00:00+00:00', 'status': 'read_only_completed_auditor_report_verified',
            'scope': 'completed_remaining100_auditor_collection_only_not_compiler_admission',
            'all_jobs_since_audit_listed': True, 'later_jobs': [], 'original_transport_gap_preserved': True,
            'original_tool_terminal_collected': False, 'original_parent_exit_reobserved': False,
            'new_audit_tool_terminal_collected': True, 'new_audit_tool_exit_code': 0,
            'compiler_launch_authorized': False, 'proof_acceptance': False, 'full_port_complete': False}
    for key in ns['DESCRIPTOR_KEYS']:
        base[key] = {'path': '/synthetic-only/V7-shape/' + key + '.json', 'sha256': hashlib.sha256(key.encode()).hexdigest()}
    check('fictional exact29-key empty-later-list shape', lambda: len(base) == 29 and shape(wire(base)) == base)

    def refuses(value=None, raw=None):
        try:
            shape(wire(value) if raw is None else raw)
        except (ValueError, UnicodeError):
            return True
        return False

    for key in sorted(base):
        missing = dict(base)
        del missing[key]
        check('missing field ' + key, lambda v=missing: refuses(v))
    check('unknown disposition field', lambda: refuses(dict(base, source_test_is_actual_success=True)))
    for key in ['original_tool_terminal_collected', 'original_parent_exit_reobserved',
                'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete']:
        for value in [True, 0, None]:
            check('false flag strictly retained ' + key + ':' + repr(value), lambda k=key, v=value: refuses(dict(base, **{k: v})))
    for key in ['original_transport_gap_preserved', 'new_audit_tool_terminal_collected', 'all_jobs_since_audit_listed']:
        for value in [False, 1, None]:
            check('true route fact strict ' + key + ':' + repr(value), lambda k=key, v=value: refuses(dict(base, **{k: v})))
    for value in [False, True, 0.0, 1, '0', None]:
        check('new audit exit strict primitive zero ' + repr(value), lambda v=value: refuses(dict(base, new_audit_tool_exit_code=v)))
    for value in [[{'session_id': 12}], None, {}, False]:
        check('initial route refuses disposition-time jobs ' + repr(value), lambda v=value: refuses(dict(base, later_jobs=v)))
    for key in sorted(ns['DESCRIPTOR_KEYS']):
        check('descriptor unknown field ' + key, lambda k=key: refuses(dict(base, **{k: dict(base[k], accepted=True)})))
    for path in ['relative', '/', '/synthetic-only/../x', '/synthetic-only//x', '/synthetic-only/./x', '/synthetic-only/x/', '/synthetic-only/x\\y']:
        check('canonical descriptor spelling ' + path, lambda p=path:
              refuses(dict(base, validator={'path': p, 'sha256': 'a' * 64})))
    check('aliased authority/evidence descriptors refused', lambda: refuses(dict(base, independent_actual_review=base['validator_result'])))
    check('non-root issuer refused', lambda: refuses(dict(base, issuer='source-author')))
    check('widened scope refused', lambda: refuses(dict(base, scope='compiler_admission')))
    check('source-test status cannot replace actual disposition status', lambda: refuses(dict(base, status='pure_tests_passed')))
    check('non-UTC timestamp refused', lambda: refuses(dict(base, recorded_utc='2040-01-01T01:00:00+01:00')))
    check('duplicate JSON key refused', lambda: refuses(raw=b'{"issuer":"root",' + wire(base)[1:]))
    check('UTF8 BOM refused', lambda: refuses(raw=b'\xef\xbb\xbf' + wire(base)))

    def operational_refuses(*args):
        try:
            ns['validate_operational_recovery_gate'](*args)
        except ValueError as error:
            return 'unresolved' in str(error)
        return False
    check('unresolved interfaces block operational entry before any callback', lambda: operational_refuses())
    check('fictional accepted shape cannot make operational gate', lambda: operational_refuses(base, {'passed': True}))
    check('all pending source interface slots remain null', lambda: all(v is None for v in ns['UNRESOLVED_SOURCE_INTERFACES'].values()))
    check('no actual operation attempted', lambda: ATTEMPTS == [])
for path in list(PINS):
    read_source(Path(path))
failed = [row for row in CASES if not row['passed']]
result = {'schema': 'persistent_string_promotion_v7_unfrozen_disposition_shape_cases_v1',
          'cases': CASES, 'total': len(CASES), 'passed': len(CASES) - len(failed), 'failed': failed,
          'source_inputs': PINS, 'all_rehashed': True, 'prohibited_operation_attempts': ATTEMPTS,
          'fictional_only': True, 'operational_gate_implemented': False, 'source_interfaces_final': False,
          'actual_success_anchors': None, 'execution_authorization': False, 'proof_acceptance': False,
          'full_port_complete': False}
with (HERE / 'draft-shape-results-v1.json').open('x') as f:
    json.dump(result, f, indent=2, sort_keys=True)
    f.write('\n')
print(json.dumps({'cases': len(CASES), 'passed': len(CASES) - len(failed), 'failed': failed,
                  'operational_gate_implemented': False, 'full_port_complete': False}, sort_keys=True))
assert not failed
