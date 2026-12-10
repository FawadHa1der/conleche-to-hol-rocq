"""True-buffer RetainedSnapshot API checks using fictional bytes only.

No predecessor/provider spies, actual history, physical paths, archives or main.
This is adapter regression evidence only, never a boundary or source clearance.
"""
import builtins
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import socket
import subprocess

SOURCE = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-builder-source-v1/materialize_boundary.py')
raw_source = SOURCE.read_bytes()
scope = {'__name__': '_draft_snapshot_api'}
exec(compile(raw_source, str(SOURCE), 'exec'), scope)
ROOT = '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/FICTIONAL-adapter-only/'
samples = {'plain': b'fictional immutable bytes', 'json': b'{"n": 1.5, "ok": true}',
           'line-separators': b'a\rb\vc\fd\x1ce\nlast\r', 'empty': b'',
           'final-lf': b'one\n', 'double-lf': b'one\n\n', 'no-final-lf': b'one',
           'unicode': 'snowman \u2603\nlast \u00e9'.encode(), 'bad-utf8': b'\xff\n'}
buffers = {ROOT + name: raw for name, raw in samples.items()}
pins = {path: hashlib.sha256(raw).hexdigest() for path, raw in buffers.items()}
memory = scope['Memory'](pins, buffers)
snapshot = scope['RetainedSnapshot'](memory)
cases = []

def check(value):
    if not value:
        raise AssertionError('fictional API assertion')

def yes(name, function):
    try:
        function()
    except Exception as error:
        cases.append({'name': name, 'expected': 'pass', 'passed': False,
                      'exception_type': type(error).__name__, 'message': str(error)})
    else:
        cases.append({'name': name, 'expected': 'pass', 'passed': True})

def no(name, function, errors=(KeyError, ValueError, TypeError)):
    try:
        function()
    except errors:
        cases.append({'name': name, 'expected': 'refuse', 'passed': True})
    except Exception as error:
        cases.append({'name': name, 'expected': 'refuse', 'passed': False,
                      'exception_type': type(error).__name__, 'message': str(error)})
    else:
        cases.append({'name': name, 'expected': 'refuse', 'passed': False,
                      'message': 'unexpected acceptance'})

def tests():
    p = ROOT + 'plain'; h = pins[p]
    yes('read returns exact bytes', lambda: check(snapshot.read(p) == samples['plain']))
    yes('read accepts expected keyword', lambda: check(snapshot.read(p, expected=h) == samples['plain']))
    yes('read accepts PurePosixPath', lambda: check(snapshot.read(PurePosixPath(p), expected=h) == samples['plain']))
    yes('read retain false returns digest', lambda: check(snapshot.read(p, expected=h, retain=False) == h))
    yes('file returns digest', lambda: check(snapshot.file(p, expected=h) == h))
    yes('bind returns two lexical path labels', lambda: check(snapshot.bind(p) == (PurePosixPath(p), PurePosixPath(p))))
    yes('bind labels use PurePosixPath', lambda: check(all(type(x) is PurePosixPath for x in snapshot.bind(p))))
    yes('bound Memory byte interface unchanged', lambda: check(memory.bind(p, h) == samples['plain']))
    yes('files map shares authenticated digest observations', lambda: check(snapshot.files is memory.files and snapshot.files[p] == h))
    q = ROOT + 'json'
    yes('json returns strict decoded value', lambda: check(snapshot.json(q, expected=pins[q]) == {'n': 1.5, 'ok': True}))
    for name, method in [('read', snapshot.read), ('file', snapshot.file), ('json', snapshot.json)]:
        no(name + ' rejects wrong expected digest', lambda method=method: method(p, expected='0'*64))
        no(name + ' rejects unlisted label', lambda method=method: method(ROOT + 'unlisted'))
    no('bind rejects unlisted label', lambda: snapshot.bind(ROOT + 'unlisted'))
    for suffix in ('./plain', '../plain', 'sub//plain'):
        no('reject unpinned alias ' + suffix, lambda suffix=suffix: snapshot.read(ROOT + suffix))
    for name in ('line-separators', 'empty', 'final-lf', 'double-lf', 'no-final-lf', 'unicode'):
        expected = [line.decode('utf-8') for line in io.BytesIO(samples[name])]
        yes('lines binary LF semantics ' + name, lambda name=name, expected=expected: check(list(snapshot.lines(ROOT + name)) == expected))
    no('lines rejects invalid UTF8', lambda: list(snapshot.lines(ROOT + 'bad-utf8')), (UnicodeDecodeError,))

saved = []
def denied(*args, **kwargs):
    raise AssertionError('unexpected filesystem/process/network access in pure API fixture')
for obj, names in [(builtins, ['open']), (io, ['open']),
                   (os, ['open', 'stat', 'lstat', 'scandir', 'listdir', 'readlink', 'getenv', 'system', 'fork']),
                   (Path, ['open', 'read_bytes', 'read_text', 'write_bytes', 'write_text', 'resolve', 'stat', 'lstat', 'iterdir', 'mkdir']),
                   (subprocess, ['Popen', 'run', 'call', 'check_output', 'check_call']),
                   (socket, ['socket', 'create_connection'])]:
    for name in names:
        if hasattr(obj, name):
            saved.append((obj, name, getattr(obj, name))); setattr(obj, name, denied)
try:
    tests()
finally:
    for obj, name, value in reversed(saved):
        setattr(obj, name, value)
passed = all(case['passed'] for case in cases)
print(json.dumps({'schema': 'boundary_builder_draft_true_buffer_snapshot_api_v1',
                  'source_sha256': hashlib.sha256(raw_source).hexdigest(), 'checks': cases,
                  'check_count': len(cases), 'all_passed': passed,
                  'actual_runtime_inputs_read': False, 'full_chain_validation_executed': False,
                  'physical_identity_observed': False, 'source_review_clearance': False,
                  'proof_acceptance': False, 'full_port_complete': False}, sort_keys=True))
if not passed:
    raise SystemExit(1)
