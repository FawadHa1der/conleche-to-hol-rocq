"""Pure retained-metadata/fake-stream tests; no original path or archive IO."""
from pathlib import Path
from types import SimpleNamespace
import ast
import base64
import builtins
import contextlib
import copy
import datetime
import decimal
import gzip
import hashlib
import io
import json
import math
import os
import re
import stat
import sys
import tarfile
import zlib

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
OUT = C / 'evidence/hol-completed-audit-failure-preservation-source-v1'
OBS = C / 'evidence/hol-completed-audit-failed-observation-v1'
WORKER = C / 'evidence/preserve-hol-completed-audit-failure-v1.py'
BASELINE = C / 'evidence/preserve-persistent-string-promotion-generation3-failure-v1.py'
DEST = OUT / 'synthetic-test-results-v1.json'
allowed = {WORKER, BASELINE, OBS / 'inventory.json', OBS / 'observation.json',
           OUT / 'extra-controls.json', OUT / 'launch-recipe.json'}
pure = False
blocked = []


def hook(event, args):
    if event == 'open':
        path = Path(os.fsdecode(args[0])).absolute() if isinstance(args[0], (str, bytes, os.PathLike)) else None
        if pure or path not in allowed | {DEST}:
            blocked.append({'event': event, 'path': str(path)})
            raise RuntimeError('source-only fixture access boundary')
    if event.startswith(('subprocess.', 'socket.')) or event in ('os.system', 'os.fork', 'os.posix_spawn'):
        blocked.append({'event': event}); raise RuntimeError('no process/network')


sys.addaudithook(hook)
buffers = {str(path): path.read_bytes() for path in allowed}
worker_source = buffers[str(WORKER)]
namespace = {'__name__': 'pure_preserver_fixture', '__file__': str(WORKER)}
exec(compile(worker_source, str(WORKER), 'exec'), namespace)
inventory = json.loads(buffers[str(OBS / 'inventory.json')])
observation = json.loads(buffers[str(OBS / 'observation.json')])
plan = json.loads(buffers[str(OUT / 'extra-controls.json')])
recipe = json.loads(buffers[str(OUT / 'launch-recipe.json')])
checks = []


def check(name, operation, expected=True):
    try:
        result = operation()
    except (RuntimeError, ValueError, KeyError, TypeError, decimal.InvalidOperation, zlib.error, EOFError) as error:
        assert not expected, (name, type(error).__name__, str(error))
        checks.append({'case': name, 'expected': 'refused', 'passed': True}); return
    assert expected, 'unexpected acceptance: ' + name
    checks.append({'case': name, 'expected': 'consistent_synthetic_or_retained_metadata', 'passed': True})
    return result


pure = True
check('exact pinned 819 inventory structure', lambda: namespace['validate_inventory'](inventory, observation))
check('exact inert source-control plan', lambda: namespace['validate_plan'](plan))
for path in ('relative', '/tmp/../x', '/tmp//x', '/tmp/.env', '/tmp/x.env', '/tmp/.env/x', '/tmp/dir.env/x'):
    check('lexical/env path refusal ' + path, lambda path=path: namespace['lexical'](path), False)
check('lexical ordinary path remains a descriptor only', lambda: namespace['lexical']('/synthetic-only/file'))
for raw in (b'{"a":1,"a":2}', b'{"a":NaN}', b'{"a":Infinity}', b'{"a":1e999}'):
    check('strict JSON refuses ' + repr(raw), lambda raw=raw: namespace['strict_json'](raw), False)
for field in ('session_id', 'declared_input_count', 'actual_command_count', 'tool_exit_code',
              'root_count', 'member_count', 'file_count', 'file_bytes', 'accepted_HOL_replay_units_unchanged'):
    for replacement in (True, float(observation[field])):
        changed = copy.deepcopy(observation); changed[field] = replacement
        check('typed observation census ' + field + repr(replacement),
              lambda changed=changed: namespace['validate_inventory'](inventory, changed), False)
for field in ('auditor_reached', 'whole_generation_preservation_complete', 'usable_as_origin',
              'proof_acceptance', 'full_port_complete'):
    changed = copy.deepcopy(observation); changed[field] = True
    check('historical failure cannot widen ' + field,
          lambda changed=changed: namespace['validate_inventory'](inventory, changed), False)
first_file = next(name for name, item in inventory.items() if item['kind'] == 'file')
for field, replacement in [('nlink', 2), ('mode', stat.S_IFLNK | 0o777), ('sha256', 'A' * 64),
                           ('path', '/tmp/.env'), ('kind', 'socket'), ('size', False), ('uid', 0.0)]:
    changed = copy.deepcopy(inventory); changed[first_file][field] = replacement
    check('invalid inventory row ' + field, lambda changed=changed: namespace['validate_inventory'](changed, observation), False)
for mode in ('omit', 'extra', 'rename', 'duplicate path'):
    changed = copy.deepcopy(inventory)
    if mode == 'omit': changed.pop(first_file)
    elif mode == 'extra': changed['unexpected'] = copy.deepcopy(changed[first_file])
    elif mode == 'rename': changed['wrong-prefix'] = changed.pop(first_file)
    else:
        other = next(name for name, item in changed.items() if name != first_file and item['kind'] == 'file')
        changed[other]['path'] = changed[first_file]['path']
    check('finite inventory ' + mode, lambda changed=changed: namespace['validate_inventory'](changed, observation), False)
for field in ('execution_authorization', 'proof_acceptance', 'full_port_complete'):
    for value in (True, 0):
        changed = copy.deepcopy(plan); changed[field] = value
        check('source control plan nonauthority ' + field + repr(value), lambda changed=changed: namespace['validate_plan'](changed), False)
for field, value in [('rss_cap_bytes', 3 * 2**30), ('timeout_seconds', 600), ('reserve_bytes', 2 * 2**30),
                     ('sampling_seconds', 1), ('lock', '/tmp/other-lock')]:
    changed = copy.deepcopy(plan); changed['policy'][field] = value
    check('exact fixed policy ' + field, lambda changed=changed: namespace['validate_plan'](changed), False)
for field in namespace['BASE_PINS']:
    changed = copy.deepcopy(plan); changed['extra_controls'].pop(field)
    check('required metadata control ' + Path(field).name, lambda changed=changed: namespace['validate_plan'](changed), False)
changed = copy.deepcopy(plan); changed['extra_controls'][str(namespace['PLAN'])] = '1' * 64
check('source-control plan cannot require self hash', lambda: namespace['validate_plan'](changed), False)
changed = copy.deepcopy(plan); changed['extra_controls']['/workspace/.proof-native/unlisted'] = '1' * 64
check('no extra runtime path expansion', lambda: namespace['validate_plan'](changed), False)

# Exact recipe checks inspect supplied argv only. Never dispatch either guard.
argv = recipe['runner_command_argv']; sep = argv.index('--')
assert argv[:4] == [recipe['python']['path'], '-I', '-B', '-c']
assert argv[5:7] == [recipe['runner']['path'], recipe['runner']['sha256']]
assert argv[sep + 1:] == recipe['worker_command_argv']
assert recipe['worker_command_argv'][5:8] == [str(WORKER), hashlib.sha256(worker_source).hexdigest(), recipe['source_controls']['sha256']]
for flag, value in (('--timeout', '180'), ('--rss-gib', '2'), ('--reserve-gib', '7'), ('--lock', '/workspace/.proof-linux/proof.lock')):
    assert argv.count(flag) == 1 and argv[argv.index(flag) + 1] == value
inputs = [argv[index + 1] for index, value in enumerate(argv[:sep]) if value == '--input']
assert inputs == sorted(recipe['exact_input_sha256']) and len(inputs) == len(set(inputs))
assert all(item['path'] in recipe['exact_input_sha256'] and recipe['exact_input_sha256'][item['path']] == item['sha256']
           for item in inventory.values() if item['kind'] == 'file')
assert [argv[index + 1] for index, value in enumerate(argv[:sep]) if value == '--output'] == recipe['expected_output_paths']
assert recipe['actual_root_activation'] is None and recipe['actual_fresh_absence'] is None and recipe['actual_resources'] is None
for key in ('ready', 'actual_job_started', 'execution_authorization', 'usable_as_origin', 'proof_acceptance', 'full_port_complete'):
    assert recipe[key] is False
check('exact guarded runner/worker argv and all814 original file input labels', lambda: None)
guard_tree = ast.parse(argv[4]); guard_calls = [n for n in ast.walk(guard_tree) if isinstance(n, ast.Call)]
compiles = [n for n in guard_calls if isinstance(n.func, ast.Name) and n.func.id == 'compile']
assert len(compiles) == 1 and isinstance(compiles[0].args[0], ast.Name) and compiles[0].args[0].id == 'source'
assert {k.arg: ast.literal_eval(k.value) for k in compiles[0].keywords} == {'dont_inherit': True, 'optimize': 0}
assert argv[4] == recipe['worker_command_argv'][4]
check('both dispatch guards compile only checked buffer with fixed flags', lambda: None)

# Complete gzip validation over tiny synthetic byte streams in memory only.
class MemoryPath:
    def __init__(self, raw): self.raw = raw
    def open(self, mode):
        assert mode == 'rb'; return io.BytesIO(self.raw)
data = b'synthetic payload' + bytes(20000)
compressed = gzip.compress(data, mtime=0)
check('complete synthetic gzip EOF CRC length', lambda: namespace['complete_gzip'](MemoryPath(compressed)))
for label, raw in [('truncated footer', compressed[:-1]), ('truncated header', compressed[:5]),
                   ('trailing byte', compressed + b'x'), ('concatenated member', compressed + gzip.compress(b'x', mtime=0)),
                   ('bad CRC', compressed[:-8] + bytes([compressed[-8] ^ 1]) + compressed[-7:]),
                   ('bad size', compressed[:-4] + bytes([compressed[-4] ^ 1]) + compressed[-3:]),
                   ('empty envelope', b''), ('non-gzip prefix', b'prefix' + compressed)]:
    check('synthetic gzip ' + label, lambda raw=raw: namespace['complete_gzip'](MemoryPath(raw)), False)
for total, last in ((10240, 8192), (10240, 9216), (20480, 9216)):
    check('valid terminal tar padding ' + str((total, last)),
          lambda total=total, last=last: namespace['check_padding'](total, bytes(20480), last))
for total, tail, last in ((10240, bytes(20480), 9728), (10241, bytes(20480), 8192),
                         (20480, bytes(20480), 0), (10240, bytes(100), 8192),
                         (10240, bytes(20479) + b'x', 8192), (10240, bytes(20480), -1),
                         (True, bytes(20480), 0), (10240, bytearray(20480), 8192)):
    check('invalid terminal tar padding ' + repr((total, last, len(tail))),
          lambda total=total, tail=tail, last=last: namespace['check_padding'](total, tail, last), False)

expected = copy.deepcopy(inventory[first_file])
def member(row=expected, **changes):
    values = dict(mode=stat.S_IMODE(row['mode']), uid=row['uid'], gid=row['gid'], size=row['size'], linkname='',
                  pax_headers={'mtime': str(decimal.Decimal(row['mtime_ns']) / decimal.Decimal(10**9))},
                  isfile=lambda: row['kind'] == 'file', isdir=lambda: row['kind'] == 'directory')
    values.update(changes); return SimpleNamespace(**values)
check('exact file bytes and metadata', lambda: namespace['check_member'](member(), expected, expected['sha256']))
for key, value in [('mode', 0), ('uid', expected['uid'] + 1), ('gid', expected['gid'] + 1),
                   ('size', expected['size'] + 1), ('linkname', '/synthetic-only/target'),
                   ('pax_headers', {'mtime': '0'}), ('pax_headers', {'mtime': '0', 'atime': '0'}),
                   ('isfile', lambda: False)]:
    check('tar metadata refusal ' + key + str(type(value).__name__),
          lambda key=key, value=value: namespace['check_member'](member(**{key: value}), expected, expected['sha256']), False)
check('tar byte digest changed', lambda: namespace['check_member'](member(), expected, '0' * 64), False)
directory = next(item for item in inventory.values() if item['kind'] == 'directory')
check('directory zero payload metadata', lambda: namespace['check_member'](member(directory, size=0), directory, None))
check('directory nonzero payload refused', lambda: namespace['check_member'](member(directory, size=1), directory, None), False)

# Simulate directory names and metadata without original filesystem access.
tiny = {'root': {'path': '/synthetic-only/root', 'kind': 'directory'},
        'root/file': {'path': '/synthetic-only/root/file', 'kind': 'file'}}
opened_rows = []
class FakeDirectory:
    parents = ()
    def __init__(self, children): self.children = children
    def resolve(self, strict=True): return self
    def lstat(self): return SimpleNamespace(st_mode=stat.S_IFDIR | 0o700)
    def iterdir(self): return self.children
fake_dir = FakeDirectory(['/synthetic-only/root/file'])
old_lexical, old_row = namespace['lexical'], namespace['row']
namespace['lexical'] = lambda path: fake_dir
namespace['row'] = lambda path: opened_rows.append(path) or next(item for item in tiny.values() if item['path'] == path)
check('declared immediate child set only', lambda: namespace['inventory'](tiny))
for children in ([], ['/synthetic-only/root/file', '/synthetic-only/root/.env'], ['/synthetic-only/root/unlisted']):
    fake_dir.children = children; opened_rows.clear()
    check('unlisted/missing directory child refused before open ' + repr(children), lambda: namespace['inventory'](tiny), False)
    assert opened_rows == []
namespace['lexical'], namespace['row'] = old_lexical, old_row

# Opened descriptor identity: all stat data and file handles below are fictional.
stats = {key: expected[key] for key in namespace['STAT_KEYS']}
def st(changes=None): return SimpleNamespace(**{'st_' + k: (changes or {}).get(k, v) for k, v in stats.items()})
class FakeStream(io.BytesIO):
    def fileno(self): return 9
class FakeFile:
    parents = ()
    def __init__(self): self.final = False; self.changed = False
    def lstat(self): return st({'ino': stats['ino'] + 1}) if self.changed else st()
    def resolve(self, strict=True): return self
    def open(self, mode): return FakeStream(b'fictional source')
fake_file = FakeFile(); original_os = namespace['os']; namespace['os'] = SimpleNamespace(fstat=lambda fd: st())
def opened_fixture(change_path=False):
    with namespace['opened'](fake_file, expected) as stream:
        assert stream.read() == b'fictional source'
        if change_path: fake_file.changed = True
check('opened descriptor and path identity', opened_fixture)
namespace['os'] = SimpleNamespace(fstat=lambda fd: st({'ino': stats['ino'] + 1}))
check('different opened descriptor refused', opened_fixture, False)
namespace['os'] = SimpleNamespace(fstat=lambda fd: st())
check('path replacement during read refused', lambda: opened_fixture(True), False)
namespace['os'] = original_os

old_functions = {n.name: n for n in ast.parse(buffers[str(BASELINE)]).body if isinstance(n, ast.FunctionDef)}
new_functions = {n.name: n for n in ast.parse(worker_source).body if isinstance(n, ast.FunctionDef)}
assert ast.dump(old_functions['complete_gzip'], include_attributes=False) == ast.dump(new_functions['complete_gzip'], include_attributes=False)
check('complete_gzip exact baseline AST retained', lambda: None)
pure = False
assert not blocked and all(row['passed'] for row in checks)
result = {'schema': 'hol_completed_audit_failed_preservation_pure_tests_v1',
    'cases': checks, 'total': len(checks), 'passed': len(checks),
    'positive': sum(row['expected'] != 'refused' for row in checks),
    'negative': sum(row['expected'] == 'refused' for row in checks),
    'checked_sources': {path: hashlib.sha256(raw).hexdigest() for path, raw in buffers.items()},
    'prohibited_access_attempts': blocked, 'original_inventory_paths_dereferenced': False,
    'worker_main_runner_or_dispatch_guard_executed': False,
    'only_tiny_synthetic_gzip_streams_in_memory': True, 'actual_archive_created_or_read': False,
    'proof_acceptance': False, 'full_port_complete': False}
with DEST.open('x') as stream:
    json.dump(result, stream, indent=2, sort_keys=True); stream.write('\n')
print(json.dumps({'total': result['total'], 'passed': result['passed'], 'positive': result['positive'],
                  'negative': result['negative'], 'actual_archive_job': False, 'full_port_complete': False}))
