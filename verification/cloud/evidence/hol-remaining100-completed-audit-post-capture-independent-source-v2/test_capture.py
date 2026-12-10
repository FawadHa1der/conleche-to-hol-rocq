"""Independent SOURCE checks: fictional metadata, mocked filesystem, no actual capture."""
import ast
import copy
import hashlib
import json
import shlex
import stat
from pathlib import Path, PurePosixPath
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
PACKET = BASE / 'hol-remaining100-completed-audit-post-capture-source-v2'
SOURCE = PACKET / 'capture.py'
source = SOURCE.read_bytes()
assert hashlib.sha256(source).hexdigest() == '9edcbffa5b4b3e8fb6b82f2a979a614c5701cd0a0e70c336cd076d86e43c9398'
ns = {'__name__': '_reviewed_source_not_main', '__file__': str(SOURCE)}
exec(compile(source, str(SOURCE), 'exec'), ns)
peer = {'__name__': '_peer_source_only'}
peer_bytes = (PACKET / 'actual-peer-contract.py').read_bytes()
assert hashlib.sha256(peer_bytes).hexdigest() == 'cecc6f5d7411360bbdab66878b6b3ecdc483088f4e403e5a49352f283bcea6d3'
exec(compile(peer_bytes, '<peer-source-only>', 'exec'), peer)
vp = BASE / 'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'
vb = vp.read_bytes()
assert hashlib.sha256(vb).hexdigest() == '35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'
v = {'__name__': '_pure_collection_only', '__file__': str(vp)}
exec(compile(vb, str(vp), 'exec'), v)
checks = []


def test(name, accepts, fn):
    try:
        fn()
    except (ValueError, KeyError, TypeError) as error:
        if accepts:
            raise AssertionError(name + ': ' + str(error)) from error
        checks.append({'name': name, 'expected': 'refusal', 'passed': True})
    else:
        if not accepts:
            raise AssertionError(name + ': unexpectedly accepted')
        checks.append({'name': name, 'expected': 'acceptance', 'passed': True})


def changed(value, action):
    value = copy.deepcopy(value)
    action(value)
    return value


py = str(ns['SELECTED_PYTHON'])
pysha = ns['SELECTED_PYTHON_SHA']
test('exact pinned interpreter descriptor', True, lambda: ns['descriptor']({'path': py, 'sha256': pysha}))
for name, p, h in [('different digest', py, '1' * 64), ('same hash sibling', py + '.other', pysha),
                   ('same hash parent', str(PurePosixPath(py).parent), pysha),
                   ('canonical parent escape', str(PurePosixPath(py).parent) + '/../bin/python3.12', pysha),
                   ('double slash alias', py.replace('/opt/', '/opt//'), pysha),
                   ('other opt binary', '/opt/other/python3.12', pysha)]:
    test('interpreter ' + name, False, lambda p=p, h=h: ns['pin_map']({p: h}))

# No Path/OS operation below reaches a real filesystem. All names are fictional.
leaf = '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/fictional-independent-leaf.json'
payload = b'{"fictional":true}\n'
nodes, content, fds, entries, resolutions = {}, {}, {}, {}, {}
effects = {'open': None, 'read': None, 'fstat': None, 'lstat': None}
serial = [0]


def info(name, mode=stat.S_IFDIR | 0o755, nlink=2, size=0):
    return SimpleNamespace(st_dev=7, st_ino=int(hashlib.sha256(name.encode()).hexdigest()[:8], 16),
                           st_mode=mode, st_nlink=nlink, st_size=size, st_mtime_ns=101, st_ctime_ns=202)


class FakePath:
    def __init__(self, value): self.value = PurePosixPath(str(value))
    def __str__(self): return str(self.value)
    def __hash__(self): return hash(str(self))
    def __eq__(self, other): return str(self) == str(other)
    def __truediv__(self, other): return FakePath(self.value / str(other))
    @property
    def parent(self): return FakePath(self.value.parent)
    @property
    def parents(self): return tuple(FakePath(p) for p in self.value.parents)
    @property
    def parts(self): return self.value.parts
    @property
    def name(self): return self.value.name
    def is_relative_to(self, other): return self.value.is_relative_to(str(other))
    def lstat(self):
        if effects['lstat']: effects['lstat'](str(self))
        return copy.copy(nodes.get(str(self), info(str(self))))
    def resolve(self, strict=True): return FakePath(resolutions.get(str(self), str(self)))


class Scan:
    def __init__(self, directory): self.directory = str(directory)
    def __enter__(self):
        class Entry:
            def __init__(self, parent, name): self.parent, self.name = parent, name
            def stat(self, follow_symlinks):
                assert follow_symlinks is False
                return copy.copy(nodes[self.parent + '/' + self.name])
        return iter(Entry(self.directory, name) for name in entries[self.directory])
    def __exit__(self, *unused): return False


class FakeOS:
    O_RDONLY, O_NONBLOCK, O_NOFOLLOW = 0, 1, 2
    @staticmethod
    def open(path, flags):
        assert flags == 3
        if effects['open']: effects['open'](str(path))
        serial[0] += 1
        fds[serial[0]] = [str(path), 0]
        return serial[0]
    @staticmethod
    def fstat(fd):
        if effects['fstat']: effects['fstat'](fds[fd][0])
        return copy.copy(nodes[fds[fd][0]])
    @staticmethod
    def read(fd, count):
        name, offset = fds[fd]
        if effects['read']: effects['read'](name)
        data = content[name][offset:offset + count]
        fds[fd][1] += len(data)
        return data
    @staticmethod
    def close(fd): del fds[fd]
    @staticmethod
    def scandir(directory): return Scan(directory)


ns['Path'], ns['os'] = FakePath, FakeOS


def fresh():
    nodes.clear(); content.clear(); fds.clear(); entries.clear(); resolutions.clear()
    effects.update({key: None for key in effects})
    nodes[leaf] = info(leaf, stat.S_IFREG | 0o644, 1, len(payload))
    content[leaf] = payload
    return ns['FiniteCapture']({leaf: hashlib.sha256(payload).hexdigest()})


def stable():
    cap = fresh()
    assert cap.read(leaf) == payload
    result = cap.finish()
    assert result[leaf]['before'] == result[leaf]['after'] and cap.total == len(payload)
test('stable full mock read and rehash', True, stable)


def mutation_read(kind):
    cap = fresh()
    if kind == 'open inode': effects['open'] = lambda p: setattr(nodes[p], 'st_ino', nodes[p].st_ino + 1)
    if kind == 'read ctime': effects['read'] = lambda p: setattr(nodes[p], 'st_ctime_ns', nodes[p].st_ctime_ns + 1)
    if kind == 'short bytes': content[leaf] = payload[:-1]
    if kind == 'growing bytes': content[leaf] = payload + b'X'
    if kind == 'wrong bytes': content[leaf] = b'X' + payload[1:]
    if kind == 'symlink leaf': nodes[leaf].st_mode = stat.S_IFLNK | 0o777
    if kind == 'directory leaf': nodes[leaf].st_mode = stat.S_IFDIR | 0o755
    if kind == 'multilink leaf': nodes[leaf].st_nlink = 2
    if kind == 'symlink parent': nodes[str(PurePosixPath(leaf).parent)] = info('parent', stat.S_IFLNK | 0o777)
    if kind == 'alias parent': resolutions[str(PurePosixPath(leaf).parent)] = '/fictional/alias'
    cap.read(leaf)
for kind in ['open inode', 'read ctime', 'short bytes', 'growing bytes', 'wrong bytes', 'symlink leaf',
             'directory leaf', 'multilink leaf', 'symlink parent', 'alias parent']:
    test('mock read refuses ' + kind, False, lambda kind=kind: mutation_read(kind))


def mutation_finish(kind):
    cap = fresh(); cap.read(leaf)
    if kind == 'content': content[leaf] = payload[:-1] + b'X'
    if kind == 'inode': nodes[leaf].st_ino += 1
    if kind == 'mtime': nodes[leaf].st_mtime_ns += 1
    if kind == 'ancestor':
        p = str(PurePosixPath(leaf).parent); nodes[p] = info(p); nodes[p].st_ino += 1
    cap.finish()
for kind in ['content', 'inode', 'mtime', 'ancestor']:
    test('mock final rehash refuses ' + kind, False, lambda kind=kind: mutation_finish(kind))


def membership_case(kind):
    cap = fresh()
    jobs = '/workspace/.proof-native/fictional-audit-jobs'
    attempt = jobs + '/20300101T000000-fictional'
    audit = '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/fictional-audit-output'
    recipe = {'job_evidence': jobs, 'audit_directory': audit}
    expected = {jobs: [PurePosixPath(attempt).name], attempt: sorted(['request.json','admission.json','command.log','samples.jsonl','final-memory.json','receipt.json']), audit: ['admission.json','completed-audit.json']}
    entries.update(copy.deepcopy(expected))
    for parent, names in entries.items():
        nodes[parent] = info(parent)
        for name in names:
            p = parent + '/' + name
            nodes[p] = info(p) if parent == jobs else info(p, stat.S_IFREG | 0o644, 1, 1)
    if kind == 'extra attempt': entries[jobs].append('unexpected'); nodes[jobs+'/unexpected'] = info('unexpected')
    if kind == 'missing receipt': entries[attempt].remove('receipt.json')
    if kind == 'extra audit output': entries[audit].append('other.json'); nodes[audit+'/other.json'] = info('other', stat.S_IFREG|0o644, 1, 1)
    if kind == 'symlink attempt': nodes[attempt].st_mode = stat.S_IFLNK | 0o777
    if kind == 'symlink report': nodes[audit+'/completed-audit.json'].st_mode = stat.S_IFLNK | 0o777
    if kind == 'multilink request': nodes[attempt+'/request.json'].st_nlink = 2
    if kind == 'forged expected membership': expected[audit].append('forged')
    if kind == 'wrong attempt parent': attempt = jobs + '-other/20300101T000000-fictional'
    result = cap.membership(expected, recipe, {'path': attempt+'/receipt.json', 'sha256': 'a'*64})
    assert result == expected
test('exact three mock directory inventories', True, lambda: membership_case('stable'))
for kind in ['extra attempt', 'missing receipt', 'extra audit output', 'symlink attempt', 'symlink report',
             'multilink request', 'forged expected membership', 'wrong attempt parent']:
    test('membership refuses ' + kind, False, lambda kind=kind: membership_case(kind))

# Real pinned pure collection parser through the exact adapter, with invented returns.
argv = ['/fictional/python', '-I', '-B', '-c', 'fictional source', '--plan-sha256', 'a'*64]
summary = {'schema': 'fictional_capture_summary', 'proof_acceptance': False, 'full_port_complete': False}
output = v['canon'](summary) + '\n'
args = {'cmd': shlex.join(argv), 'workdir': v['ROOT'], 'yield_time_ms': 1000, 'max_output_tokens': 1000}
def raw(text, final=True):
    row = {'chunk_id':'fictional', 'wall_time_seconds':0.1, 'original_token_count':1, 'output':text}
    row.update({'exit_code':0} if final else {'session_id':777})
    return row
start = {'tool':'exec_command', 'arguments':args, 'tool_result':raw(output)}
collection = {'schema':'hol_completed_audit_post_capture_actual_tool_collection_v1','recorded_utc':'2030-01-01T00:00:03Z',
              'session_id':None, **start, 'start':start, 'collections':[], 'direct_tool_terminal_collected':True,
              'proof_acceptance':False,'full_port_complete':False}
def check(c): return peer['validate_capture_collection'](c, argv, summary, v['validate_collection'])
test('adapter exact direct terminal', True, lambda: check(collection))
pollstart = {'tool':'exec_command','arguments':args,'tool_result':raw(output[:17],False)}
poll = {'tool':'write_stdin','arguments':{'session_id':777,'yield_time_ms':1000,'max_output_tokens':1000},
        'tool_result':raw(output[17:]),'recorded_utc':'2030-01-01T00:00:02Z'}
polled = {**collection, 'session_id':777,'start':pollstart,'collections':[poll],**{k:poll[k] for k in ('tool','arguments','tool_result')}}
test('adapter exact split tool returns', True, lambda: check(polled))
for name, action in {
    'omitted poll': lambda x:x.update(collections=[]),
    'lost stdout': lambda x:x['start']['tool_result'].update(output=''),
    'extra stdout': lambda x:x['start']['tool_result'].update(output='unretained\n'+x['start']['tool_result']['output']),
    'terminal inferred from disk': lambda x:x['collections'][-1]['tool_result'].pop('exit_code'),
    'boolean zero': lambda x:x['collections'][-1]['tool_result'].update(exit_code=False),
    'wrong session': lambda x:x['collections'][-1]['arguments'].update(session_id=778),
    'injected stdin': lambda x:x['collections'][-1]['arguments'].update(chars='x'),
    'wrapper dispatch': lambda x:x['start']['arguments'].update(cmd='sh -c '+x['start']['arguments']['cmd']),
    'acceptance': lambda x:x.update(proof_acceptance=True),
    'wrong capture schema': lambda x:x.update(schema='other'),
    'extra top field': lambda x:x.update(extra=True),
}.items():
    test('adapter refuses '+name, False, lambda action=action:check(changed(polled,action)))

result = {'schema':'hol_completed_audit_post_capture_independent_pure_tests_v2', 'passed':True,
          'source_sha256':hashlib.sha256(source).hexdigest(),
          'positive':sum(x['expected']=='acceptance' for x in checks),
          'refusal':sum(x['expected']=='refusal' for x in checks),'checks':checks,
          'actual_capture_main_or_loader_executed':False,'full_actual_post_validate_executed':False,
          'actual_metadata_or_interpreter_read':False,'execution_authorization':False,
          'proof_acceptance':False,'full_port_complete':False}
print(json.dumps(result,sort_keys=True,indent=2))
