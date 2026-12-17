#!/usr/bin/env python3
"""Content and mode preserving retry archive for Linux Rocq compile-only evidence.

One independently pinned full tar.gz base, one retry, no dependency on another
retry. No tar extraction, tool execution, deserialization of code, or writes to
existing files. External compiler objects stay in their own archive.
"""
import argparse
from contextlib import contextmanager
from dataclasses import dataclass
import gzip
import hashlib
import io
import json
import lzma
import os
from pathlib import Path
import re
import stat
import struct
import tarfile
import zlib

import rocq_timeout

V4 = 'ef2d3892f4c04ea05c42c2ee6833526ab3d5af101e9456884374b5084a321a6e'
FORMAT = 'rocq_compile_retry_v1'
MAGIC = b'ROCQRETRY1\n'
MAX_FILE = 64 << 20
MAX_BYTES = 256 << 20
MAX_MANIFEST = 16 << 20
MAX_ROWS = 50000
FLAGS = {'proof_acceptance': False, 'full_port_complete': False}
READ = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
DIRECTORY = READ | os.O_DIRECTORY


def need(condition, message):
    if not condition:
        raise ValueError(message)


def check_trial_policy(identity, name, pin, actual):
    """Read the pinned compile contract without loading any archived code."""
    contract = identity['resource_contract']['compile']
    if identity['profile'] == 'main':
        expected = dict(contract)
    else:
        expected = dict(contract['baseline_compile_policy'])
        exceptions = [contract['exact_source_exception'], *contract['linux_pending_source_exceptions']]
        for item in exceptions:
            if item['module'] == name:
                expected = dict(contract['historical_compile_policy'])
                if item['source_sha256'] == pin:
                    expected['rss_cap_bytes'] = item['rss_cap_bytes']
                break
    expected['timeout_seconds'] = min(expected['timeout_seconds'], identity['trial_seconds'])
    need(actual == expected and all(type(actual[k]) is int for k in
         ('timeout_seconds', 'rss_cap_bytes', 'reserve_bytes')), 'short trial policy differs')


def digest(data):
    return hashlib.sha256(data).hexdigest()


def parse(data):
    def unique(pairs):
        doc = {}
        for k, v in pairs:
            need(k not in doc, 'duplicate JSON key')
            doc[k] = v
        return doc
    return json.loads(data, object_pairs_hook=unique)


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode('ascii')


def component(item):
    need(isinstance(item, str) and item not in ('', '.', '..') and '/' not in item
         and '\\' not in item and '\0' not in item and len(item.encode()) <= 255
         and not re.match(r'^[a-zA-Z]:', item), 'unsafe path component')
    return item


def parts(name):
    need(isinstance(name, str) and len(name) <= 4096 and name.count('/') < 32, 'bad name')
    return tuple(component(s) for s in name.split('/'))


@contextmanager
def directory(path):
    """Descend without following links, including in input and output parents."""
    p = Path(path)
    fd = os.open(p.anchor or '.', DIRECTORY)
    try:
        for name in p.parts[1 if p.anchor else 0:]:
            child = os.open(name, DIRECTORY, dir_fd=fd)
            os.close(fd)
            fd = child
        yield fd
    finally:
        os.close(fd)


def snapshot(st):
    return st.st_dev, st.st_ino, st.st_mode, st.st_size, st.st_ctime_ns, st.st_mtime_ns


def read_at(parent, name, expected=None, limit=MAX_FILE):
    with os.fdopen(os.open(component(name), READ, dir_fd=parent), 'rb') as f:
        st = os.fstat(f.fileno())
        need(stat.S_ISREG(st.st_mode) and st.st_size <= limit, 'unsupported size/type: ' + name)
        if expected is not None:
            need(snapshot(st) == snapshot(expected), 'file replaced: ' + name)
        data = f.read(st.st_size + 1)
        need(len(data) == st.st_size and snapshot(os.fstat(f.fileno())) == snapshot(st),
             'file changed during read: ' + name)
    return data


def read_path(path, expected):
    with directory(path.parent) as parent:
        data = read_at(parent, path.name)
    need(digest(data) == expected, 'archive hash mismatch: ' + path.name)
    return data


@dataclass(frozen=True)
class Entry:
    mode: int
    mtime: int
    data: bytes | None


def tree_ok(tree):
    need(0 < len(tree) <= MAX_ROWS, 'bad member count')
    total = 0
    for name, item in tree.items():
        if name:
            parts(name)
            parent = name.rpartition('/')[0]
            need(parent in tree and tree[parent].data is None, 'missing directory: ' + parent)
        else:
            need(item.data is None, 'bad root type')
        need(type(item.mode) is int and 0 <= item.mode <= 0o777, 'unsupported special file mode')
        need(type(item.mtime) is int and 0 <= item.mtime < 2**63, 'unsupported modification time')
        if item.data is not None:
            need(not name.endswith('.vo') and len(item.data) <= MAX_FILE, 'unexpected compiler object/size')
            total += len(item.data)
    need('' in tree and total <= MAX_BYTES, 'missing root or oversized archive')


def scan_fd(root, objects=False):
    """Read every entry. Skip only regular *.vo, optionally hashing those separately."""
    rows, obj = {}, {}
    total = 0
    def walk(fd, prefix):
        nonlocal total
        before = os.fstat(fd)
        rows[prefix] = Entry(stat.S_IMODE(before.st_mode), before.st_mtime_ns, None)
        for leaf in sorted(os.listdir(fd)):
            component(leaf)
            name = prefix + '/' + leaf if prefix else leaf
            parts(name)
            st = os.stat(leaf, dir_fd=fd, follow_symlinks=False)
            need(len(rows) + len(obj) < MAX_ROWS, 'excessive directory size')
            if stat.S_ISDIR(st.st_mode):
                child = os.open(leaf, DIRECTORY, dir_fd=fd)
                try:
                    need(snapshot(os.fstat(child)) == snapshot(st), 'directory replaced')
                    walk(child, name)
                finally:
                    os.close(child)
            else:
                need(stat.S_ISREG(st.st_mode) and st.st_nlink == 1, 'unsafe member: '+name)
                if name.endswith('.vo'):
                    if objects:
                        obj[name] = digest(read_at(fd, leaf, st))
                    continue
                total += st.st_size
                need(total <= MAX_BYTES, 'oversized tree')
                rows[name] = Entry(stat.S_IMODE(st.st_mode), st.st_mtime_ns, read_at(fd, leaf, st))
        need(snapshot(os.fstat(fd)) == snapshot(before), 'directory changed while scanning')
    walk(root, '')
    tree_ok(rows)
    return rows, obj


def scan(build, objects=False):
    component(build.name)
    with directory(build) as fd:
        return scan_fd(fd, objects)


def read_base(raw):
    """Read the complete tar namespace as inert bytes, never as extraction commands."""
    with gzip.GzipFile(fileobj=io.BytesIO(raw)) as gz:
        data = gz.read(MAX_BYTES + 1)
    need(len(data) <= MAX_BYTES, 'oversized base')
    tree, root = {}, None
    with tarfile.open(fileobj=io.BytesIO(data), mode='r:') as tar:
        for entry in tar:
            path = parts(entry.name)
            if root is None:
                root = path[0]
            name = '/'.join(path[1:])
            need(path[0] == root and name not in tree and len(tree) < MAX_ROWS,
                 'unexpected root or duplicate tar member')
            need(entry.type in (tarfile.REGTYPE, tarfile.AREGTYPE, tarfile.DIRTYPE)
                 and entry.sparse is None and 0 <= entry.size <= MAX_FILE,
                 'unsafe tar member: ' + name)
            if entry.isdir():
                need(not entry.size, 'nonempty tar directory')
                payload = None
            else:
                payload = tar.extractfile(entry).read()
                need(len(payload) == entry.size, 'short tar member')
            tree[name] = Entry(entry.mode, int(entry.mtime * 10**9), payload)
        need(len(data) - tar.offset >= 1024 and not any(data[tar.offset:]),
             'trailing tar contents or missing terminator')
    tree_ok(tree)
    return root, tree


def indexes(data):
    """Index whole lines of one file. Never use a sibling retry as input."""
    offset, table = 0, {}
    for line in data.splitlines(True):
        if len(line) >= 12:
            table[line] = offset
        offset += len(line)
    return table


def recipe(old, data, literals):
    if data == old:
        return None
    result = []
    # Short files and new members are literals. All offsets refer to the same base path.
    if old and len(data) > 192 and len(old) <= 8 << 20 and len(data) <= 8 << 20:
        table = indexes(old)
        for line in data.splitlines(True):
            pos = table.get(line)
            last = result[-1] if result else None
            if pos is not None:
                if isinstance(last, list) and last[0] + last[1] == pos:
                    last[1] += len(line)
                else:
                    result.append([pos, len(line)])
            else:
                literals.extend(line)
                if isinstance(last, int):
                    result[-1] += len(line)
                else:
                    result.append(len(line))
    elif data:
        literals.extend(data)
        result.append(len(data))
    return result


def pack_bytes(base, base_hash, name, tree):
    component(name)
    tree_ok(tree)
    literals, rows = bytearray(), []
    for path, item in sorted(tree.items()):
        row = [path, item.mode, item.mtime]
        if item.data is not None:
            old = base[path].data if path in base else None
            row += [len(item.data), digest(item.data), recipe(old, item.data, literals)]
        rows.append(row)
    manifest = encode(dict(schema=FORMAT, base_sha256=base_hash, root=name, entries=rows, **FLAGS))
    need(len(manifest) <= MAX_MANIFEST, 'oversized index')
    plain = struct.pack('>I', len(manifest)) + manifest + literals
    need(len(plain) <= MAX_BYTES, 'oversized payload')
    data = MAGIC + lzma.compress(plain, preset=4)
    need(len(data) <= MAX_FILE, 'oversized retry')
    return data


def decode(base, base_hash, data):
    need(data.startswith(MAGIC), 'bad retry header')
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=64 << 20)
    plain = decoder.decompress(data[len(MAGIC):], max_length=MAX_BYTES + 1)
    need(decoder.eof and not decoder.unused_data and 4 <= len(plain) <= MAX_BYTES,
         'short, oversized or trailing payload')
    n = struct.unpack('>I', plain[:4])[0]
    need(n <= MAX_MANIFEST and n+4 <= len(plain), 'invalid index length')
    meta = parse(plain[4:4+n])
    need(set(meta) == {'schema','root','base_sha256','entries',*FLAGS}
         and meta['schema'] == FORMAT and meta['base_sha256'] == base_hash
         and all(meta[k] is False for k in FLAGS), 'wrong base or schema')
    root = component(meta['root'])
    rows = meta['entries']
    need(type(rows) is list and len(rows) <= MAX_ROWS, 'bad index')
    cursor, total, tree = 4+n, 0, {}
    for row in rows:
        need(type(row) is list and len(row) in (3, 6), 'invalid entry')
        path, mode, stamp = row[:3]
        if path != '':
            parts(path)
        need(path not in tree, 'duplicate retry member')
        payload = None
        if len(row) == 6:
            size, expected, ops = row[3:]
            need(type(size) is int and 0 <= size <= MAX_FILE, 'invalid file size')
            total += size
            need(total <= MAX_BYTES, 'excessive output')
            old = base[path].data if path in base else None
            if ops is None:
                need(old is not None, 'absent base file')
                payload = old
            else:
                need(type(ops) is list, 'invalid copy program')
                out = bytearray()
                for op in ops:
                    if type(op) is int:
                        need(0 < op <= size-len(out) and cursor+op <= len(plain), 'bad literal')
                        out.extend(plain[cursor:cursor+op])
                        cursor += op
                    else:
                        need(type(op) is list and len(op)==2 and all(type(i) is int for i in op),
                             'bad copy type')
                        pos, length = op
                        need(old is not None and 0 <= pos and 0 < length <= size-len(out)
                             and pos+length <= len(old), 'bad copy range')
                        out.extend(old[pos:pos+length])
                payload = bytes(out)
            need(len(payload)==size and digest(payload)==expected, 'member hash mismatch: '+path)
        tree[path] = Entry(mode, stamp, payload)
    need(cursor==len(plain), 'unused literal bytes')
    tree_ok(tree)
    return root, tree


def validate(name, tree, objects=None):
    """Check internal Linux build joins. No path in any JSON file is opened."""
    return _validate(name, tree, objects, None)


def validate_interrupted(name, tree, report, objects=None):
    """Storage only. Check one of three published operator-interrupted verdict runs."""
    from restore_rocq_origins import TIMED_STOPS
    need(name in TIMED_STOPS and digest(report) == TIMED_STOPS[name], 'unreviewed operator stop')
    tool = parse(report)['result']
    need(tool['exit_code'] == 0, 'failed operator stop')
    return _validate(name, tree, objects, parse(tool['output']))


def _validate(name, tree, objects, manual):
    files = {p:i.data for p,i in tree.items() if i.data is not None}
    hashes = {p:digest(data) for p,data in files.items()}
    def doc(path):
        need(path in files, 'missing metadata: ' + path)
        return parse(files[path])

    identity = doc('identity.json')
    plan = doc('source-plan.json')
    pins = doc('source-pins.json')
    result = doc('result.json')
    order = doc('coqdep.json')
    adj = doc('dependency-adjacency.json')
    need(identity['schema']=='rocq_incremental_linux_identity_v1'
         and result['schema']=='rocq_incremental_linux_result_v1'
         and identity['compile_only'] is True and result['compile_only'] is True
         and result['recursive_kernel_checked'] is False and result['partial_certificate_issued'] is False
         and all(d[k] is False for d in [result,identity,plan] for k in FLAGS), 'not compile-only evidence')
    need(identity['plan_sha256']==hashes['source-plan.json']
         and identity['source_pins_sha256']==hashes['source-pins.json'], 'plan or pins mismatch')
    entries = plan['modules']
    names = set(entries)
    need(plan['schema']==1 and names and len(names)==plan['module_count']
         and type(plan['targets']) is list and len(plan['targets'])==len(set(plan['targets']))
         and all(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', n) for n in names)
         and pins == {n:e['sha256'] for n,e in entries.items()}, 'bad source pins')
    need({p for p in files if p.endswith('.v') and '/' not in p} == {n+'.v' for n in names}
         and all(hashes[n+'.v']==pins[n] for n in names), 'missing or altered staged source')
    links = adj['imports']
    need(links == {n:e['imports'] for n,e in entries.items()}, 'dependency graph mismatch')
    for sequence in (plan['order'], order['order']):
        seen = set()
        for n in sequence:
            need(n in names and n not in seen and len(set(links[n])) == len(links[n])
                 and set(links[n]) <= seen, 'bad dependency order')
            seen.add(n)
        need(seen == names, 'incomplete module order')
    todo = list(plan['targets'])
    seen = set()
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(links[n])
    need(seen==names, 'unreachable module')

    new, reused = result['compiled_modules'], result['reused_modules']
    failed, blocked = result['failed_modules'], result['blocked_modules']
    success = set(new) | set(reused)
    all_seen = success | set(failed) | set(blocked)
    need(len(all_seen)==sum(map(len,(new,reused,failed,blocked))) and all_seen <= names,
         'inconsistent module accounting')
    need({p for p in files if p.startswith('compiled/') and p.endswith('.json')}
         == {'compiled/'+n+'.json' for n in success}, 'missing or extra marker')
    markers = {n:doc('compiled/'+n+'.json') for n in success}
    outputs = {n+'.vo':m['object_sha256'] for n,m in markers.items()}
    need(all(re.fullmatch(r'[0-9a-f]{64}',h) for h in outputs.values()), 'bad object hash')
    if objects is not None:
        need(outputs == objects, 'missing, extra or altered compiler object')
    prior = result['origin_metadata_and_artifact_hashes']
    origins = {row['path']:row['identity_sha256'] for row in identity['origins']}
    need(len(origins) == len(identity['origins'])
         and all(re.fullmatch(r'[0-9a-f]{64}',h) for h in prior.values())
         and all(prior[path+'/identity.json']==h for path,h in origins.items()),
         'invalid origin metadata')
    for n,m in markers.items():
        need(m['module']==n and all(m[k] is False for k in FLAGS) and m['source_sha256']==pins[n]
             and m['dependencies']=={d:{'object_sha256':outputs[d+'.vo']} for d in links[n]},
             'invalid source or dependency marker: '+n)
        if n in new:
            need(m['kind']=='compiled', 'wrong compile marker')
        else:
            previous, rc = m['origin_marker'], m['original_compile_receipt']
            root = previous['path'].rpartition('/compiled/')[0]
            need(m['kind']=='reused_successful_linux_compile'
                 and root in origins and previous['path']==root+'/compiled/'+n+'.json'
                 and prior[root+'/'+n+'.vo']==m['object_sha256']
                 and prior[previous['path']] == previous['sha256']
                 and prior[rc['receipt']] == rc['receipt_sha256'], 'broken origin reference')

    refs = result['commands']
    need(len(refs) >= 5, 'missing preflight commands')
    first = refs[0]['receipt']
    wd, sep, _ = first.rpartition('/evidence/')
    need(sep and wd.startswith('/') and wd.endswith('/'+name), 'incorrect original build path')
    parts(wd[1:])
    prefix = wd+'/'
    def relative(path):
        need(path.startswith(prefix), 'nonlocal input reference')
        local = path[len(prefix):]
        parts(local)
        return local
    controls = {relative(p):h for p,h in identity['helper_snapshots'].items()}
    helpers = {'controls/'+p.rsplit('/',1)[-1]:h for p,h in identity['helpers'].items()}
    need(controls==helpers and controls['controls/rocq_incremental.py']==identity['driver_sha256']
         and len(helpers)==len(identity['helpers'])
         and all(p in hashes and hashes[p]==h for p,h in controls.items()), 'helper mismatch')
    for path in ('identity.json','source-plan.json','source-pins.json'):
        controls[path] = hashes[path]
    flags = ['-time'] if identity.get('compiler_timing') else []
    if 'trial_seconds' in identity:
        need(type(identity['trial_seconds']) is int and identity['trial_seconds']==45
             and identity.get('keep_going') is True and identity.get('compiler_timing') is True,
             'invalid short trial identity')
    sources = [n+'.v' for n in plan['order']]
    config = [('coqc',['--version']), ('ocamlc',['-version']), ('coqc',['-where']),
              ('coqdep',['-sort','-R','.','ConLeche',*sources]),
              ('coqdep',['-R','.','ConLeche',*sources])]
    local_commands = {}
    receipts = set()
    stop = None
    for j,ref in enumerate(refs):
        path = relative(ref['receipt'])
        dirs = parts(path)
        need(len(dirs)==3 and dirs[0]=='evidence' and dirs[-1]=='receipt.json'
             and path not in receipts and path in hashes and hashes[path]==ref['receipt_sha256'],
             'missing, duplicate or altered receipt')
        receipts.add(path)
        rc = doc(path)
        folder = path.rpartition('/')[0]+'/'
        ev = rc['evidence_files']
        need(rc['schema']==1 and {'request.json','samples.jsonl','admission.json','command.log'} <= set(ev)
             and 'receipt.json' not in ev and all(folder+component(k) in hashes
                 and hashes[folder+k]==v for k,v in ev.items()),
             'missing or altered evidence: '+path)
        rq = doc(folder+'request.json')
        need(all(rq[key]==rc[key] for key in ('cwd','inputs','expected_outputs','command','policy',
                                              'executable','runner_sha256','started_utc'))
             and rc['cwd']==wd and all(d[k] is False for d in (rq,rc) for k in FLAGS)
             and rc['runner_sha256']==controls['controls/linux_job.py'], 'request mismatch')
        command = rc['command']
        ok = rc['status']=='command_passed_not_proof_accepted'
        inputs = controls.copy()
        expected = []
        if j < 5:
            tool, args = config[j]
            need(ok, 'preflight did not finish')
            if j >= 3:
                inputs.update({n+'.v':pins[n] for n in names})
                record = order if j==3 else adj
                need(all(record[k]==v for k,v in ref.items()), 'bad dependency receipt join')
        else:
            tool = 'coqc'
            n = command[-1].removesuffix('.v')
            need(n in names and n not in local_commands, 'duplicate or unknown compile')
            if 'trial_seconds' in identity:
                check_trial_policy(identity, n, pins[n], rc['policy'])
            local_commands[n] = ref
            args = ['-q',*flags,'-R','.','ConLeche',n+'.v']
            inputs[n+'.v'] = pins[n]
            inputs.update({d+'.vo':outputs[d+'.vo'] for d in links[n]})
            expected = [prefix+n+'.vo']
            if ok:
                need(n in new and all(markers[n][k]==v for k,v in ref.items())
                     and markers[n]['resource_policy']==rc['policy'], 'compile receipt mismatch')
            elif manual is not None and j == len(refs)-1:
                # As in restore_rocq_origins.timed_stop, join the recorded
                # worker identity to the exact request, runtime and final log.
                leader = rc['leader']
                need(n not in all_seen and result['failure'] == 'unexpected compiler failure'
                     and identity.get('keep_going') is True and flags == ['-time']
                     and rc['status'] == 'command_failed' and rc['exit_code'] == -15
                     and rc['failure'] == 'RuntimeError: nonzero command exit'
                     and manual['action'] == 'operator stop in timed diagnostic'
                     and manual['signal'] == 'SIGTERM' and all(manual[k] is False for k in FLAGS)
                     and manual['request'] == prefix+folder+'request.json'
                     and 0 < manual['elapsed'] <= rc['elapsed_seconds']
                     and manual['pid'] == leader['pid'] == leader['pgrp']
                     and all(manual['identity'][k] == leader[k]
                             for k in ('pid', 'ppid', 'pgrp', 'start_ticks'))
                     and manual['log_sha256'] == ev['command.log']
                     and files[folder+'command.log'].splitlines()[-1] == manual['last'].encode(),
                     'wrong operator stop')
                stop = n
            elif rc['status']=='resource_stopped' and n in failed:
                # A supervised compiler timeout can block just its dependency
                # subtree. Legacy terminal stops remain outside all_seen.
                need(identity.get('keep_going') is True and identity.get('compiler_timing') is True
                     and failed[n]==ref and n+'.vo' not in files, 'invalid continued stop')
                try:
                    rocq_timeout.verify_timeout(rc, rq, doc(folder+'admission.json'),
                                                map(parse, io.BytesIO(files[folder+'samples.jsonl'])))
                except (TypeError, KeyError, OverflowError) as error:
                    raise ValueError('invalid continued stop') from error
            elif rc['status']=='resource_stopped':
                need(j==len(refs)-1 and n not in all_seen and type(rc['exit_code']) is int and rc['exit_code']!=0
                     and rc.get('failure'), 'invalid resource stop')
                stop = n
            else:
                need(rc['status']=='command_failed' and rc['exit_code']==1
                     and rc.get('failure') and failed.get(n)==ref, 'failure receipt mismatch')
        need(command[0].endswith('/'+tool) and command[1:]==args
             and rc['executable']['sha256']==identity['tool_sha256'][tool]
             and rc['expected_outputs']==expected
             and rc['inputs']=={prefix+p:h for p,h in inputs.items()}, 'unexpected tool or input set')
        if ok:
            need(rc['exit_code']==0 and rc['failure'] is None and 'final-memory.json' in ev
                 and rc['outputs']=={p:outputs[relative(p)] for p in expected}, 'invalid success')
        else:
            need(not rc.get('outputs'), 'unexpected output on failure')
    need(receipts=={p for p in files if p.startswith('evidence/') and p.endswith('/receipt.json')},
         'unlisted receipts')
    if manual is not None:
        need(stop is not None and rc['status'] == 'command_failed', 'missing operator stop')
    sequence = order['order']
    end = sequence.index(stop) if stop else len(sequence)
    need(all_seen==set(sequence[:end]), 'incomplete build result')
    for group in (new,reused):
        members = set(group)
        need([n for n in sequence if n in members] == group, 'wrong module order')
    attempted = set(new) | set(failed) | {stop}
    need(list(local_commands)==[n for n in sequence if n in attempted],
         'missing or reordered compile receipt')
    for n in blocked:
        need(blocked[n] and blocked[n]==[d for d in links[n] if d not in success], 'bad blocked edge')
    if stop or failed:
        need(result['status']=='failed' and result['failure'], 'missing failure')
    else:
        need(result['status']=='compiled_diagnostic_not_kernel_checked' and not blocked
             and not result.get('failure'), 'wrong successful status')
    return {'build':name,'modules':len(names),'new':len(new),'reused':len(reused),
            'failed':len(failed),'blocked':len(blocked),'resource_stop':stop if manual is None else None,
            **({} if manual is None else {'operator_stop':stop}),
            'commands':len(receipts),'files':len(files),'directories':len(tree)-len(files),
            'retained_bytes':sum(map(len,files.values())), **FLAGS}


def set_meta(fd, item):
    os.fchmod(fd, item.mode)
    os.utime(fd, ns=(item.mtime, item.mtime))


def create_file(parent, name, data, meta=None):
    fd = os.open(component(name), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                 0o600, dir_fd=parent)
    with os.fdopen(fd, 'wb') as out:
        out.write(data)
        out.flush()
        if meta:
            set_meta(fd, meta)


def reconstruct(parent_path, name, tree):
    """The destination must be absent. Directory creation reserves its name atomically."""
    tree_ok(tree)
    members = {}
    for path in sorted(tree):
        if path:
            members.setdefault(path.rpartition('/')[0], []).append(path)

    def write_dir(parent, leaf, path):
        os.mkdir(component(leaf), 0o700, dir_fd=parent)
        fd = os.open(leaf, DIRECTORY, dir_fd=parent)
        try:
            for member in members.get(path, ()):
                item = tree[member]
                sub = member.rsplit('/', 1)[-1]
                if item.data is None:
                    write_dir(fd, sub, member)
                else:
                    create_file(fd, sub, item.data, item)
            set_meta(fd, tree[path])
            if not path:
                need(scan_fd(fd)[0] == tree, 'restored tree differs')
        finally:
            os.close(fd)

    with directory(parent_path) as parent:
        write_dir(parent, name, '')


def pack(base, base_hash, build, output):
    need(not output.resolve().is_relative_to(build.resolve()), 'output inside input tree')
    tree, obj = scan(build, True)
    report = validate(build.name, tree, obj)
    data = pack_bytes(base, base_hash, build.name, tree)
    need(decode(base, base_hash, data) == (build.name, tree), 'encoded retry differs')
    # Includes source, local receipt, log and object hashes. Refuse changes after capture.
    need(scan(build, True)==(tree, obj), 'build changed during packing')
    with directory(output.parent) as parent:
        create_file(parent, output.name, data)
        need(read_at(parent, output.name)==data, 'archive readback failed')
    return {**report,'archive_bytes':len(data),'archive_sha256':digest(data)}


def unpack(base, base_hash, archive, expected, destination=None, compare=None):
    data = read_path(archive, expected)
    name, tree = decode(base, base_hash, data)
    report = validate(name, tree)
    if compare is not None:
        need(compare.name == name and scan(compare)[0]==tree, 'non-object build tree differs')
    if destination is not None:
        reconstruct(destination, name, tree)
    return {**report,'archive_bytes':len(data),'archive_sha256':expected,
            'restored':destination is not None,'compared':compare is not None}


def main(argv=None):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--base', required=True, type=Path, help='full compile-only build.tar.gz')
    cli.add_argument('--base-sha256', default=V4, help='trusted base digest, default is suffix v4')
    commands = cli.add_subparsers(dest='action',required=True)
    put = commands.add_parser('pack')
    put.add_argument('build',type=Path)
    put.add_argument('archive',type=Path)
    for action in ('verify','restore'):
        get = commands.add_parser(action)
        get.add_argument('archive',type=Path)
        get.add_argument('--sha256',required=True,help='trusted retry archive digest')
        get.add_argument('--compare',type=Path,help='compare to live tree excluding *.vo')
        if action=='restore':
            get.add_argument('--into',required=True,type=Path,help='existing parent of absent build directory')
    args=cli.parse_args(argv)
    try:
        base_name, base = read_base(read_path(args.base,args.base_sha256))
        validate(base_name,base)
        if args.action=='pack':
            result = pack(base,args.base_sha256,args.build,args.archive)
        else:
            result = unpack(base,args.base_sha256,args.archive,args.sha256,
                            getattr(args,'into',None),args.compare)
    except (KeyError, IndexError, TypeError, AttributeError, ValueError, RuntimeError, OverflowError,
            EOFError, OSError, tarfile.TarError, lzma.LZMAError, zlib.error) as error:
        cli.exit(2,'archive rejected: '+str(error)+'\n')
    print(json.dumps({'base_sha256':args.base_sha256,**result},sort_keys=True))


if __name__ == '__main__':
    main()
