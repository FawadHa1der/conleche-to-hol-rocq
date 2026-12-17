"""Store only the 138 successful prefix request/receipt pairs of either failed IRUN.

Use at the repository root with all proof jobs, reviews and other storage
operations idle. Keep both failed results, published archives, runtime
evidence and log manifests intact. No command is replayed.
"""
import argparse
from contextlib import ExitStack
import fcntl
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tarfile

import hol_irun_log_cold as logs
import hol_log_cold as cold
from hol_log_cold import canonical, digest, directory, require, stream_sha, signature

FOLDER = cold.EVIDENCE / 'hol-irun-json-storage-v1'
HELPER = '24e8de031d6ac620edc53dcf8d21c821b5d19f1760affbb3eaf0216e4c784fed'
LOG_PLANS = {
    1: '2da999d9ed94b8501550d882ea51ee938342693a6dcdeb7f34059eaa6871477f',
    2: '58f9d7dd507cb59e5845eb7b7270380f9869a484f06a52d287ebf1b9c62ca663',
}
PREFIX_FILES = ('request.json', 'receipt.json')
OTHERS = ('admission.json', 'samples.jsonl', 'command.log', 'final-memory.json')
PASSED = 'command_passed_not_proof_accepted'
MAX_JSON = 2 << 20
PREFIX = 138
LOCAL = 2157
HASH = re.compile('[0-9a-f]{64}')
ATTEMPT = re.compile(r'[0-9]{8}T[0-9]{6}-[0-9a-f]{32}')


def published(files, repo, path, key):
    raw = files.read(repo / path)
    require(digest(raw) == key, 'changed publication: ' + str(path))
    cold.git_bytes(repo, path, key)
    return raw


def records(files, repo, build, generation):
    case = logs.reviewed(build.name)
    archive = logs.publication(files, repo, case.name)
    runtime = logs.evidence(files, build)
    log_plan = json.loads(published(files, repo, case.manifest, LOG_PLANS[generation]))
    require(log_plan['name'] == case.name and log_plan['attempt'] == case.attempt
            and log_plan['archive_sha256'] == case.pins[logs.ARCHIVE]
            and log_plan['evidence_sha256'] == runtime
            and log_plan['inventory_count'] == logs.MEMBERS
            and all(log_plan[k] is False for k in logs.FLAGS), 'wrong runtime manifest')
    raw = files.read(build / 'knot-result.json')
    require(digest(raw) == case.result, 'changed failure result')
    return archive, json.loads(raw), runtime


def roster(build, result, runtime):
    """Use only the independently pinned failed result to determine the exact scope."""
    commands = result['commands']
    require(len(commands) == PREFIX+1, 'wrong prefix length')
    stages = {}
    for name, sha in result['inputs'].items():
        if name.startswith(str(build) + '/'):
            leaf = Path(name).name
            require(name == str(build / leaf) and leaf not in ('', '.', '..')
                    and HASH.fullmatch(sha), 'nonlocal staged path or evidence input')
            stages[leaf] = sha
    require(len(stages) == LOCAL and len(result['inputs']) == logs.reviewed(build.name).inputs,
            'unexpected staged inventory')
    attempts = {}
    for i, entry in enumerate(commands[:-1], 1):
        attempt = Path(entry['attempt']).name
        label = entry['label']
        require(ATTEMPT.fullmatch(attempt) and attempt not in attempts
                and attempt != logs.reviewed(build.name).attempt
                and entry['attempt'] == str(build / 'evidence' / attempt)
                and entry['status'] == PASSED and entry['cwd'] == str(build)
                and entry['runner_sha256'] == logs.RUNNER and HASH.fullmatch(entry['receipt_sha256'])
                and (re.fullmatch('compile_[A-Za-z0-9_]+',label) if i <= PREFIX-2
                     else label == ('link' if i == PREFIX-1 else 'ocamlobjinfo')),
                'unexpected pre-runtime command')
        attempts[attempt] = entry
    dirs = {'', 'runtime-home', 'runtime-tmp', 'evidence', str(logs.reviewed(build.name).runtime)}
    paths = set(runtime) | set(stages)
    for attempt in attempts:
        root = 'evidence/' + attempt
        dirs.add(root)
        paths.update(root + '/' + leaf for leaf in (*PREFIX_FILES, *OTHERS))
    require(not dirs.intersection(paths) and len(dirs) + len(paths) == logs.MEMBERS,
            'wrong expected inventory')
    return attempts, dirs, paths, stages


def read_tar(tar, build, dirs, paths):
    """Never open a filesystem path from a tar header. Keep only the bounded JSON pairs."""
    seen, hashes, data, headers = set(), {}, {}, {}
    for member in tar:
        key = member.name.removeprefix(build.name + '/')
        if member.name == build.name:
            key = ''
        else:
            require(member.name.startswith(build.name+'/') and key, 'foreign archive root')
        require(key not in seen and not member.issparse() and
                ((key in dirs and member.type == tarfile.DIRTYPE and member.size == 0)
                 or (key in paths and member.type in (tarfile.REGTYPE,tarfile.AREGTYPE))),
                'unexpected, linked or duplicate archive member')
        seen.add(key)
        headers[key] = (member.mode, member.uid, member.gid, member.mtime)
        if key in dirs:
            continue
        with tar.extractfile(member) as stream:
            if key.startswith('evidence/') and Path(key).name in PREFIX_FILES:
                require(0 < member.size <= MAX_JSON, 'oversized JSON')
                raw = stream.read(MAX_JSON+1)
                require(len(raw) == member.size, 'short archive read')
                hashes[key] = digest(raw)
                data[key] = raw
            else:
                hashes[key] = stream_sha(stream)
    require(seen == dirs | paths, 'incomplete archive')
    return hashes, headers, data


def inspect(archive, build, dirs, paths):
    archive.seek(0)
    with subprocess.Popen(['/usr/bin/zstd', '-qdc'], stdin=archive, stdout=subprocess.PIPE,
                          env={'PATH': '/usr/bin:/bin'}) as job:
        with tarfile.open(fileobj=job.stdout, mode='r|', bufsize=cold.BLOCK) as tar:
            result = read_tar(tar, build, dirs, paths)
        while job.stdout.read(cold.BLOCK):
            pass
        require(job.wait() == 0, 'zstd failed')
    return result


def verify_prefix(result, attempts, stages, runtime, hashes, data):
    """Check each successful request against its receipt, evidence and cumulative input map."""
    require(all(hashes[k] == h for k,h in {**runtime,**stages}.items()), 'changed staged or runtime bytes')
    generated = {p for row in attempts.values() for p in row['outputs']}
    require(all(Path(k).parent == Path(result['commands'][0]['cwd']) and Path(k).name in stages
                for k in generated), 'nonlocal pre-runtime output')
    inputs = {k:h for k,h in result['inputs'].items() if k not in generated}
    for attempt, row in attempts.items():
        root = 'evidence/' + attempt + '/'
        receipt = json.loads(data[root+'receipt.json'])
        request = json.loads(data[root+'request.json'])
        actual = digest(json.dumps(inputs,sort_keys=True,separators=(',',':')).encode())
        require(row['receipt_sha256'] == hashes[root+'receipt.json']
                and all(receipt[k] == row[k] for k in
                        ('command','cwd','runner_sha256','executable','status','outputs'))
                and receipt['inputs'] == inputs and row['inputs_sha256'] == actual
                and receipt['status'] == PASSED and receipt['exit_code'] == 0 and receipt['failure'] is None
                and not inputs.keys() & receipt['outputs'].keys()
                and sorted(receipt['expected_outputs']) == sorted(receipt['outputs'])
                and receipt['evidence_files'] == {k:hashes[root+k] for k in ('request.json',*OTHERS)},
                'receipt or evidence mismatch')
        require(all(doc[k] is False for doc in (receipt,request) for k in logs.FLAGS)
                and request['status'] == 'not_started' and request['exit_code'] is request['failure'] is None
                and all(request[k] == receipt[k] for k in ('command','cwd','executable','inputs',
                    'expected_outputs','runner_sha256','policy','started_utc','scope','schema')),
                'request mismatch')
        inputs.update(receipt['outputs'])
    require(inputs == result['inputs'], 'wrong final input map')


def file_meta(stream):
    info = logs.attrs(stream)
    st = os.fstat(stream.fileno())
    require(stat.S_ISREG(st.st_mode) and st.st_size <= MAX_JSON and st.st_nlink in (0,1)
            and info['mode'] == 0o444 and info['uid'] == os.geteuid()
            and info['gid'] == os.getegid(), 'unsafe file metadata')
    return info


def dir_meta(fd):
    st = os.fstat(fd)
    require(stat.S_ISDIR(st.st_mode) and not os.listxattr(fd)
            and st.st_uid == os.geteuid() and st.st_gid == os.getegid(), 'unsafe directory')
    return dict(mode=stat.S_IMODE(st.st_mode), uid=st.st_uid, gid=st.st_gid, mtime_ns=st.st_mtime_ns)


def matches_header(header, meta):
    require(all(type(n) is int and 0 <= n < 2**63 for n in meta.values()) and
            header == (meta['mode'],meta['uid'],meta['gid'],meta['mtime_ns']//10**9),
            'metadata differs from archive')


def regular(parent, name):
    fd = os.open(name, os.O_RDONLY | os.O_NOATIME | os.O_NONBLOCK | os.O_NOFOLLOW, dir_fd=parent)
    try:
        st = os.fstat(fd)
        require(stat.S_ISREG(st.st_mode) and st.st_nlink == 1, 'unsafe attempt file')
        stream = os.fdopen(fd,'rb')
    except BaseException:
        os.close(fd)
        raise
    return stream


def preflight(parents, hashes, headers, data, action, saved):
    """Validate every attempt before any unlink. Only restore may repair a directory timestamp."""
    rows, pending, signatures = {}, {}, {}
    for name, parent in parents.items():
        root = 'evidence/' + name
        entries = set(os.listdir(parent))
        require(set(OTHERS) <= entries <= set(OTHERS + PREFIX_FILES), 'changed directory inventory')
        folder = dir_meta(parent)
        if saved is not None and action == 'restore':
            folder['mtime_ns'] = saved[name]['directory']['mtime_ns']
        matches_header(headers[root], folder)
        rows[name] = dict(directory=folder)
        pending[name] = []
        for leaf in OTHERS:
            with regular(parent,leaf) as stream:
                require(stream_sha(stream) == hashes[root+'/'+leaf], 'changed retained evidence')
        for leaf in PREFIX_FILES:
            key = root+'/'+leaf
            expected = None if saved is None else saved[name][leaf]
            if leaf in entries:
                with regular(parent,leaf) as stream:
                    meta = file_meta(stream)
                    if expected is not None:
                        # Historical review can advance access times.
                        meta['atime_ns'] = expected['metadata']['atime_ns']
                    signatures[key] = signature(os.fstat(stream.fileno()))
                    require(stream.read(MAX_JSON+1) == data[key], 'changed live JSON')
                if action == 'retire':
                    pending[name].append(leaf)
            else:
                require(expected is not None, 'cannot plan a missing file')
                meta = expected['metadata']
                if action == 'restore':
                    pending[name].append(leaf)
            require(set(meta) == {'mode','uid','gid','mtime_ns','atime_ns'}
                    and meta['mode'] == 0o444 and meta['uid'] == os.geteuid()
                    and meta['gid'] == os.getegid(), 'incompatible metadata')
            matches_header(headers[key],meta)
            rows[name][leaf] = dict(size=len(data[key]), sha256=hashes[key], metadata=meta)
    require(saved is None or rows == saved, 'different saved metadata')
    return rows, pending, signatures


def restore_one(parent, leaf, payload, meta, *, probe=False):
    """Do not expose partial bytes or replace a racing writer."""
    require(leaf in PREFIX_FILES, 'unapproved filename')
    fd = os.open('.', os.O_RDWR | os.O_TMPFILE, 0o600, dir_fd=parent)
    with os.fdopen(fd,'w+b') as stream:
        require(stream.write(payload) == len(payload), 'short write')
        stream.seek(0)
        require(stream.read(MAX_JSON+1) == payload, 'restore readback failed')
        os.fchmod(fd,meta['mode'])
        os.utime(fd,ns=(meta['atime_ns'],meta['mtime_ns']))
        os.fsync(fd)
        require(file_meta(stream) == meta, 'metadata readback failed')
        if not probe:
            os.link(f'/proc/self/fd/{fd}',leaf,dst_dir_fd=parent,follow_symlinks=True)
            os.fsync(parent)


def attached(build, name, parent):
    with directory(build/'evidence'/name) as current:
        require(os.path.samestat(os.fstat(current),os.fstat(parent)), 'moved attempt')


def change(build, parents, rows, pending, data, signatures, action):
    retiring = action == 'retire'
    for name,parent in parents.items():
        target = rows[name]
        folder = dir_meta(parent)
        if not pending[name] and (retiring or folder == target['directory']):
            continue
        attached(build,name,parent)
        if retiring:
            require(folder == target['directory'], 'changed before retirement')
        for leaf in pending[name]:
            key = 'evidence/'+name+'/'+leaf
            if retiring:
                current = os.stat(leaf,dir_fd=parent,follow_symlinks=False)
                require(signature(current) == signatures[key], 'changed before unlink')
                os.unlink(leaf,dir_fd=parent)
            else:
                restore_one(parent,leaf,data[key],target[leaf]['metadata'])
        os.utime(parent,ns=(os.fstat(parent).st_atime_ns,target['directory']['mtime_ns']))
        os.fsync(parent)
        require(dir_meta(parent) == target['directory'], 'directory recovery failed')


def operation(repo,native,generation,action,pin=None,apply=False):
    require(type(generation) is int and generation in LOG_PLANS
            and action in ('plan','verify','retire','restore')
            and (pin is None if action == 'plan' else isinstance(pin,str) and HASH.fullmatch(pin))
            and (not apply or action in ('retire','restore')), 'unsupported request')
    require(logs.sha_helper() == logs.HELPER and digest(Path(logs.__file__).read_bytes()) == HELPER,
            'wrong recovery helpers')
    case = logs.reviewed(logs.NAME if generation == 1 else logs.V2.name)
    build = native/case.name
    with ExitStack() as stack:
        files = cold.Inputs(stack)
        lock = files.open(logs.LOCK)[1]
        fcntl.flock(lock,fcntl.LOCK_EX | fcntl.LOCK_NB)
        fcntl.flock(stack.enter_context(directory(native)),fcntl.LOCK_EX | fcntl.LOCK_NB)
        saved = None
        if action != 'plan':
            raw = published(files,repo,FOLDER/f'v{generation}.json',pin)
            previous = json.loads(raw)
            require(previous['name'] == case.name and previous['generation'] == generation, 'wrong generation')
            saved = previous['attempts']
        archive,result,runtime = records(files,repo,build,generation)
        attempts,dirs,paths,stages = roster(build,result,runtime)
        hashes,headers,data = inspect(archive,build,dirs,paths)
        verify_prefix(result,attempts,stages,runtime,hashes,data)
        root = stack.enter_context(directory(build/'evidence'))
        require(set(os.listdir(root)) == set(attempts)|{case.attempt}, 'changed attempt roster')
        parents = {}
        for name in attempts:
            parent = os.open(name,os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_NOATIME,dir_fd=root)
            stack.callback(os.close,parent)
            parents[name] = parent
        stats = [os.fstat(fd) for fd in parents.values()]
        require(len({s.st_ino for s in stats}) == len(stats) and len({s.st_dev for s in stats}) == 1,
                'aliased attempts or different filesystems')
        rows,pending,signatures = preflight(parents,hashes,headers,data,action,saved)
        plan = dict(schema='failed_irun_prefix_json_v1',name=case.name,generation=generation,
                    archive_sha256=case.pins[logs.ARCHIVE],log_manifest=LOG_PLANS[generation],
                    result_sha256=case.result,helper_sha256=HELPER,attempts=rows,
                    files=len(rows)*2,bytes=sum(r[k]['size'] for r in rows.values() for k in PREFIX_FILES),
                    **logs.FLAGS)
        files.recheck()
        for name,fd in parents.items():
            attached(build,name,fd)
        if action == 'plan':
            return plan
        require(canonical(plan) == raw, 'manifest differs from verified evidence')
        sizes = [rows[n][k]['size'] for n,items in pending.items() for k in items]
        repairs = sum(dir_meta(fd) != rows[n]['directory'] for n,fd in parents.items())
        if apply:
            example = next(iter(parents))
            if action == 'retire' and sizes:
                restore_one(parents[example],'request.json',data['evidence/'+example+'/request.json'],
                            rows[example]['request.json']['metadata'],probe=True)
            if action == 'restore' and sizes:
                fs = os.fstatvfs(parents[example])
                require(sum((n+fs.f_frsize-1)//fs.f_frsize for n in sizes) < fs.f_bavail
                        and len(sizes)<fs.f_favail, 'insufficient restoration space')
            files.recheck()
            change(build,parents,rows,pending,data,signatures,action)
            for name,fd in parents.items():
                attached(build,name,fd)
            require(set(os.listdir(root)) == set(attempts)|{case.attempt}, 'changed attempt roster')
            _,_,live = preflight(parents,hashes,headers,data,'verify',rows)
            require(len(live) == (0 if action == 'retire' else plan['files']), 'incomplete storage action')
            files.recheck()
        return dict(name=case.name,action=action,applied=apply,manifest_sha256=pin,
                    initially_present=len(signatures),change_files=len(sizes),change_bytes=sum(sizes),
                    directory_repairs=repairs,**logs.FLAGS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generation',type=int,choices=(1,2),required=True)
    commands = parser.add_subparsers(required=True,dest='action')
    commands.add_parser('plan')
    for mode in ('verify','retire','restore'):
        cmd = commands.add_parser(mode)
        cmd.add_argument('--sha256',dest='pin',required=True)
        if mode != 'verify':
            cmd.add_argument('--apply',action='store_true')
    sys.stdout.buffer.write(canonical(operation(Path.cwd(),logs.NATIVE,**vars(parser.parse_args()))))
