"""Reversible cold copies of two classes of evidence from failed decoder v2.

Run from the repository root. Publish the canonical plan in MANIFEST before
retiring anything. Operations are read-only unless retire/restore --apply is
specified. Only apply while the build is quiescent. Restore before historical
review. A stopped apply can always be recovered by restore with the same pin.

The existing archive is the recovery source. No new archive is created, no
archive member is extracted by name and no proof command is invoked.
"""
import argparse
from contextlib import ExitStack
import fcntl
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tarfile

import hol_irun_json_cold as pairs
import hol_irun_log_cold as logs
import hol_log_cold as cold
from hol_log_cold import canonical, digest, directory, require, signature, stream_sha

NAME = 'hol-rows-716-1001-v2'
COMMIT = 'd73928adf4a503dbdb22b555f1f28f66365817b5'
FOLDER = cold.EVIDENCE / NAME
MANIFEST = cold.EVIDENCE / 'hol-decoder-storage-v1/manifest.json'
ATTEMPT = '20261217T115406-7b50e95994e84ad8b71f92b58ee57df4'
RUNTIME = 'evidence/' + ATTEMPT
LOG = RUNTIME + '/command.log'
JSON = ('request.json', 'receipt.json')
REST = ('samples.jsonl', 'command.log', 'admission.json', 'final-memory.json')
PREFIX = 283
LOCAL = 3009
MEMBERS = 5001
INPUTS = 8112
OUTPUTS = 579
LOG_SIZE = 614660698
JSON_SIZE = 675071223
ARCHIVE_SIZE = 24515173
RESULT = '1e1195cfb20b596432679eeefff2f909a1c58ce07347527f49574f999994d26c'
RUNTIME_SHA = {
    'command.log': '9d16d8981c84b55412270562ab67e3097bc5210b6e4e95430a2269367e8e0415',
    'receipt.json': '99916acac484fa9fe004933ed01c538023f038b726e641f1dc1cb3a8b02a68be',
    'request.json': 'dfbd0a5ddc0b1fb954ff6f982d9a57daf739a8c5b39b21dd5a9936b6f57073a7',
    'admission.json': '32f1a024e2f6fd795d61e17fa159283e23085125601186a8cf674a3a97c9d412',
    'samples.jsonl': '5d8f369171b0ec3cc3b56ba431afa4a3ebe869354a5fd6ee79aa83a7fc0a5d5c',
}
HELPERS = {
    'hol_irun_json_cold.py': '636bb0a7a2dd28e357ea33362492b2faa210333353055564fb7598fdf8b28088',
    'hol_irun_log_cold.py': '24e8de031d6ac620edc53dcf8d21c821b5d19f1760affbb3eaf0216e4c784fed',
    'hol_log_cold.py': '78debf0d35ba4ed866f75c11ede782ccc117fa0a270a1b01c30bebdf5ce014b1',
}
ARCHIVE = 'build.tar.zst'
PINS = {
    'build.tar.zst': 'd6f5580283ddc583bf609640fff602ee19ef0b7161a3203cb9c86cb0fe7658e8',
    'build.tar.zst.sha256': '9d9a6279111ff90bb2221599a03e002d540c91691346c1bc524a7fff5b70edd8',
    'driver-start.json': '88bd551a8e192c04135269fd3b02672f0de1e1e6602e8fedece42ca1e8af8e2f',
    'driver-exit.json': 'c7d26576dd3e9938d3c12e07cbb123abc3d8520ce270a1d60bb41b71866abe31',
    'driver.log': '20a1ff7911af26581bc466cf9fe5480f35a9be5d9d3b6deb8a9828b8ecce0732',
    'launch-tool-return.json': 'c25e698be1a06a35212b69f50e7e797c27337b0e52ea41c92955eab7c7a0f434',
    'terminal-tool-return.json': 'e264e7d66ad1b5185df0f3b4fc090c4020b70c31f812ae22dc0efdbc8056c353',
    'driver-prefix.gz': '61baf120d4d676eac7238af988a8a8f79f09c16300b448b64fb00e02c20e0c08',
    'request.gz': '83a3d0d47927a0d1a6e030213d4d8154322744c676bd9643924c318dc67e5ce5',
    'admission.gz': 'd8a321135d0cd4e6789e44e7221999b26c2a0b0010d7415599df43468bd60205',
    'inspect-start.log': 'd08f7f125baa79a066f5e4521a1e82a92ce0f273ba052c3ca5411aeba5473bef',
    'inspect-failure.log': 'edcfc2db343ea11045e99da982f3d9e8e6ed6d467f5f1cf03ca852320aacefa7',
    'verify-archive.log': 'fc6744b2598be852f8cdba0d5d7b01414925d360c5956c1e5e1830064c4c21a4',
    'verify-driver.log': 'dfb6c815c2aa0eeaea3485812d92b888c1de5184ba42854be6b37f53fb0159dd',
}


def original_blob(repo, rel, pin):
    with subprocess.Popen(['/usr/bin/git', '--no-replace-objects', 'cat-file', 'blob',
                           f'{COMMIT}:{rel}'], cwd=repo, stdout=subprocess.PIPE,
                          env={'PATH': '/usr/bin:/bin', 'GIT_NO_LAZY_FETCH': '1',
                               'GIT_TERMINAL_PROMPT': '0'}) as job:
        actual = stream_sha(job.stdout)
        require(job.wait() == 0 and actual == pin, 'original publication differs: ' + str(rel))


def publication(files, repo):
    for module in (pairs, logs, cold):
        path = Path(module.__file__).resolve()
        rel = Path('verification/cloud') / path.name
        require(path == repo/rel, 'foreign recovery helper')
        pairs.published(files, repo, rel, HELPERS[path.name])
    raw = {}
    for name, pin in PINS.items():
        rel = FOLDER/name
        if name == ARCHIVE:
            archive = files.open(repo/rel)[1]
            require(os.fstat(archive.fileno()).st_size == ARCHIVE_SIZE and stream_sha(archive) == pin,
                    'archive size or digest')
            cold.git_bytes(repo, rel, pin)
        else:
            raw[name] = pairs.published(files, repo, rel, pin)
        original_blob(repo, rel, pin)
    require(raw[ARCHIVE+'.sha256'] == f'{PINS[ARCHIVE]}  {FOLDER/ARCHIVE}\n'.encode(), 'sidecar')
    driver = json.loads(raw['driver-exit.json'])
    launch = json.loads(raw['launch-tool-return.json'])
    terminal = json.loads(raw['terminal-tool-return.json'])
    start = json.loads(raw['driver-start.json'])
    require(driver['kind'] == 'linux-driver-waitpid' and driver['result_sha256'] == RESULT
            and driver['exit_code'] == 1 and driver['wait_status'] == 256 and driver['signal'] is None
            and driver['launch_sha256'] == PINS['driver-start.json']
            and driver['launch_tool_sha256'] == PINS['launch-tool-return.json']
            and driver['log_sha256'] == PINS['driver.log']
            and start['kind'] == 'linux-driver-start'
            and all(driver[k] == start[k] for k in ('driver_pid', 'monitor_pid'))
            and all(doc[k] is False for doc in (start,driver) for k in logs.FLAGS)
            and terminal['tool'] == 'write_stdin' and terminal['result']['exit_code'] == 1
            and terminal['arguments']['session_id'] == launch['result']['session_id'],
            'unexpected driver or terminal result')
    prefix = gzip.decompress(raw['driver-prefix.gz'])
    require(raw['driver.log'].startswith(prefix) and len(prefix.splitlines()) == PREFIX+1
            and all(digest(gzip.decompress(raw[k+'.gz'])) == RUNTIME_SHA[k+'.json']
                    for k in ('request','admission')), 'published runtime checkpoint')
    return archive, raw['driver.log'].decode().splitlines()[1:PREFIX+2]


def mapping_sha(inputs):
    return digest(json.dumps(inputs, sort_keys=True, separators=(',', ':')).encode())


def roster(build, result, lines):
    """Fix the complete inventory from the original driver, result and cumulative input map."""
    require(build.name == NAME and result['status'] == 'incomplete'
            and (result['first'],result['last']) == (716,1001)
            and all(result[k] is False for k in logs.FLAGS), 'not the failed decoder')
    commands = result['commands']
    inputs = result['inputs']
    require(len(commands) == len(lines) == PREFIX+1 and len(inputs) == INPUTS, 'command or input count')
    stages = {}
    for path, h in inputs.items():
        if path.startswith(str(build)+'/'):
            leaf = Path(path).name
            require(path == str(build/leaf) and leaf not in ('', '.', '..') and pairs.HASH.fullmatch(h),
                    'nonlocal input or staged path')
            stages[leaf] = h
    require(len(stages) == LOCAL, 'staging inventory')
    expected = {**stages,'knot-result.json':RESULT,**{RUNTIME+'/'+n:h for n,h in RUNTIME_SHA.items()}}
    dirs = {'','evidence','runtime-home','runtime-tmp',RUNTIME}
    paths = set(expected)
    targets = {LOG}
    rows = {}
    generated = {path for row in commands for path in row['outputs']}
    require(len(generated) == OUTPUTS and all(p in inputs and Path(p).parent == build
            and Path(p).name in stages for p in generated), 'generated files')
    before = {p:h for p,h in inputs.items() if p not in generated}
    for i,row in enumerate(commands,1):
        name = Path(row['attempt']).name
        label = row['label']
        last = i == PREFIX+1
        require(pairs.ATTEMPT.fullmatch(name) and name not in rows and (name == ATTEMPT) == last
                and lines[i-1].split() == [str(i),label,row['status'],row['attempt']]
                and row['attempt'] == str(build/'evidence'/name)
                and row['cwd'] == str(build) and row['runner_sha256'] == logs.RUNNER
                and row['status'] == ('command_failed' if last else pairs.PASSED)
                and pairs.HASH.fullmatch(row['receipt_sha256'])
                and (re.fullmatch('compile_[A-Za-z0-9_]+',label) if i <= PREFIX-2
                     else label == ('link','ocamlobjinfo','ocamlrun')[i-PREFIX+1]),
                'wrong driver command')
        require(mapping_sha(before) == row['inputs_sha256'] and
                not before.keys() & row['outputs'].keys(), 'broken cumulative input chain')
        before.update(row['outputs'])
        rows[name] = row
        if last:
            require(row['receipt_sha256'] == RUNTIME_SHA['receipt.json'] and not row['outputs'],
                    'runtime receipt or output')
        else:
            folder = 'evidence/'+name
            dirs.add(folder)
            paths.update(folder+'/'+leaf for leaf in JSON+REST)
            targets.update(folder+'/'+leaf for leaf in JSON)
    require(before == inputs and not dirs & paths and len(paths)+len(dirs) == MEMBERS
            and len(targets) == PREFIX*2+1 and targets <= paths, 'wrong evidence inventory')
    return rows, dirs, paths, expected, targets


def check_pair(row, request, receipt):
    last = row['label'] == 'ocamlrun'
    require(all(doc[k] is False for doc in (request,receipt) for k in logs.FLAGS)
            and request['status'] == 'not_started' and request['exit_code'] is request['failure'] is None
            and all(request[k] == receipt[k] for k in ('command','cwd','executable','inputs',
                    'expected_outputs','runner_sha256','policy','started_utc','scope','schema'))
            and all(row[k] == receipt[k] for k in ('command','cwd','runner_sha256','executable','status'))
            and row['outputs'] == receipt.get('outputs',{})
            and sorted(request['expected_outputs']) == sorted(row['outputs'])
            and mapping_sha(receipt['inputs']) == row['inputs_sha256'], 'request and receipt mismatch')
    require((receipt['exit_code'],receipt['failure']) ==
            ((2,'RuntimeError: nonzero command exit') if last else (0,None)), 'unexpected command exit')
    return receipt['evidence_files']


def open_tree(stack, build, dirs):
    """Pin each expected directory by fd. Never open a path supplied by the tar."""
    tree = {'': stack.enter_context(directory(build))}
    for key in sorted(dirs-{''}):
        parent, _, leaf = key.rpartition('/')
        fd = os.open(leaf, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_NOATIME, dir_fd=tree[parent])
        stack.callback(os.close,fd)
        tree[key] = fd
    ids = [os.fstat(fd) for fd in tree.values()]
    require(len({s.st_dev for s in ids}) == 1 and len({s.st_ino for s in ids}) == len(dirs),
            'moved or aliased directories')
    return tree


def file_info(stream, target):
    s = os.fstat(stream.fileno())
    require(stat.S_ISREG(s.st_mode) and s.st_nlink in (0,1) and s.st_uid == os.geteuid()
            and s.st_gid == os.getegid() and (not target or stat.S_IMODE(s.st_mode) == 0o444),
            'unsafe file metadata')
    return logs.attrs(stream)


def saved_meta(meta, target):
    require(set(meta) == {'uid','gid','mode','mtime_ns','atime_ns'} and
            all(type(n) is int and 0 <= n < 2**63 for n in meta.values()) and
            meta['mode'] == (0o444 if target else 0o700) and
            (meta['uid'],meta['gid']) == (os.geteuid(),os.getegid()), 'incompatible saved metadata')


def inventory(tree, paths, targets, action, saved):
    """Allow only exact, individually restorable omissions after pinning the full plan."""
    needed = {key:set() for key in tree}
    for path in (tree.keys() | paths)-{''}:
        parent, _, leaf = path.rpartition('/')
        needed[parent].add(leaf)
    missing = set()
    folders = {}
    for key,fd in tree.items():
        names = set(os.listdir(fd))
        require(names <= needed[key], 'unexpected entry under '+key)
        missing.update(key+'/'+n if key else n for n in needed[key]-names)
        attrs = pairs.dir_meta(fd)
        if key.startswith('evidence/'):
            attrs['atime_ns'] = os.fstat(fd).st_atime_ns
            if saved is not None:
                prior = saved['directories'][key]
                attrs['atime_ns'] = prior['atime_ns']
                if action == 'restore':
                    attrs['mtime_ns'] = prior['mtime_ns']
            saved_meta(attrs,False)
            folders[key] = attrs
    require(missing <= targets and (saved is not None or not missing), 'missing required file')
    return folders, missing


def stream_member(member, src, live=None, sink=None, capture=False):
    """Bounded reads, a direct byte comparison for live copies, optional anonymous staging."""
    if capture:
        require(0 < member.size <= pairs.MAX_JSON, 'oversized JSON record')
    h, count, data = hashlib.sha256(), 0, bytearray()
    for chunk in iter(lambda: src.read(cold.BLOCK), b''):
        count += len(chunk)
        require(count <= member.size, 'oversized archive member')
        h.update(chunk)
        if live is not None:
            require(live.read(len(chunk)) == chunk, 'live bytes differ: '+member.name)
        if sink is not None:
            require(sink.write(chunk) == len(chunk), 'short restore write')
        if capture:
            data.extend(chunk)
    require(count == member.size and (live is None or not live.read(1)), 'short archive or long live file')
    return h.hexdigest(), data


def inspect_tar(tar, tree, rows, paths, expected, targets, folders, missing, saved):
    hashes, metadata, signatures, seen = {}, {}, {}, set()
    open_pair = {}
    evidence = {}
    for member in tar:
        key = '' if member.name == NAME else member.name.removeprefix(NAME+'/')
        require(member.name == (NAME+'/'+key if key else NAME) and key not in seen
                and not member.issparse() and not member.linkname, 'unsafe archive name or link')
        seen.add(key)
        header = (member.mode,member.uid,member.gid,member.mtime)
        if key in tree:
            require(member.type == tarfile.DIRTYPE and member.size == 0, 'bad folder')
            pairs.matches_header(header, folders[key] if key in folders else pairs.dir_meta(tree[key]))
            continue
        require(key in paths and member.type in (tarfile.REGTYPE,tarfile.AREGTYPE), 'foreign member')
        parent, _, leaf = key.rpartition('/')
        target = key in targets
        capture = parent.startswith('evidence/') and leaf in JSON
        with ExitStack() as stack:
            live = None
            if key not in missing:
                live = stack.enter_context(pairs.regular(tree[parent],leaf))
                sig = signature(os.fstat(live.fileno()))
                signatures[key] = sig
                meta = file_info(live, target)
                if target and saved is not None:
                    meta['atime_ns'] = saved['copies'][key]['metadata']['atime_ns']
            else:
                meta = saved['copies'][key]['metadata']
            pairs.matches_header(header, meta)
            with tar.extractfile(member) as src:
                hashes[key],data = stream_member(member,src,live,capture=capture)
            if live is not None:
                require(signature(os.fstat(live.fileno())) == sig, 'changed during comparison')
        if target:
            saved_meta(meta,True)
            metadata[key] = dict(metadata=meta,sha256=hashes[key],size=member.size)
        if capture:
            # The original tar groups both JSONs by attempt, in arbitrary attempt order.
            pair = open_pair.setdefault(parent,{})
            require(len(open_pair) == 1, 'interleaved attempts')
            pair[leaf] = json.loads(data)
            if len(pair) == 2:
                row = rows[parent.split('/')[1]]
                require(hashes[parent+'/receipt.json'] == row['receipt_sha256'], 'wrong receipt')
                evidence[parent] = check_pair(row,pair['request.json'],pair['receipt.json'])
                del open_pair[parent]
    require(seen == tree.keys() | paths and not open_pair and len(evidence) == PREFIX+1,
            'incomplete archive')
    require(all(hashes[k] == h for k,h in expected.items()), 'wrong staged input or result')
    for key,items in evidence.items():
        names = RUNTIME_SHA.keys()-{'receipt.json'} if key == RUNTIME else {'request.json',*REST}
        require(items == {n:hashes[key+'/'+n] for n in names}, 'receipt evidence mismatch')
    require(metadata[LOG]['size'] == LOG_SIZE and sum(m['size'] for k,m in metadata.items()
            if k != LOG) == JSON_SIZE, 'byte count')
    return metadata, signatures


def inspect(archive, callback):
    archive.seek(0)
    with subprocess.Popen(['/usr/bin/zstd','-qdc'],stdin=archive,stdout=subprocess.PIPE,
                          env={'PATH':'/usr/bin:/bin'}) as job:
        with tarfile.open(fileobj=job.stdout,mode='r|',bufsize=cold.BLOCK) as tar:
            result = callback(tar)
        while job.stdout.read(cold.BLOCK):
            pass
        require(job.wait() == 0, 'zstd failed')
    return result


def recheck(build, tree, old, signatures):
    with directory(build) as current:
        require(os.path.samestat(os.fstat(current),os.fstat(tree[''])), 'build was replaced')
    for key,fd in tree.items():
        if key:
            parent, _, leaf = key.rpartition('/')
            require(os.path.samestat(os.fstat(fd),os.stat(leaf,dir_fd=tree[parent],follow_symlinks=False)),
                    'moved folder')
        require(signature(os.fstat(fd)) == old[key], 'changed directory: '+key)
    for key,sig in signatures.items():
        parent, _, leaf = key.rpartition('/')
        require(signature(os.stat(leaf,dir_fd=tree[parent],follow_symlinks=False)) == sig,
                'changed evidence: '+key)


def restore_fd(parent, member, src, info):
    """Stage only in an unnamed inode on this same filesystem."""
    fd = os.open('.',os.O_RDWR | os.O_TMPFILE,0o600,dir_fd=parent)
    stream = os.fdopen(fd,'w+b')
    try:
        actual,_ = stream_member(member,src,sink=stream)
        stream.seek(0)
        require(info['size'] == member.size and info['sha256'] == actual == stream_sha(stream),
                'staged bytes differ')
        meta = info['metadata']
        os.fchmod(fd,meta['mode'])
        os.utime(fd,ns=(meta['atime_ns'],meta['mtime_ns']))
        os.fsync(fd)
        require(file_info(stream,True) == meta, 'staged metadata differs')
        return stream
    except BaseException:
        stream.close()
        raise


def stage(tar, stack, tree, copies, pending):
    """The full first pass has already certified every header and digest."""
    ready = {}
    for member in tar:
        key = member.name.removeprefix(NAME+'/')
        if key not in pending:
            continue
        require(key not in ready and member.name == NAME+'/'+key and not member.linkname
                and member.type in (tarfile.REGTYPE,tarfile.AREGTYPE) and not member.issparse()
                and member.size == copies[key]['size'], 'unexpected recovery member')
        parent = tree[key.rsplit('/',1)[0]]
        with tar.extractfile(member) as src:
            ready[key] = stack.enter_context(restore_fd(parent,member,src,copies[key]))
    require(ready.keys() == pending, 'incomplete recovery source')
    return ready


def guard_resource(tree, copies, pending, retiring):
    fd = tree['']
    if retiring:
        # Probe anonymous-file support before authorizing removal.
        probe = os.open('.',os.O_RDWR | os.O_TMPFILE,0o600,dir_fd=fd)
        os.close(probe)
    else:
        fs = os.fstatvfs(fd)
        blocks = sum((copies[k]['size']+fs.f_frsize-1)//fs.f_frsize for k in pending)
        require(blocks < fs.f_bavail and len(pending) < fs.f_favail, 'insufficient restore space')


def change(build, tree, folders, copies, pending, ready, signatures, old, retiring):
    """Only one log and the successful request/receipt pairs are addressable."""
    for folder,meta in sorted(folders.items()):
        fd = tree[folder]
        names = ('command.log',) if folder == RUNTIME else JSON
        updates = [leaf for leaf in names if folder+'/'+leaf in pending]
        if not updates and os.fstat(fd).st_mtime_ns == meta['mtime_ns']:
            continue
        pairs.attached(build,folder.split('/')[1],fd)
        require(signature(os.fstat(fd)) == old[folder], 'directory changed before apply')
        for leaf in updates:
            key = folder+'/'+leaf
            if retiring:
                require(signature(os.stat(leaf,dir_fd=fd,follow_symlinks=False)) == signatures[key],
                        'changed before retirement')
                os.unlink(leaf,dir_fd=fd)
            else:
                # Link with no replace. A concurrent creator wins and stops the operation.
                stream = ready[key]
                require(file_info(stream,True) == copies[key]['metadata'], 'staged metadata changed')
                os.link(f'/proc/self/fd/{stream.fileno()}',leaf,dst_dir_fd=fd,follow_symlinks=True)
                os.fsync(stream.fileno())
        os.utime(fd,ns=(meta['atime_ns'],meta['mtime_ns']))
        os.fsync(fd)
        require(os.fstat(fd).st_mtime_ns == meta['mtime_ns'], 'directory recovery failed')
        old[folder] = signature(os.fstat(fd))


def operation(repo, action, pin=None, apply=False):
    require(action in ('plan','verify','retire','restore') and type(apply) is bool
            and (pin is None if action == 'plan' else isinstance(pin,str) and pairs.HASH.fullmatch(pin))
            and (not apply or action in ('retire','restore')), 'unsupported operation')
    build = logs.NATIVE / NAME
    with ExitStack() as stack:
        files = cold.Inputs(stack)
        if apply:
            lock = files.open(logs.LOCK)[1]
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            fcntl.flock(stack.enter_context(directory(logs.NATIVE)), fcntl.LOCK_EX | fcntl.LOCK_NB)
        script = Path(__file__).resolve()
        script_sha = digest(files.read(script))
        if apply:
            require(script == repo/'verification/cloud/hol_decoder_cold.py','apply from checkout only')
            cold.git_bytes(repo,script.relative_to(repo),script_sha)
        saved = None
        if action != 'plan':
            raw = pairs.published(files,repo,MANIFEST,pin)
            saved = json.loads(raw)
        archive,lines = publication(files,repo)
        with directory(build) as root, pairs.regular(root,'knot-result.json') as stream:
            raw_result = stream.read(4*cold.BLOCK)
            require(digest(raw_result) == RESULT, 'wrong failed result')
        rows,dirs,paths,expected,targets = roster(build,json.loads(raw_result),lines)
        tree = open_tree(stack,build,dirs)
        old = {key:signature(os.fstat(fd)) for key,fd in tree.items()}
        folders,missing = inventory(tree,paths,targets,action,saved)
        copies,signatures = inspect(archive,lambda tar: inspect_tar(
            tar,tree,rows,paths,expected,targets,folders,missing,saved))
        plan = dict(schema='failed_decoder_storage_v1',name=NAME,attempt=ATTEMPT,
                    commit=COMMIT,publications=PINS,helpers=HELPERS,script_sha256=script_sha,
                    result_sha256=RESULT,runtime_sha256=RUNTIME_SHA,members=MEMBERS,
                    commands=len(rows),stages=LOCAL,inputs=INPUTS,directories=folders,copies=copies,
                    files=len(copies),bytes=JSON_SIZE+LOG_SIZE,json_bytes=JSON_SIZE,log_bytes=LOG_SIZE,
                    **logs.FLAGS)
        files.recheck()
        recheck(build,tree,old,signatures)
        if action == 'plan':
            return plan
        require(canonical(plan) == raw, 'manifest differs from verified data')
        retiring = action == 'retire'
        pending = targets-missing if retiring else (missing if action == 'restore' else set())
        repairs = sum(os.fstat(tree[k]).st_mtime_ns != meta['mtime_ns'] for k,meta in folders.items())
        if apply and (pending or repairs):
            ready = {}
            if pending:
                guard_resource(tree,copies,pending,retiring)
                if not retiring:
                    ready = inspect(archive,lambda tar: stage(tar,stack,tree,copies,pending))
            files.recheck()
            recheck(build,tree,old,signatures)
            change(build,tree,folders,copies,pending,ready,signatures,old,retiring)
            after,absent = inventory(tree,paths,targets,'verify',plan)
            require(after == folders and absent == (targets if retiring else set()),
                    'incomplete storage operation')
            for key,stream in ready.items():
                parent,_,leaf = key.rpartition('/')
                require(os.path.samestat(os.fstat(stream.fileno()),
                        os.stat(leaf,dir_fd=tree[parent],follow_symlinks=False)), 'wrong restored inode')
                with pairs.regular(tree[parent],leaf) as live:
                    require(file_info(live,True) == copies[key]['metadata']
                            and stream_sha(live) == copies[key]['sha256'], 'recovery readback failed')
                    signatures[key] = signature(os.fstat(live.fileno()))
            files.recheck()
            recheck(build,tree,old,{k:v for k,v in signatures.items() if k not in absent})
        return dict(action=action,applied=apply,manifest_sha256=pin,name=NAME,
                    initially_present=len(targets-missing),change_files=len(pending),
                    change_bytes=sum(copies[key]['size'] for key in pending),
                    directory_repairs=repairs,**logs.FLAGS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True,dest='action')
    commands.add_parser('plan')
    for mode in ('verify','retire','restore'):
        cmd = commands.add_parser(mode)
        cmd.add_argument('--sha256',dest='pin',required=True)
        if mode != 'verify':
            cmd.add_argument('--apply',action='store_true')
    sys.stdout.buffer.write(canonical(operation(Path.cwd(),**vars(parser.parse_args()))))
