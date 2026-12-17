"""Archive selected products of 66 frozen standalone HOL diagnostics.

Run from the repository root only when proof jobs and historical readers are idle.
Pack once. Review and publish both the archive and manifest before retirement.
"""
import argparse
from contextlib import ExitStack
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tarfile

import hol_log_cold as cold
from hol_log_cold import canonical, digest, directory, require, signature, stream_sha

NATIVE = Path('/workspace/.proof-native')
LOCK = Path('/workspace/.proof-linux/proof.lock')
FOLDER = cold.EVIDENCE/'hol-diagnostic-storage-v1'
ARCHIVE = FOLDER/'products.tar.zst'
MANIFEST = FOLDER/'manifest.json'
ROOTS = FOLDER/'roots.txt'
ROOT_PIN = '5a5c30eb8c885fc6d46352a82f14e5721d305bf7deb6bba0ea796af2f02bd97c'
TREE_PIN = '864c9c4a036cf7f28dc2ea14a2ba01e9e10bad11b71338c4386d3f27b9284ff9'
FILES_PIN = 'f44e4e1eba2efb5a4478a65bfb0f0114cd6341ecdce98fa8dec428538eb33092'
HELPER = '78debf0d35ba4ed866f75c11ede782ccc117fa0a270a1b01c30bebdf5ce014b1'
TOTAL = 619036960
COUNT = 1558
TRIALS = 66
PASS = 'command_passed_not_proof_accepted'
FLAGS = dict(proof_acceptance=False,full_port_complete=False)
READ = os.O_RDONLY | os.O_NOATIME | os.O_NOFOLLOW | os.O_NONBLOCK
MAX_FILE = 160 << 20
ZSTD = '/usr/bin/zstd'
ENV = {'PATH':'/usr/bin:/bin'}


def small(data):
    return digest((json.dumps(data,sort_keys=True,separators=(',',':'))+'\n').encode())


def published(files,repo,path,expected):
    data = files.read(repo/path)
    require(digest(data) == expected, 'changed publication')
    cold.git_bytes(repo,path,expected)
    return data


def quiet(native,roots):
    """Additional check for a named diagnostic still in use between supervised commands."""
    prefixes = tuple(os.fsencode(native/n) for n in roots)
    for proc in Path('/proc').glob('[0-9]*'):
        if proc.name == str(os.getpid()):
            continue
        try:
            if proc.stat().st_uid != os.geteuid():
                continue
            command = (proc/'cmdline').read_bytes()
            if not command:
                continue
            require(not any(p in command for p in prefixes), 'diagnostic in active command line')
            argv = [item.rsplit(b'/',1)[-1] for item in command.split(b'\0') if item]
            if argv and argv[0].startswith(b'python'):
                require(not any(item.endswith(b'.py') and item.startswith((
                    b'diagnose_hol_',b'hol_knot_',b'rocq_incremental',b'linux_job',b'replay_hol_',
                    b'check_choice',b'focus',b'diagnose_batched',b'diagnose_fields')) for item in argv[1:]),
                    'proof or diagnostic driver still running')
        except (FileNotFoundError,ProcessLookupError):
            continue


def targets(name):
    p = Path(name)
    return (p.name in ('diagnose.byte','focus.byte','command.log','samples.jsonl')
            or p.suffix in ('.cmi','.cmo'))


def attr(fd):
    st = os.fstat(fd)
    require(st.st_uid == os.geteuid() and st.st_gid == os.getegid()
            and not os.listxattr(fd), 'foreign owner, ACL or xattr')
    folder = stat.S_ISDIR(st.st_mode)
    require(folder or (stat.S_ISREG(st.st_mode) and st.st_nlink <= 1
                       and st.st_size <= MAX_FILE), 'unsafe member')
    return dict(size=None if folder else st.st_size,mode=stat.S_IMODE(st.st_mode),
                uid=st.st_uid,gid=st.st_gid,atime_ns=st.st_atime_ns,mtime_ns=st.st_mtime_ns)


def opened(parent,leaf):
    stream = os.fdopen(os.open(leaf,READ,dir_fd=parent),'rb')
    try:
        st = os.fstat(stream.fileno())
        require(stat.S_ISREG(st.st_mode) and st.st_nlink == 1, 'unsafe diagnostic file')
    except BaseException:
        stream.close()
        raise
    return stream


def discover(stack,native,roots):
    parents = {}
    def walk(key,fd):
        require(key not in parents,'overlapping roots')
        parents[key] = fd
        for leaf in sorted(os.listdir(fd)):
            require(re.fullmatch('[A-Za-z0-9_.-]+',leaf) and leaf not in ('.','..'),'unsafe leaf')
            info = os.stat(leaf,dir_fd=fd,follow_symlinks=False)
            require(stat.S_ISDIR(info.st_mode) or stat.S_ISREG(info.st_mode),'linked or special member')
            if stat.S_ISDIR(info.st_mode):
                child = os.open(leaf,READ|os.O_DIRECTORY,dir_fd=fd)
                stack.callback(os.close,child)
                walk(key+'/'+leaf,child)
    for name in roots:
        with directory((native/name).parent) as parent:
            fd = os.open(Path(name).name,READ|os.O_DIRECTORY,dir_fd=parent)
            stack.callback(os.close,fd)
            walk(name,fd)
    stats = [os.fstat(fd) for fd in parents.values()]
    require(len({st.st_dev for st in stats}) == 1 and len({st.st_ino for st in stats}) == len(stats),
            'aliased trees or mixed devices')
    return parents


def sanity(rows):
    keys = {k:[v['size'],v['mode'],v['mtime_ns']] for k,v in rows.items()}
    subset = {k:v for k,v in keys.items() if targets(k)}
    require(small(keys) == TREE_PIN and small(subset) == FILES_PIN
            and len(subset) == COUNT and sum(v[0] for v in subset.values()) == TOTAL,
            'wrong reviewed inventory')
    return sorted(subset,key=lambda k:(Path(k).suffix,keys[k][0],k))


def verify_receipts(native,roots,rows,documents):
    """Check the original, non-accepting command evidence without invoking any trial code."""
    groups = {}
    for name in rows:
        groups.setdefault(str(Path(name).parent),[]).append(name)
    for root in roots:
        directory_name = str(native/root)
        attempts = groups[root+'/evidence']
        require(len(attempts)==2,'wrong diagnostic command count')
        seen = {}
        for name in attempts:
            require(re.fullmatch(r'[0-9]{8}T[0-9]{6}-[0-9a-f]{32}',Path(name).name),'invalid attempt')
            req = documents[name+'/request.json']
            rc = documents[name+'/receipt.json']
            require(req['cwd'] == rc['cwd'] == directory_name
                    and all(d[k] is False for d in (req,rc) for k in FLAGS)
                    and all(req[k] == rc[k] for k in ('command','executable','inputs','expected_outputs',
                                                         'runner_sha256','policy','started_utc')),
                    'request/receipt mismatch')
            items = {Path(p).name:rows[p]['sha256'] for p in groups[name]
                     if Path(p).name!='receipt.json'}
            require({'admission.json','request.json','command.log','samples.jsonl'} <= items.keys()
                    and items == rc['evidence_files'], 'changed diagnostic evidence')
            phase = 'compile' if rc['expected_outputs'] else 'execute'
            require(phase not in seen,'duplicate phase')
            seen[phase] = rc
        products = {str(native/p):rows[p]['sha256'] for p in groups[root] if targets(p)}
        before, after = seen['compile'],seen['execute']
        require(before['status']==PASS and before['exit_code']==0 and before['failure'] is None
                and products == before['outputs'] and sorted(products)==sorted(before['expected_outputs'])
                and all(after['inputs'].get(p)==sha for p,sha in products.items())
                and not after.get('outputs'), 'compiler products differ')
        for p,h in before['inputs'].items():
            if p.startswith(directory_name+'/'):
                require(rows[str(Path(p).relative_to(native))]['sha256']==h, 'changed diagnostic input')


def inventory(native,roots,parents,saved,action):
    rows,signatures,documents = {},{},{}
    repairable = {str(Path(k).parent) for k in (saved or {}) if targets(k)}
    for folder,fd in parents.items():
        meta = attr(fd)
        if saved is not None:
            meta['atime_ns'] = saved[folder]['atime_ns']
            if action == 'restore' and folder in repairable:
                meta['mtime_ns'] = saved[folder]['mtime_ns']
        rows[folder] = meta
        for leaf in sorted(os.listdir(fd)):
            name = folder+'/'+leaf
            if name in parents:
                continue
            require(saved is None or name in saved,'unexpected diagnostic member')
            with opened(fd,leaf) as stream:
                live = stream.fileno()
                fcntl.flock(live,fcntl.LOCK_EX|fcntl.LOCK_NB)
                info = attr(live)
                sig = signature(os.fstat(live))
                if saved is not None:
                    info['atime_ns'] = saved[name]['atime_ns']
                if leaf in ('request.json','receipt.json'):
                    raw = stream.read(2**20+1)
                    require(len(raw) == info['size'], 'oversized record')
                    documents[name] = json.loads(raw)
                    info['sha256'] = digest(raw)
                else:
                    info['sha256'] = stream_sha(stream)
                require(signature(os.fstat(live)) == sig, 'file changed during read')
                signatures[name] = sig
                rows[name] = info
    if saved is not None:
        for name in saved.keys()-rows.keys():
            require(targets(name),'missing retained evidence')
            rows[name] = saved[name]
        require(saved == rows, 'changed diagnostic tree')
    order = sanity(rows)
    verify_receipts(native,roots,rows,documents)
    return rows,order,signatures


def local(parents,key):
    path = Path(key)
    require(targets(key),'protected member')
    return parents[str(path.parent)],path.name


def info_for(name,meta):
    entry = tarfile.TarInfo(name)
    entry.size,entry.uid,entry.gid = meta['size'],meta['uid'],meta['gid']
    entry.mode,entry.mtime = meta['mode'],meta['mtime_ns']//10**9
    return entry


def pack(repo,rows,order,parents):
    with directory((repo/ARCHIVE).parent) as folder:
        fd = os.open(ARCHIVE.name,os.O_RDWR|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600,dir_fd=folder)
        with os.fdopen(fd,'w+b') as archive:
            with subprocess.Popen([ZSTD,'-q','--single-thread','--long=27','-10','-c'],
                                  stdin=subprocess.PIPE,stdout=archive,env=ENV) as job:
                with tarfile.open(fileobj=job.stdin,mode='w|',format=tarfile.USTAR_FORMAT,
                                  bufsize=cold.BLOCK) as tar:
                    for key in order:
                        with opened(*local(parents,key)) as stream:
                            tar.addfile(info_for(key,rows[key]),stream)
                job.stdin.close()
                require(job.wait()==0,'zstd compression failed')
            os.fsync(fd)
        os.fsync(folder)


def unpack(archive,rows,order,parents,live,restore=None):
    """No extraction. All destinations come from the separately pinned selection."""
    archive.seek(0)
    with subprocess.Popen([ZSTD,'-qdc','--long=27'],stdin=archive,stdout=subprocess.PIPE,env=ENV) as job:
        with tarfile.open(fileobj=job.stdout,mode='r|',bufsize=cold.BLOCK) as tar:
            for key,member in zip(order,tar,strict=True):
                expected = info_for(key,rows[key])
                require(not member.issparse() and member.type == tarfile.REGTYPE
                        and all(getattr(member,k)==getattr(expected,k)
                                for k in ('name','size','uid','gid','mode','mtime')),
                        'different archive path, type or metadata')
                with ExitStack() as files:
                    stream = files.enter_context(tar.extractfile(member))
                    src = files.enter_context(opened(*local(parents,key))) if key in live else None
                    payload = io.BytesIO() if restore is not None and key in restore else None
                    h = hashlib.sha256()
                    for block in iter(lambda:stream.read(cold.BLOCK),b''):
                        if src is not None:
                            require(src.read(len(block)) == block, 'different live bytes')
                        h.update(block)
                        if payload is not None:
                            payload.write(block)
                    require(h.hexdigest()==rows[key]['sha256'] and (src is None or src.read(1)==b''),
                            'wrong archive bytes')
                    if payload is not None:
                        yield key,payload.getvalue()
        while job.stdout.read(cold.BLOCK):
            pass
        require(job.wait()==0,'zstd read failed')


def recheck(native,parents,signatures):
    for key,fd in parents.items():
        with directory(native/key) as actual:
            require(os.path.samestat(os.fstat(fd),os.fstat(actual)), 'moved directory')
    for key,sig in signatures.items():
        path = Path(key)
        require(sig == signature(os.stat(path.name,dir_fd=parents[str(path.parent)],follow_symlinks=False)),
                'member replaced after preflight')


def restore_one(parent,leaf,meta,payload,probe=False):
    fd = os.open('.',os.O_RDWR|os.O_TMPFILE,0o600,dir_fd=parent)
    with os.fdopen(fd,'w+b') as stream:
        require(stream.write(payload)==len(payload),'short write')
        stream.seek(0)
        require(stream_sha(stream) == meta['sha256'],'restore readback failed')
        os.fchmod(fd,meta['mode'])
        os.utime(fd,ns=(meta['atime_ns'],meta['mtime_ns']))
        os.fsync(fd)
        require(dict(attr(fd),sha256=meta['sha256']) == meta,'metadata restore failed')
        if not probe:
            os.link(f'/proc/self/fd/{fd}',leaf,dst_dir_fd=parent,follow_symlinks=True)
            os.fsync(parent)


def operation(repo,native,action,pin=None,apply=False):
    require(action in ('pack','verify','retire','restore') and
            (pin is None if action=='pack' else isinstance(pin,str) and re.fullmatch('[0-9a-f]{64}',pin))
            and (not apply or action in ('restore','retire')), 'unsupported request')
    require(digest(Path(cold.__file__).read_bytes())==HELPER,'recovery helper changed')
    with ExitStack() as stack:
        files = cold.Inputs(stack)
        lock = files.open(LOCK)[1]
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        fcntl.flock(stack.enter_context(directory(native)),fcntl.LOCK_EX|fcntl.LOCK_NB)
        names = published(files,repo,ROOTS,ROOT_PIN).decode().splitlines()
        require(len(set(names))==len(names)==TRIALS and all(
            re.fullmatch(r'hol-[A-Za-z0-9-]+(?:/[A-Za-z0-9_-]+)+',n) for n in names),'unsafe trial name')
        quiet(native,names)
        saved = None
        if action != 'pack':
            raw = published(files,repo,MANIFEST,pin)
            saved = json.loads(raw)['inventory']
            sanity(saved)
        parents = discover(stack,native,names)
        rows,order,live = inventory(native,names,parents,saved,action)
        if action == 'pack':
            pack(repo,rows,order,parents)
        archive = files.open(repo/ARCHIVE)[1]
        sha = stream_sha(archive)
        size = os.fstat(archive.fileno()).st_size
        plan = dict(schema='hol_diagnostic_products_v1',roots_sha256=ROOT_PIN,helper_sha256=HELPER,
                    inventory=rows,archive_sha256=sha,archive_bytes=size,files=COUNT,bytes=TOTAL,
                    **FLAGS)
        if action != 'pack':
            require(canonical(plan)==raw,'manifest changed')
            cold.git_bytes(repo,ARCHIVE,sha)
        require(not list(unpack(archive,rows,order,parents,live)), 'unexpected restore')
        files.recheck()
        recheck(native,parents,live)
        if action == 'pack':
            return plan
        retiring = action == 'retire'
        pending = [k for k in order if action != 'verify' and ((k in live)==retiring)]
        folders = {str(Path(k).parent) for k in order}
        repairs = [k for k in folders if os.fstat(parents[k]).st_mtime_ns != rows[k]['mtime_ns']]
        require(not repairs or action=='restore','changed directory, restore first')
        if apply:
            if retiring and pending:
                # Probe each permission class on this filesystem before any unlink.
                seen = set()
                for k in pending:
                    if rows[k]['mode'] not in seen:
                        with opened(*local(parents,k)) as stream:
                            restore_one(*local(parents,k),rows[k],stream.read(),probe=True)
                        seen.add(rows[k]['mode'])
            if not retiring and pending:
                fs = os.fstatvfs(parents[names[0]])
                require(len(pending)<fs.f_favail and
                        sum((rows[k]['size']+fs.f_frsize-1)//fs.f_frsize for k in pending)<fs.f_bavail,
                        'insufficient restoration space')
            quiet(native,names)
            files.recheck()
            recheck(native,parents,live)
            if retiring:
                for key in pending:
                    parent,leaf = local(parents,key)
                    with opened(parent,leaf) as victim:
                        fcntl.flock(victim,fcntl.LOCK_EX|fcntl.LOCK_NB)
                        require(live[key]==signature(os.fstat(victim.fileno()))==
                                signature(os.stat(leaf,dir_fd=parent,follow_symlinks=False)),
                                'member changed before unlink')
                        os.unlink(leaf,dir_fd=parent)
            elif pending:
                for key,payload in unpack(archive,rows,order,parents,live,set(pending)):
                    restore_one(*local(parents,key),rows[key],payload)
            changed = {str(Path(k).parent) for k in pending} | set(repairs)
            for name in changed:
                fd,meta = parents[name],rows[name]
                os.utime(fd,ns=(meta['atime_ns'],meta['mtime_ns']))
                os.fsync(fd)
            _,_,after = inventory(native,names,parents,rows,'verify')
            require(set(after)&set(order)==(set() if retiring else set(order)),'incomplete operation')
            files.recheck()
            recheck(native,parents,after)
        return dict(action=action,applied=apply,manifest_sha256=pin,archive_bytes=size,
                    initially_present=len(set(live)&set(order)),change_files=len(pending),
                    change_bytes=sum(rows[k]['size'] for k in pending),directory_repairs=repairs,**FLAGS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True,dest='action')
    commands.add_parser('pack')
    for mode in ('verify','retire','restore'):
        command = commands.add_parser(mode)
        command.add_argument('--sha256',dest='pin',required=True)
        if mode != 'verify':
            command.add_argument('--apply',action='store_true')
    sys.stdout.buffer.write(canonical(operation(Path.cwd(),NATIVE,**vars(parser.parse_args()))))
