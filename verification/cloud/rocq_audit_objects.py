"""Archive only copied .vo inputs from four fixed historical Agua audits.

A storage operation is not a proof. Run from the repository root as the
original user with proof drivers, historical readers and storage work idle.
Keep the archive, manifest, published pins and original receipt trees.
"""
import argparse
from contextlib import ExitStack
import fcntl
import io
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tarfile

import hol_log_cold as cold
import rocq_diagnostic_archive as archive
import rocq_incremental as inc
import rocq_plan_delta as delta
import rocq_refused_copies as refused
import rocq_staged_sources as staged
import rocq_startup_copies as copies
from linux_job import DEFAULT_LOCK
from rocq_diagnostic_archive import component, digest, directory, encode, need, parse

BASE = refused.BASE
EVIDENCE = refused.EVIDENCE
FOLDER = EVIDENCE/'agua-audit-object-storage-v1'
MANIFEST = FOLDER/'manifest.json'
PINS = FOLDER/'pins.json'
PIN = 'a1926d934095e120abec029592e55e7ba98abd1e141df72dfe3b55ebe0f5c276'
SOURCE = 'b7301543931391d399595733ba3deec6b26d8dfb266de84b2f73c15ba4e202f4'
NAMES = tuple('agua-'+part+'-audit-v1' for part in ('linked','ordered','open-combined','boot'))
LINKED,ORDERED,STOPPED,BOOT = NAMES
COUNTS = {
    LINKED:(5535,48,11077,254932311),
    ORDERED:(6002,57,12011,301739559),
    STOPPED:(6204,71,12416,311855420),
    BOOT:(6237,75,12482,313297513),
}
ORIGINS = {
    LINKED:{'agua-elf-linked-queue-v3':5511,'agua-guards-and-map-v4':24},
    ORDERED:{'agua-ordered-workers-v3':5982,'agua-elf-linked-queue-v3':20},
    STOPPED:{'agua-open-combined-v2':6204},
    BOOT:{'agua-open-combined-v2':6204,'agua-pin-calls-v4':31,'agua-concrete-return-v1':2},
}
RECEIPTS = {
    LINKED:'10968328482b8b16a3f2afbc0efe910032f9f4b4ddfc2f673db5de31558d2d68',
    ORDERED:'d998459213b7d011a7cd17d7e8798e84bdbbc5816842d84b840328def276d160',
    STOPPED:'f0ae5a1f910fb94c1c277e1bd298878ed0064d61c9136a3968e50dc3e8ddc578',
    BOOT:'860b14a8cad71189e38232836d9777ad07e7ad60b41a414bcb6b0163d71c9c6f',
}
FLAGS = archive.FLAGS
READ = archive.READ | os.O_NOATIME
ZSTD = '/usr/bin/zstd'
ENV = {'PATH':'/usr/bin:/bin'}
LIMIT = 44 << 20
PASS = 'command_passed_not_proof_accepted'


def load_pins():
    pins = parse(refused.committed(PINS,PIN))
    protected = staged.PROTECTED | staged.OTHER_PROTECTED | refused.ORIGINS.keys() | {refused.OLD,refused.OK}
    need(pins.keys() == set(NAMES) and protected.isdisjoint(pins), 'wrong or protected roster')
    return pins


def selection(name,base,docs):
    plan,pins = delta.unpack(base,parse(docs['delta.json']))
    data = parse(plan)
    profile = name.removesuffix('-audit-v1')
    inc.validate_profile(profile,data['modules'],data['targets'])
    modules,roots,_,size = COUNTS[name]
    pre = parse(docs['preflight.json'])
    need(len(data['modules']) == modules and len(data['targets']) == roots
         and pre['closure'] == inc.closure_digest(data['modules'],data['targets'])
         and pre['selected_object_bytes' if name == LINKED else 'object_bytes'] == size
         and all(pre[k] is False for k in FLAGS), 'wrong historical selection')
    launch,terminal = (parse(docs[k+'-tool-return.json']) for k in ('launch','terminal'))
    argv = launch['arguments']['cmd'].split()
    need(launch['tool']=='exec_command' and terminal['tool']=='write_stdin'
         and terminal['arguments']['session_id'] == launch['result']['session_id']
         and terminal['result']['exit_code'] == int(name==STOPPED)
         and argv[argv.index('--build')+1] == str(BASE/name)
         and argv[argv.index('--profile')+1] == profile and '--compile-only' not in argv
         and [argv[i+1] for i,v in enumerate(argv) if v=='--origin'] == [str(BASE/n) for n in ORIGINS[name]],
         'unexpected driver invocation or exit')
    if name != STOPPED:
        origins = parse(docs['check-origins.log'])
        need(origins['proof_job_run'] is False and all(origins[k] is False for k in FLAGS)
             and origins['origins'] == [dict(origin=str(BASE/name),plan_modules=modules,
                 copied_original_compiles=modules,verified_successful_compiles=modules,
                 missing_success_markers=0)], 'incomplete compiler origin review')
    return plan,pins


def terminal(name,docs,result,receipt,log):
    """Three successful recursive checks and one specific stopped request."""
    expected = COUNTS[name][0]
    started = re.findall(rb'^Checking library: ConLeche\.([A-Za-z0-9_]+)$',log,re.M)
    if name == STOPPED:
        leader = receipt['leader']
        need(result['status']=='failed' and result['recursive_kernel_checked'] is False
             and receipt['status']=='resource_stopped' and receipt['exit_code']==-15
             and receipt['failure']=='RuntimeError: live memory reserve'
             and receipt['stop_action']==[dict(pid=leader['pid'],signal=15,start_ticks=leader['start_ticks'])]
             and receipt['minimum_headroom_bytes']==7514669056 < receipt['policy']['reserve_bytes']==7516192768
             and len(set(started))==len(started)==645 and started[-1]==b'AguaCheckerInlineBatch056'
             and set(map(bytes.decode,started)) < set(result['reused_modules'])
             and b'CONTEXT SUMMARY' not in log, 'different reserve stop')
    else:
        need(result['status']=='recursive_kernel_checked_not_correspondence_accepted'
             and result['recursive_kernel_checked'] is True and result['kernel_receipt']==result['commands'][-1]
             and receipt['status']==PASS and receipt['exit_code']==0 and receipt['failure'] is None
             and len(started)==expected and sorted(map(bytes.decode,started))==sorted(result['reused_modules'])
             and inc.fresh.kernel_summary(log.decode())==result['assumption_categories'],
             'different kernel outcome')


def verify(name,tree,docs,base):
    """Reconstruct the entire local kernel input map independently of the live objects."""
    root = BASE/name
    plan,pins = selection(name,base,docs)
    need(tree['source-plan.json'].data==plan and tree['source-pins.json'].data==pins,
         'wrong archived selection')
    modules,targets = parse(plan)['modules'],parse(plan)['targets']
    identity,result = (parse(tree[k+'.json'].data) for k in ('identity','result'))
    review = docs['inspect-stop-v3.log' if name==STOPPED else 'inspect-finish.log']
    need(('Result ' if name==STOPPED else 'Kernel result ').encode()+digest(tree['result.json'].data).encode()
         in review.splitlines() and b'Kernel receipt '+RECEIPTS[name].encode() in review.splitlines(),
         'wrong result or terminal pin')
    need(identity['profile']==name.removesuffix('-audit-v1') and identity['compile_only'] is False
         and result['compile_only'] is result['partial_certificate_issued'] is False
         and all(d[k] is False for d in (identity,result) for k in FLAGS)
         and not result['failed_modules'] and not result['blocked_modules'] and not result['compiled_modules']
         and sorted(result['reused_modules'])==sorted(modules)
         and len(result['commands'])==6 and identity['plan_sha256']==digest(plan)
         and identity['source_pins_sha256']==digest(pins), 'incomplete reuse or changed identity')
    prior = result['origin_metadata_and_artifact_hashes']
    need([x['path'] for x in identity['origins']]==[str(BASE/k) for k in ORIGINS[name]]
         and all(prior[x['path']+'/identity.json']==x['identity_sha256'] for x in identity['origins']),
         'wrong original identity')
    expected = {str(root/'controls'/Path(k).name):h for k,h in identity['helpers'].items()}
    need(identity['helper_snapshots']==expected and
         all(digest(tree[str(Path(k).relative_to(root))].data)==h for k,h in expected.items()),
         'wrong control files')
    runner = expected[str(root/'controls/linux_job.py')]
    for k in ('identity.json','source-pins.json','source-plan.json'):
        expected[str(root/k)] = digest(tree[k].data)
    need({k for k in tree if k.startswith('compiled/')}=={'compiled/'+m+'.json' for m in modules},
         'different compiler marker roster')
    objects = {}
    counts = dict.fromkeys(ORIGINS[name],0)
    for m,row in modules.items():
        marker = parse(tree['compiled/'+m+'.json'].data)
        ref = marker['original_compile_receipt']
        parent = marker['origin_marker']
        source = Path(parent['path']).parents[1]
        key = marker['object_sha256']
        need(marker['kind']=='reused_successful_linux_compile' and marker['module']==m
             and all(marker[k] is False for k in FLAGS)
             and source.name in counts and source.parent==BASE
             and parent['path']==str(source/'compiled'/(m+'.json'))
             and prior[parent['path']]==parent['sha256']
             and prior[ref['receipt']]==ref['receipt_sha256']
             and Path(ref['receipt']).parents[2].name not in NAMES
             and prior[str(source/(m+'.vo'))]==key and copies.SHA256.fullmatch(key)
             and marker['source_sha256']==row['sha256']==digest(tree[m+'.v'].data),
             'wrong compiler provenance: '+m)
        objects[m+'.vo'] = key
        counts[source.name] += 1
        expected[str(root/(m+'.v'))] = row['sha256']
        expected[str(root/(m+'.vo'))] = key
    need(counts==ORIGINS[name] and len(expected)==COUNTS[name][2], 'different origin counts')
    for m,row in modules.items():
        marker = parse(tree['compiled/'+m+'.json'].data)
        need(marker['dependencies']=={d:dict(object_sha256=objects[d+'.vo']) for d in row['imports']},
             'incorrect dependency map')
    seen = set()
    for i,ref in enumerate(result['commands']):
        path = Path(ref['receipt'])
        need(path.parent.parent==root/'evidence' and path.name=='receipt.json'
             and path not in seen,'nonlocal or repeated command')
        seen.add(path)
        folder = path.parent.relative_to(root)
        raw = tree[str(folder/path.name)].data
        rc = parse(raw)
        ev = rc['evidence_files']
        files = {'admission.json','samples.jsonl','command.log','request.json'}
        if i!=5 or name!=STOPPED:
            files.add('final-memory.json')
        need(digest(raw)==ref['receipt_sha256'] and ev.keys()==files and
             all(digest(tree[str(folder/k)].data)==h for k,h in ev.items()),'changed command evidence')
        req = parse(tree[str(folder/'request.json')].data)
        need(rc['cwd']==str(root) and rc['runner_sha256']==runner and not rc.get('outputs')
             and not rc['expected_outputs'] and all(d[k] is False for d in (req,rc) for k in FLAGS)
             and all(rc[k]==v for k,v in req.items() if k not in ('status','failure','exit_code'))
             and req['status']=='not_started' and req['failure'] is req['exit_code'] is None,
             'different request, receipt or control')
        if i!=5:
            need(rc['status']==PASS and rc['exit_code']==0 and rc['failure'] is None
                 and not any(p.endswith('.vo') for p in rc['inputs']), 'preflight references object')
    checker = str(BASE/'opam/conleche-linux/bin/coqchk')
    need(digest(raw)==RECEIPTS[name] and (name==STOPPED or raw==docs['kernel-receipt.json'])
         and b'Request SHA256 '+ev['request.json'].encode() in review.splitlines()
         and rc['command']==[checker,'-o','-R','.','ConLeche',*['ConLeche.'+m for m in targets]]
         and rc['executable']==dict(path=checker,sha256=identity['tool_sha256']['coqchk'])
         and rc['policy']==inc.policies(identity['profile']) and rc['inputs']==expected, 'kernel command or input map changed')
    terminal(name,docs,result,rc,tree[str(folder/'command.log')].data)
    return objects


def snapshot_tree(fd):
    """Exclude only direct regular .vo files. Read everything with O_NOATIME."""
    rows,objects = {},set()
    def walk(parent,prefix):
        before = os.fstat(parent)
        rows[prefix] = archive.Entry(stat.S_IMODE(before.st_mode),before.st_mtime_ns,None)
        for leaf in os.listdir(parent):
            component(leaf)
            key = prefix+'/'+leaf if prefix else leaf
            st = os.stat(leaf,dir_fd=parent,follow_symlinks=False)
            if stat.S_ISDIR(st.st_mode):
                child = os.open(leaf,READ|os.O_DIRECTORY,dir_fd=parent)
                try:
                    need(archive.snapshot(os.fstat(child))==archive.snapshot(st),'directory replaced')
                    walk(child,key)
                finally:
                    os.close(child)
            else:
                need(stat.S_ISREG(st.st_mode) and st.st_nlink==1 and st.st_size<=archive.MAX_FILE,
                     'linked, large or nonregular member')
                if not prefix and leaf.endswith('.vo'):
                    objects.add(leaf)
                    continue
                with os.fdopen(os.open(leaf,READ,dir_fd=parent),'rb') as stream:
                    data = stream.read(st.st_size+1)
                    need(len(data)==st.st_size and archive.snapshot(os.fstat(stream.fileno()))==archive.snapshot(st),
                         'changed file during scan')
                    rows[key] = archive.Entry(stat.S_IMODE(st.st_mode),st.st_mtime_ns,data)
        need(archive.snapshot(os.fstat(parent))==archive.snapshot(before),'changed directory during scan')
    walk(fd,'')
    archive.tree_ok(rows)
    return rows,objects


def inspect(name,fd,pins,base,action,saved):
    docs = {k:refused.committed(EVIDENCE/name/k,h) for k,h in pins.items()}
    need(docs['build.tar.gz.sha256']==f"{pins['build.tar.gz']}  {EVIDENCE/name/'build.tar.gz'}\n".encode(),
         'different base archive pin')
    root,tree = archive.read_base(docs.pop('build.tar.gz'))
    need(root==name,'wrong historical root')
    objects = verify(name,tree,docs,base)
    current,live = snapshot_tree(fd)
    old = None if saved is None else saved['history']
    history = copies.history_times(tree,current,action,old)
    need(live <= objects.keys() and (saved is not None or live==objects.keys()),'unexpected or missing object')
    st = os.fstat(fd)
    need(st.st_uid==os.geteuid() and st.st_gid==os.getegid() and not os.listxattr(fd),'wrong build owner')
    return objects,live,dict(history=history,atime_ns=st.st_atime_ns if saved is None else saved['atime_ns'],
                             mode=stat.S_IMODE(st.st_mode),uid=st.st_uid,gid=st.st_gid)


def read(fd,leaf,key,saved=None):
    with os.fdopen(os.open(component(leaf),READ,dir_fd=fd),'rb') as stream:
        n = stream.fileno()
        fcntl.flock(n,fcntl.LOCK_EX|fcntl.LOCK_NB)
        st = os.fstat(n)
        fields = copies.metadata(st)
        need(st.st_uid==os.geteuid() and st.st_gid==os.getegid() and not os.listxattr(n)
             and fields[0]==0o600 and 0<fields[2]<=LIMIT, 'unsafe audit copy')
        data = stream.read(st.st_size+1)
        sig = archive.snapshot(st)
        need(archive.snapshot(os.fstat(n))==sig and len(data)==st.st_size and digest(data)==key,
             'changed audit object: '+leaf)
        row = [key,fields[0],fields[1],fields[2],st.st_atime_ns if saved is None else saved[4]]
        need(saved is None or saved==row,'changed object metadata')
        return data,row,sig


def review(dirs,pins,base,action,saved):
    records,signatures = {},{}
    for n,fd in dirs.items():
        prior = None if saved is None else saved[n]
        objects,live,record = inspect(n,fd,pins[n],base,action,prior)
        rows = record['objects'] = {}
        for leaf,key in sorted(objects.items()):
            old = None if prior is None else prior['objects'][leaf]
            if leaf in live:
                _,row,signatures[(n,leaf)] = read(fd,leaf,key,old)
            else:
                row = old
            need(row[0]==key and row[1]==0o600 and len(row)==5
                 and all(type(k) is int and 0 <= k < 2**63 for k in row[1:])
                 and 0<row[3]<=LIMIT,'wrong object index')
            rows[leaf] = row
        need(sum(row[3] for row in rows.values())==COUNTS[n][3] and (prior is None or record==prior),
             'different audit inventory')
        records[n] = record
    return records,signatures


def buckets(records):
    """Independent content-addressed tar frames, capped before compression."""
    grouped,sizes = {},{}
    for n,trial in records.items():
        for leaf,row in trial['objects'].items():
            key = row[0]
            grouped.setdefault(key,[]).append((n,leaf))
            need(sizes.setdefault(key,row[3])==row[3], 'inconsistent shared length')
    part,total = [],0
    for key in sorted(grouped,key=lambda k:(grouped[k][0][1],k)):
        amount = 512+((sizes[key]+511)//512)*512
        need(amount<=LIMIT,'member too large')
        if total+amount>LIMIT:
            yield part
            part,total = [],0
        part.append((key,sizes[key],grouped[key]))
        total += amount
    if part:
        yield part


def write_part(relative,part,dirs,rows):
    with directory(refused.REPO/relative.parent) as folder:
        fd = os.open(relative.name,os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW|os.O_RDWR,0o600,dir_fd=folder)
        with os.fdopen(fd,'w+b') as output:
            with subprocess.Popen([ZSTD,'-q','--single-thread','-10','-c'],stdin=subprocess.PIPE,
                                  stdout=output,env=ENV) as job:
                with tarfile.open(fileobj=job.stdin,mode='w|',format=tarfile.USTAR_FORMAT) as tar:
                    for key,size,locations in part:
                        name,leaf = locations[0]
                        raw = read(dirs[name],leaf,key,rows[name]['objects'][leaf])[0]
                        info = tarfile.TarInfo(key)
                        info.size,info.mode = size,0o600
                        tar.addfile(info,io.BytesIO(raw))
                job.stdin.close()
                need(job.wait()==0,'compression failed')
            os.fsync(fd)
            output.seek(0)
            checksum = cold.stream_sha(output)
        os.fsync(folder)
    return checksum


def restore_one(parent,leaf,entry,data,probe=False):
    """Recover into an independent unpublished inode, then link without replacing."""
    key,mode,mtime,size,atime = entry
    need(leaf.endswith('.vo') and component(leaf)==leaf and len(data)==size and digest(data)==key,
         'wrong restore bytes or name')
    fd = os.open('.',os.O_RDWR|os.O_TMPFILE,0o600,dir_fd=parent)
    with os.fdopen(fd,'w+b') as stream:
        need(stream.write(data)==size,'short write')
        stream.seek(0)
        need(stream.read(size+1)==data,'restore readback failed')
        os.fchmod(fd,mode)
        os.utime(fd,ns=(atime,mtime))
        os.fsync(fd)
        st = os.fstat(fd)
        need(st.st_uid==os.geteuid() and st.st_gid==os.getegid() and not os.listxattr(fd)
             and st.st_size==size and stat.S_IMODE(st.st_mode)==mode
             and st.st_mtime_ns==mtime and st.st_atime_ns==atime, 'metadata readback failed')
        if not probe:
            os.link(f'/proc/self/fd/{fd}',leaf,dst_dir_fd=parent,follow_symlinks=True)


def compare_part(stream,part,dirs,rows,live,restore=False):
    stream.seek(0)
    with subprocess.Popen([ZSTD,'-qdc'],stdin=stream,stdout=subprocess.PIPE,env=ENV) as job:
        with tarfile.open(fileobj=job.stdout,mode='r|',bufsize=cold.BLOCK) as tar:
            for (key,size,locations),info in zip(part,tar,strict=True):
                need(info.type==tarfile.REGTYPE and not info.issparse() and info.name==key
                     and info.size==size and info.mode==0o600,'wrong archive entry')
                with tar.extractfile(info) as source:
                    data = source.read(size+1)
                need(len(data)==size and digest(data)==key,'corrupt object in archive')
                for name,leaf in locations:
                    row = rows[name]['objects'][leaf]
                    if (name,leaf) in live:
                        payload,_,sig = read(dirs[name],leaf,key,row)
                        need(payload==data and sig==live[name,leaf],'different live bytes')
                    elif restore:
                        restore_one(dirs[name],leaf,row,data)
        while job.stdout.read(cold.BLOCK):
            pass
        need(job.wait()==0,'Zstandard verification failed')


def attached(dirs):
    for name,fd in dirs.items():
        with directory(BASE/name) as actual:
            need(os.path.samestat(os.fstat(actual),os.fstat(fd)),'audit directory moved')


def quiet():
    for proc in Path('/proc').glob('[0-9]*'):
        if proc.name==str(os.getpid()):
            continue
        try:
            if proc.stat().st_uid!=os.geteuid():
                continue
            argv = [v.rsplit(b'/',1)[-1] for v in (proc/'cmdline').read_bytes().split(b'\0') if v]
            if argv and argv[0].startswith(b'python'):
                need(not any(v.endswith(b'.py') and v.startswith((b'rocq_',b'hol_',
                         b'replay_hol_',b'linux_job',b'restore_rocq_origins')) for v in argv[1:]),
                     'active proof or recovery driver')
            need(not argv or argv[0] not in (b'coqchk',b'coqc',b'ocamlrun'),'active proof job')
        except (FileNotFoundError,ProcessLookupError):
            continue


def execute(action,pin=None,apply=False):
    need(action in ('pack','verify','retire','restore') and
         (pin is None if action=='pack' else isinstance(pin,str) and copies.SHA256.fullmatch(pin))
         and (not apply or action in ('retire','restore')), 'invalid request')
    with ExitStack() as stack:
        files = cold.Inputs(stack)
        lock = files.open(DEFAULT_LOCK)[1]
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        native = stack.enter_context(directory(BASE))
        fcntl.flock(native,fcntl.LOCK_EX|fcntl.LOCK_NB)
        quiet()
        pins = load_pins()
        base = refused.committed(EVIDENCE/'agua-elf-request-rows-v1/plan.json',SOURCE)
        saved = None
        if action!='pack':
            raw = refused.committed(MANIFEST,pin)
            saved = parse(raw)
            need(saved['trials'].keys()==set(NAMES),'wrong saved trials')
        dirs = {}
        for name in NAMES:
            fd = os.open(name,READ|os.O_DIRECTORY,dir_fd=native)
            stack.callback(os.close,fd)
            dirs[name] = fd
        stats = [os.fstat(fd) for fd in (native,*dirs.values())]
        need(len({s.st_ino for s in stats})==len(stats) and len({s.st_dev for s in stats})==1,
             'aliased or mixed filesystems')
        rows,live = review(dirs,pins,base,action,None if saved is None else saved['trials'])
        plan = dict(schema='agua_audit_object_storage_v1',pins_sha256=PIN,source_base=SOURCE,
                    trials=rows,parts={},original_bytes=sum(COUNTS[n][3] for n in NAMES),**FLAGS)
        streams = []
        for index,part in enumerate(buckets(rows),1):
            path = FOLDER/f'objects-{index:02d}.tar.zst'
            if action=='pack':
                expected = write_part(path,part,dirs,rows)
            else:
                expected = saved['parts'][path.name]['sha256']
                cold.git_bytes(refused.REPO,path,expected)
            stream = files.open(refused.REPO/path)[1]
            need(cold.stream_sha(stream)==expected,'different archive digest')
            plan['parts'][path.name] = dict(sha256=expected,bytes=os.fstat(stream.fileno()).st_size,
                                            objects=len(part))
            compare_part(stream,part,dirs,rows,live)
            streams.append((stream,part))
        files.recheck()
        attached(dirs)
        if action=='pack':
            return plan
        need(encode(plan)+b'\n'==raw,'different recovery manifest')
        retiring = action=='retire'
        pending = [(name,leaf) for name in NAMES for leaf in rows[name]['objects']
                   if action!='verify' and (((name,leaf) in live)==retiring)]
        repairs = [n for n,fd in dirs.items() if os.fstat(fd).st_mtime_ns!=rows[n]['history']['root_ns']]
        need(action=='restore' or not repairs,'changed root time')
        if apply:
            if retiring and pending:
                n,leaf = pending[0]
                row = rows[n]['objects'][leaf]
                restore_one(dirs[n],leaf,row,read(dirs[n],leaf,row[0],row)[0],probe=True)
            if not retiring and pending:
                fs = os.fstatvfs(native)
                need(len(pending)<fs.f_favail and sum((rows[n]['objects'][k][3]+fs.f_frsize-1)//fs.f_frsize
                     for n,k in pending)<fs.f_bavail,'insufficient restore space')
            quiet()
            files.recheck()
            attached(dirs)
            if retiring:
                for name,leaf in pending:
                    fd = dirs[name]
                    with os.fdopen(os.open(leaf,READ,dir_fd=fd),'rb') as obj:
                        fcntl.flock(obj,fcntl.LOCK_EX|fcntl.LOCK_NB)
                        need(archive.snapshot(os.fstat(obj.fileno()))==live[name,leaf]==
                             archive.snapshot(os.stat(leaf,dir_fd=fd,follow_symlinks=False)),
                             'object changed before retirement')
                        os.unlink(leaf,dir_fd=fd)
            elif pending:
                for stream,part in streams:
                    compare_part(stream,part,dirs,rows,live,restore=True)
            for n in {n for n,k in pending}|set(repairs):
                os.utime(dirs[n],ns=(rows[n]['atime_ns'],rows[n]['history']['root_ns']))
                os.fsync(dirs[n])
            final,after = review(dirs,pins,base,'verify',rows)
            need(rows==final and len(after)==(0 if retiring else sum(v[0] for v in COUNTS.values())),
                 'incomplete storage action')
            for stream,part in streams:
                compare_part(stream,part,dirs,rows,after)
            attached(dirs)
            files.recheck()
        return dict(action=action,applied=apply,manifest_sha256=pin,initially_present=len(live),
                    changes=len(pending),bytes=sum(rows[n]['objects'][k][3] for n,k in pending),
                    repaired_roots=repairs,**FLAGS)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True,dest='action')
    commands.add_parser('pack')
    for mode in ('verify','retire','restore'):
        command = commands.add_parser(mode)
        command.add_argument('--sha256',dest='pin',required=True)
        if mode!='verify':
            command.add_argument('--apply',action='store_true')
    sys.stdout.buffer.write(encode(execute(**vars(parser.parse_args())))+b'\n')
