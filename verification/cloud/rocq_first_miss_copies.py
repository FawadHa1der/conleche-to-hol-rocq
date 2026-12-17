"""Recover only unconsumed imported objects in two superseded failed trials.

The sole source of object bytes is the retained 180-root presize audit.
Use an idle workspace. Plan, review and commit before any --apply.
"""
import argparse
from contextlib import ExitStack
import fcntl
import io
import os
from pathlib import Path
import shlex
import sys
import tarfile

import rocq_diagnostic_archive as archive
import rocq_reuse_review as guard
import rocq_worker_guard_copies as old
from rocq_diagnostic_archive import digest, directory, encode, need, parse, snapshot
from rocq_refused_copies import BASE, EVIDENCE as EV, REPO, committed

FLAGS = archive.FLAGS
FOLDER = EV/'agua-worker-first-miss-copies-v1'
MANIFEST = '039865a49ec45c64ca06efab230c10388070bf32425c457de87dab01986fcaa9'
ANCHOR = 'agua-worker-presize-audit-v3'
A,B,C = (f'agua-worker-first-miss-build-v{j}' for j in range(1,4))
TRIALS = (A,B)
PREVIOUS = {A:ANCHOR,B:A,C:B}
HOLD = (ANCHOR,A,B,C)
ORIGINS = ('agua-worker-call-audit-v1','agua-worker-nstr-entry-v5',
           'x64-rom-eq-return-v3','agua-worker-presize-build-v2')
SOURCES = ('linux-generated','checker-byte-groups-v1','checker-link-segments-v3')
# Reused, fresh, failed, blocked, closed assumption commands, distinct names.
COUNTS = {A:(6734,25,3,29,25,1788), B:(6759,7,2,23,25,1788), C:(6766,1,2,22,26,1801)}
MONITOR = '50fc6a44d9320d6ffb869c279a80c1964ae9cbba04d44298c992f2bf7de54aa1'
PYTHON = '/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
RUNTIME = 'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
DRIVER = '1beb48dbd32f639423e428d132b34fceb082854e911bd37c8c7e275c1dd4bd4e'
DELTA = '5a54cf249d839a99958f0d35098d36e55241fb9f0fe7d6b2ca0140c0f09ddd10'
BASE_PLAN = 'b7301543931391d399595733ba3deec6b26d8dfb266de84b2f73c15ba4e202f4'
BUILD_TOOLS = {'rocq_incremental','rocq_plan_delta','rocq_fresh_v2','rocq_dependencies'}


def controls(restoring):
    path = EV.parent/'rocq_first_miss_copies.py'
    need(Path.cwd()==REPO and Path(__file__).absolute()==REPO/path,'unexpected invocation')
    own = digest(committed(path,digest((REPO/path).read_bytes())))
    doc = parse(committed(FOLDER/'manifest.json',MANIFEST))
    need(doc['schema']==1 and set(doc['pins'])==set(HOLD)
         and doc['tools']['rocq_incremental']==DRIVER and all(doc[k] is False for k in FLAGS)
         and set(TRIALS).isdisjoint(guard.staged.PROTECTED|guard.staged.OTHER_PROTECTED),'roster')
    # Restore needs only the archive validators and recovery tools, even
    # after the compiler acquires new profiles. No execution of archived code.
    tools = {**guard.TOOLS,**doc['tools']}
    if not restoring:
        import rocq_plan_delta
    for name,pin in tools.items():
        if restoring and name in BUILD_TOOLS:
            continue
        p = EV.parent/(name+'.py')
        need(Path(sys.modules[name].__file__).absolute()==REPO/p,'foreign helper')
        committed(p,pin)
    return own,doc['pins']


def consumer(name,args,restoring):
    need(type(args) is list and args and all(type(a) is str for a in args),'invalid command')
    if not restoring and guard.mentions(args,TRIALS):
        need(name in PREVIOUS and not any(Path(a).name=='rocq_focus.py' for a in args)
             and all(not guard.mentions(args,[t]) or t in (name,PREVIOUS[name]) for t in TRIALS),
             'unreviewed or focused consumer: '+name)


def stable(dirs,pins,restoring):
    guard.quiet(HOLD)
    seen = set()
    for p in (REPO/EV).glob('*/driver-start.json'):
        n = p.parent.name
        with directory(p.parent) as fd:
            start = old.single_file(fd,p.name,1<<20)
            end = old.single_file(fd,'driver-exit.json',1<<20)
        doc = parse(start)
        need(guard.terminal(doc,start,parse(end)),'unfinished or invalid launch: '+n)
        consumer(n,doc['argv'],restoring)
        if n in pins:
            need(pins[n][p.name]==digest(start) and pins[n]['driver-exit.json']==digest(end),
                 'historical launch changed')
            seen.add(n)
    need(seen==set(HOLD),'missing historical launch')
    for n,fds in dirs.items():
        guard.linked(*fds,n)


def argv(name):
    folder = EV/name/'inputs'
    args = [PYTHON,'-B','-u','verification/cloud/rocq_incremental.py',
            '--plan',str(folder/'plan.json'),'--source-pins',str(folder/'pins.json'),
            '--prefix',str(BASE/'opam/conleche-linux'),'--profile',
            'agua-worker-presize' if name==ANCHOR else 'agua']
    for folder in SOURCES:
        args.extend(['--source-root',str(BASE/folder)])
    if name!=ANCHOR:
        args.extend(['--compile-only','--keep-going'])
        if name!=A:
            args.append('--short-trials')
    for n in (ORIGINS if name==ANCHOR else (PREVIOUS[name],)):
        args.extend(['--origin',str(BASE/n)])
    return args+['--build',str(BASE/name)]


def records(name,pins):
    raw = {p:committed(EV/name/p,h) for p,h in pins[name].items()}
    start,end,launch,term = (parse(raw[k+'.json']) for k in
                             ('driver-start','driver-exit','launch-tool-return','terminal-tool-return'))
    args = argv(name)
    cmd = 'exec '+shlex.join(args[:3]+['verification/cloud/driver_exit.py']+args[3:])
    need(start['argv']==args and guard.terminal(start,raw['driver-start.json'],end)
         and start['interpreter_sha256']==RUNTIME and start['driver_sha256']==DRIVER
         and start['monitor_sha256']==MONITOR and launch['tool']=='exec_command'
         and start['cwd']==launch['arguments']['workdir']==str(REPO)
         and end['launch_tool_sha256']==pins[name]['launch-tool-return.json']
         and launch['arguments']['cmd']==cmd and term['tool']=='write_stdin'
         and launch['result']['session_id']==term['arguments']['session_id']
         and term['result']['exit_code']==end['exit_code']==int(name!=ANCHOR)
         and all(start[k] is False for k in FLAGS),'unexpected launch')
    committed(EV/name/'driver.log',end['log_sha256'])
    return raw


def outputs(name,tree,result,side):
    expected = {name+'/'+n+'.vo':parse(tree['compiled/'+n+'.json'].data)['object_sha256']
                for n in result['compiled_modules']}
    p = EV/name/'new-compiler-outputs.tar.gz'
    pin = side.decode().split()[0]
    need(side==f'{pin}  {p}\n'.encode(),'output sidecar')
    found = {}
    with tarfile.open(fileobj=io.BytesIO(committed(p,pin)),mode='r:gz') as tar:
        for m in tar:
            need(m.name in expected and m.name not in found and m.isfile()
                 and m.sparse is None and 0<m.size<=archive.MAX_FILE,'wrong output archive')
            found[m.name] = digest(tar.extractfile(m).read())
    need(found==expected,'incomplete or changed fresh outputs')


def archived(name,pins,base,shared):
    docs = records(name,pins)
    info = parse(docs['archive.json'])
    raw = committed(EV/name/'build.retry.xz',info['archive_sha256'])
    n,tree = archive.decode(base,archive.V4,raw)
    result = old.checked_exit(tree['result.json'].data,parse(docs['driver-exit.json']),1)
    need(n==name and info==dict(archive.validate(n,tree),base_sha256=archive.V4,
         archive_sha256=digest(raw),archive_bytes=len(raw)) and info['resource_stop'] is None
         and parse(docs['verify.json'])==dict(info,compared=True,restored=False),'archive')
    ident = parse(tree['identity.json'].data)
    comp,delta,report = (parse(docs[k+'.json']) for k in ('comparison','delta','partial'))
    reused,fresh,failed,blocked,commands,names = COUNTS[name]
    need([info[k] for k in ('reused','new','failed','blocked')]==[reused,fresh,failed,blocked]
         and ident['driver_sha256']==DRIVER and ident['profile']=='agua'
         and ident['keep_going'] is ident['compiler_timing'] is True
         and ('trial_seconds' in ident)==(name!=A) and report['build']==name
         and report['closed_commands']==commands and report['distinct_names']==names
         and report['recursive_kernel_checked'] is False
         and report['blocked']==sorted(result['blocked_modules'])
         and {m:r['receipt_sha256'] for m,r in report['failed'].items()}==
             {m:r['receipt_sha256'] for m,r in result['failed_modules'].items()}
         and info['modules']==comp['source_hashes']==6791 and comp['imports']==98409
         and ident['plan_sha256']==comp['matched_plan_sha256']==delta['plan_sha256']
         and ident['source_pins_sha256']==comp['matched_pins_sha256']==delta['pins_sha256']
         and all(d[k] is False for d in (comp,report,delta) for k in FLAGS),'trial selection')
    if shared is not None:
        from rocq_plan_delta import unpack
        need(unpack(shared,delta)==(tree['source-plan.json'].data,tree['source-pins.json'].data),
             'source delta')
    outputs(name,tree,result,docs['new-compiler-outputs.tar.gz.sha256'])
    review = parse(docs['check-origins.log'])
    old.checked_origins(name,review,reused,fresh,6791)
    return tree,result,review


def marker(raw,n):
    m = parse(raw)
    need(m['module']==n and all(m[k] is False for k in FLAGS),'marker')
    ref = m['original_compile_receipt'] if 'receipt' not in m else {
        k:m[k] for k in ('receipt','receipt_sha256')}
    return digest(raw),m['object_sha256'],m['source_sha256'],ref,m['dependencies']


def anchor(dirs,pins):
    root = BASE/ANCHOR
    fd,compiled = dirs[ANCHOR]
    docs = records(ANCHOR,pins)
    result = old.checked_exit(old.single_file(fd,'result.json'),parse(docs['driver-exit.json']),0)
    old.checked_origins(ANCHOR,parse(docs['check-origins.log']),7664,0,7664)
    ref = result['kernel_receipt']
    p = Path(ref['receipt'])
    need(p.parent.parent==root/'evidence' and p.name=='receipt.json'
         and ref==result['commands'][-1] and ref['receipt_sha256']==pins[ANCHOR]['kernel-receipt.json'],
         'wrong kernel receipt')
    with directory(p.parent) as proof:
        need(old.single_file(proof,p.name)==docs['kernel-receipt.json'],'live audit receipt')
    rc = parse(docs['kernel-receipt.json'])
    hashes = rc['inputs']
    modules = result['reused_modules']
    identity = old.single_file(fd,'identity.json')
    need(result['status']=='recursive_kernel_checked_not_correspondence_accepted'
         and result['recursive_kernel_checked'] is True and result['compile_only'] is False
         and result['partial_certificate_issued'] is False
         and result['assumption_categories']==dict.fromkeys(old.CATEGORIES,'empty')
         and not result['compiled_modules'] and not result['failed_modules'] and not result['blocked_modules']
         and len(set(modules))==len(modules)==7664 and len(hashes)==15336
         and rc['cwd']==str(root) and Path(rc['command'][0]).name=='coqchk'
         and rc['command'][1:5]==['-o','-R','.','ConLeche'] and len(rc['command'])==185
         and rc['exit_code']==0 and rc['failure'] is None and all(rc[k] is False for k in FLAGS)
         and rc['status']=='command_passed_not_proof_accepted'
         and hashes[str(root/'identity.json')]==digest(identity),'audit boundary')
    rows = {}
    for n in modules:
        raw = old.single_file(compiled,n+'.json')
        rows[n] = marker(raw,n)
        need(rows[n][1:3]==tuple(hashes[str(root/(n+ext))] for ext in ('.vo','.v'))
             and parse(raw)['kind']=='reused_successful_linux_compile','audit marker')
    return digest(identity),rows


def lineage(name,tree,result,previous):
    root = BASE/PREVIOUS[name]
    raw = tree['identity.json'].data
    need(parse(raw)['origins']==[dict(path=str(root),identity_sha256=previous[0])],
         'parent identity')
    markers = {}
    for n in result['compiled_modules']+result['reused_modules']:
        data = tree['compiled/'+n+'.json'].data
        m = parse(data)
        row = markers[n] = marker(data,n)
        if m['kind']=='reused_successful_linux_compile':
            need('receipt' not in m and previous[1].get(n)==(m['origin_marker']['sha256'],*row[1:])
                 and m['origin_marker']['path']==str(root/'compiled'/(n+'.json')),
                 'broken marker or original receipt')
    if name!=A:
        need(set(result['reused_modules'])==previous[1].keys(),'missing inherited compile')
    return digest(raw),markers


def eligible(name,tree,result,audited):
    """Only imports from the original audit. Exclude *all* command I/O."""
    need(name in TRIALS and result['status']=='failed' and result['failed_modules']
         and result['compile_only'] is True and result['recursive_kernel_checked'] is False
         and result['partial_certificate_issued'] is False
         and all(result[k] is False for k in FLAGS),'protected build')
    root = BASE/name
    denied = set()
    for ref in result['commands']:
        key = str(Path(ref['receipt']).relative_to(root))
        data = tree[key].data
        rc = parse(data)
        need(rc['cwd']==str(root) and digest(data)==ref['receipt_sha256'],'receipt')
        for path in (*rc['inputs'],*rc['expected_outputs'],*rc.get('outputs',{})):
            if path.endswith('.vo'):
                need(str(root/Path(path).name)==path,'foreign object')
                denied.add(Path(path).name)
    fresh = set(result['compiled_modules'])
    need({n+'.vo' for n in fresh}<=denied,'unprotected compiler output')
    picked = {}
    for n in result['reused_modules']:
        leaf = n+'.vo'
        raw = tree['compiled/'+n+'.json'].data
        m = parse(raw)
        need(n not in fresh and m['kind']=='reused_successful_linux_compile'
             and 'receipt' not in m and m['source_sha256']==digest(tree[n+'.v'].data),'bad copy')
        if n in audited and leaf not in denied:
            ref = m['original_compile_receipt']['receipt']
            need(not any(Path(ref).is_relative_to(BASE/t) for t in TRIALS)
                 and marker(raw,n)[1:]==audited[n][1:],'local or different original receipt')
            picked[leaf] = m['object_sha256']
    need(picked,'empty selection')
    return picked


def coverage(name,ident,review,selected):
    """Replay only compiler provenance, including original dependency objects."""
    import rocq_incremental as inc
    roots = inc.Origins([BASE/name],*(ident[k] for k in ('tool_sha256','library_sha256','runtime')))
    need(inc.inspect_origins(roots)==review,'changed compiler origin check')
    for n,record in selected.items():
        need(all(BASE/n/k not in roots.hashes for k in record['copies']),
             'an original receipt or current compiler needs a selected object')


def source(path,sha):
    p = REPO/path
    need('..' not in p.parts and any(p.is_relative_to(root) for root in (REPO,*(BASE/k for k in SOURCES))),
         'source outside approved roots')
    with directory(p.parent) as fd:
        need(digest(old.single_file(fd,p.name))==sha,'changed selected source: '+str(p))


def pair(fd,root,leaf,key,saved=None):
    need(leaf.endswith('.vo') and archive.component(leaf)==leaf,'invalid leaf')
    origin,src = guard.read_file(root,leaf)
    need(digest(origin.data)==key and not origin.mode&0o022 and origin.data,'bad recovery object')
    try:
        actual,st = guard.read_file(fd,leaf)
    except FileNotFoundError:
        need(saved is not None,'missing initial copy')
        sig = None
        row = saved
    else:
        need(actual.data==origin.data and not os.path.samestat(st,src),'unequal or aliased copies')
        sig = snapshot(st)
        row = [key,actual.mode,actual.mtime,st.st_size,st.st_atime_ns if saved is None else saved[4]]
    need(len(row)==5 and row[0]==key and row[1] in (0o600,0o640,0o644)
         and row[3]==len(origin.data) and all(type(v) is int and 0<=v<2**63 for v in row[1:])
         and (saved is None or row==saved),'changed copy metadata')
    return origin.data,row,(snapshot(src),sig)


def inventory(keys,files,picked,action,saved):
    need(all(keys.get(k)==v for k,v in picked.items()),'selection outside successful markers')
    missing = set(keys)-files
    need(files<=keys.keys() and missing<=picked.keys(),'missing protected or extra object')
    need(saved is not None or not missing,'incomplete original inventory')
    need(action!='retire' or not missing or missing==picked.keys(),'partial retirement requires restore')
    if saved is not None:
        need(saved['copies'].keys()==picked.keys(),'wrong recovery roster')
    return missing


def inspect(name,dirs,tree,markers,picked,action,saved):
    fd = dirs[name][0]
    root = dirs[ANCHOR][0]
    keys = {n+'.vo':row[1] for n,row in markers.items()}
    files = {leaf for leaf in os.listdir(fd) if leaf.endswith('.vo')}
    missing = inventory(keys,files,picked,action,saved)
    # Keep atimes stable. Every non-object member and surviving object
    # must exactly match the archive and its validated compiler markers.
    st = guard.attrs(fd)
    if action=='restore' and saved is not None and tree[''].mtime!=st.st_mtime_ns:
        actual = {**tree,'':archive.Entry(tree[''].mode,st.st_mtime_ns,None)}
    else:
        actual = tree
    guard.examine(fd,actual,[],{},keys,dict.fromkeys(missing),'check',None,None)
    if name==C:
        return
    plan = parse(tree['source-plan.json'].data)['modules']
    rows,sigs = {},{}
    for leaf,key in sorted(picked.items()):
        n = leaf[:-3]
        if action in ('plan','retire'):
            source(plan[n]['path'],markers[n][2])
        need(guard.read_file(root,n+'.v')[0].data==tree[n+'.v'].data,'different audited source')
        prior = None if saved is None else saved['copies'][leaf]
        _,rows[leaf],sigs[leaf] = pair(fd,root,leaf,key,prior)
        need((sigs[leaf][1] is None)==(leaf in missing),'changed live inventory')
    row = dict(copies=rows,root_mtime=tree[''].mtime,root_atime=st.st_atime_ns if saved is None
               else saved['root_atime'],mode=tree[''].mode)
    need(type(row['root_atime']) is int and 0<=row['root_atime']<2**63
         and (saved is None or row==saved),'different recovery metadata')
    pending = sorted(files & picked.keys() if action=='retire' else missing)
    return row,sigs,pending


def preflight(dirs,pins,base,shared,action,saved):
    previous = anchor(dirs,pins)
    audited = previous[1]
    records,sigs,pending = {},{},{}
    for name in PREVIOUS:
        tree,result,review = archived(name,pins,base,shared)
        previous = lineage(name,tree,result,previous)
        if name==C:
            if shared is not None:
                inspect(name,dirs,tree,previous[1],{},'check',None)
                coverage(C,parse(tree['identity.json'].data),review,records)
        else:
            picked = eligible(name,tree,result,audited)
            prior = None if saved is None else saved[name]
            records[name],sigs[name],pending[name] = inspect(
                name,dirs,tree,previous[1],picked,action,prior)
        del tree,result
    return records,sigs,pending


def update(dirs,name,record,sigs,work,retiring):
    need(name in TRIALS and len(set(work))==len(work)
         and set(work)<=record['copies'].keys(),'unreviewed update')
    fd = dirs[name][0]
    if not work and os.fstat(fd).st_mtime_ns==record['root_mtime']:
        return
    try:
        for leaf in work:
            guard.linked(*dirs[name],name)
            guard.linked(*dirs[ANCHOR],ANCHOR)
            row = record['copies'][leaf]
            data,_,now = pair(fd,dirs[ANCHOR][0],leaf,row[0],row)
            need(sigs[leaf]==now,'replaced origin or copy')
            if retiring:
                with os.fdopen(os.open(leaf,guard.READ,dir_fd=fd),'rb') as stream:
                    fcntl.flock(stream,fcntl.LOCK_EX|fcntl.LOCK_NB)
                    need(snapshot(os.fstat(stream.fileno()))==now[1]==snapshot(os.stat(
                        leaf,dir_fd=fd,follow_symlinks=False)),'changed before retirement')
                    os.unlink(leaf,dir_fd=fd)
            else:
                need(now[1] is None,'unexpected restore target')
                guard.publish(fd,leaf,archive.Entry(row[1],row[2],data),row[2],row[4])
    finally:
        guard.linked(*dirs[name],name)
        os.utime(fd,ns=(record['root_atime'],record['root_mtime']))
        os.fsync(fd)


def describe(driver,records):
    return dict(schema=1,manifest_sha256=MANIFEST,driver_sha256=driver,base_sha256=archive.V4,
                anchor=ANCHOR,retained=C,uid=os.geteuid(),gid=os.getegid(),trials=records,
                counts={n:len(r['copies']) for n,r in records.items()},
                bytes={n:sum(v[3] for v in r['copies'].values()) for n,r in records.items()},**FLAGS)


def execute(action,checksum=None,apply=False,only=None):
    need(action in ('plan','retire','restore') and (only is None or only in TRIALS)
         and (not apply and only is None and checksum is None if action=='plan'
              else isinstance(checksum,str) and old.SHA256.fullmatch(checksum)),'invalid request')
    chosen = TRIALS if only is None else (only,)
    restoring = action=='restore'
    with ExitStack() as stack:
        parent = stack.enter_context(directory(old.DEFAULT_LOCK.parent))
        lock = stack.enter_context(os.fdopen(os.open(old.DEFAULT_LOCK.name,archive.READ,dir_fd=parent),'rb'))
        old.metadata(os.fstat(lock.fileno()))
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        native = stack.enter_context(directory(BASE))
        fcntl.flock(native,fcntl.LOCK_EX|fcntl.LOCK_NB)
        guard.quiet(HOLD)
        driver,pins = controls(restoring)
        dirs = guard.opened(stack,(ANCHOR,*TRIALS) if restoring else HOLD,native)
        need(all(not os.fstat(fd).st_mode&0o022 for pair in dirs.values() for fd in pair),
             'unsafe working permissions')
        stable(dirs,pins,restoring)
        saved = original = None
        if action!='plan':
            original = committed(FOLDER/'plan.json',checksum)
            saved = parse(original)['trials']
            need(saved.keys()==set(TRIALS) and encode(describe(driver,saved))+b'\n'==original,
                 'wrong plan, ownership or tool')
        shared = None
        if not restoring:
            from rocq_plan_delta import unpack
            shared = unpack(committed(EV/'agua-elf-request-rows-v1/plan.json',BASE_PLAN),
                            parse(committed(EV/'agua-output-report-v1/delta.json',DELTA)))[0]
        _,base = archive.read_base(committed(old.BASE_ARCHIVE,archive.V4))
        records,sigs,pending = preflight(dirs,pins,base,shared,action,saved)
        stable(dirs,pins,restoring)
        plan = describe(driver,records)
        if action=='plan':
            need(not any(pending.values()),'incomplete trial')
            return plan
        need(encode(plan)+b'\n'==original,'changed plan')
        attrs = [records[n]['copies'][leaf] for n in chosen for leaf in pending[n]]
        probes = {r[1]:r[2] for r in attrs}
        repair = [n for n in chosen if os.fstat(dirs[n][0]).st_mtime_ns!=records[n]['root_mtime']]
        if apply:
            if restoring:
                fs = os.fstatvfs(native)
                blocks = sum((r[3]+fs.f_frsize-1)//fs.f_frsize for r in attrs)
                need(blocks+64<fs.f_bavail and len(attrs)+16<fs.f_favail,'insufficient recovery space')
            else:
                for mode,stamp in probes.items():
                    guard.probe_link(native,mode,stamp)
            for n in chosen:
                stable(dirs,pins,restoring)
                update(dirs,n,records[n],sigs[n],pending[n],not restoring)
            rows,_,left = preflight(dirs,pins,base,shared,'check' if restoring else 'retire',saved)
            stable(dirs,pins,restoring)
            need(rows==records and not any(left[n] for n in chosen)
                 and all(left[n]==pending[n] for n in TRIALS if n not in chosen),'postflight')
        return dict(action=action,only=only,applied=apply,plan_sha256=checksum,
                    changes={n:len(pending[n]) for n in chosen},repair_directories=repair,
                    bytes=sum(r[3] for r in attrs),**FLAGS)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('action',choices=('plan','retire','restore'))
    parser.add_argument('--sha256')
    parser.add_argument('--only',choices=TRIALS)
    parser.add_argument('--apply',action='store_true')
    args = parser.parse_args()
    sys.stdout.buffer.write(encode(execute(args.action,args.sha256,args.apply,args.only))+b'\n')
