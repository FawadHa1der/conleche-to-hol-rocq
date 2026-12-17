"""Lossless recovery of compiler reuse markers and summaries after staged-source retirement.

Only the four frozen historical trial sets are eligible. Run with all proof,
archive, reuse and inspection jobs idle. Preserve Git HEAD publications.
Restore these metadata first, before staged sources and object recovery.
"""
import argparse
from contextlib import ExitStack
import fcntl
import gzip
import os
import errno
import re
import secrets
from pathlib import Path
import stat
import sys
from typing import NamedTuple

import rocq_diagnostic_archive as archive
import rocq_refused_copies as published
import rocq_staged_sources as staged
import rocq_startup_copies as copies
from linux_job import DEFAULT_LOCK
from rocq_diagnostic_archive import digest, directory, encode, need, parse, component

BASE = published.BASE
EVIDENCE = published.EVIDENCE
REPO = published.REPO
FLAGS = archive.FLAGS
READ = archive.READ | os.O_NOATIME
SUMMARY = ('result.json', 'coqdep.json', 'dependency-adjacency.json')
TOOLS = {
    'rocq_staged_sources': 'fc4379da8189ba3f8c3efe7d8217ef340452bdceef2bb40cedeff16c4eafac3d',
    'rocq_refused_copies': 'e5925afba304c0565ec837752d14f4625a09fb22776c96c76eeb15975068abe9',
    'rocq_diagnostic_archive': '47264c3bc2b378be7a8ca8e1d754ea4d45661799348c1770f7d44e1df2cd21f4',
    'rocq_startup_copies': 'e1c8060b11691c7d4db3803a2ec12c0269fce1370fbbaa134c6bf612d840c677',
    'restore_rocq_origins': 'e75ad8f659875fa91adfa94b88100e9ceabe007b6973eb7eb52bb54a7271c4ec',
    'rocq_timeout': 'fe3e9cbbab2c321d073380152ff576bbf3da77660c4826b4c6a66d246182875c',
    'hol_log_cold': '78debf0d35ba4ed866f75c11ede782ccc117fa0a270a1b01c30bebdf5ce014b1',
    'linux_job': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
}


class Pins(NamedTuple):
    count: int
    plan: str
    retired: str
    checked: str
    indexes: str
    launches: str


EMPTY = digest(encode({}))
PINS = {
    1: Pins(45,
        'f166955996697b86b344080d99886acd02a54440f91f13200c5cb7095680833e',
        '07224465b700f64a339353d3d9259027054db25811eea0d02c7d5d435db3b8d4',
        'b831891c8f27c2da259283b9ec4615febabcfadfbfcd15e31603abab495d4647',
        '245c011bd2d8f6f61cbf7c59410bcc8769b55e3211a0cf41ae9e84eadf0784bf',
        '64faf613f9b3549cea87cb173256fa6a34f0ab9e7da33446a7d635d9657fdfee'),
    2: Pins(27,
        '98cdc6ab22a076fdd892b69ebf5d1aec59ba8da50dd239f4500730b0dcc965c5',
        '33c0eba50a7e28ade0bcc1efe1ece8b0066a72598901c88c34bf75b66364714e',
        'e08151b442a09b414547d77dc207969b63ed759eebee2ffe427dbb741a26c208',
        '2cf33fd8236f4fbd4b19cb85b1de6ee4f0f490171b2afb16492419f348ac9cea', EMPTY),
    3: Pins(32,
        '0fc85c61cf35f78fde539f25a1b611d2ffa939b75ce2ed15f3f7f32e1d27f024',
        '21c592b164ecc65f85013ecb1575001659e5cdb481ed0797ba18f90ad39d52af',
        'adc58b7550025e67013e433c91c498ba687d4384d86c2acfee74ebb921d01b01',
        '5533516d3e1f5b6ee380b4551938f2cbce25d09b2f92007810937d8ee54ae54d',
        '718cc3a8d6be2af7f7f2f5f816e112153b3784db68419351d2f02fb0984c10c0'),
    4: Pins(21,
        '32eb9b37acf42abebfe38cb8936bb3201b3c49f41a79d6c0ad83e8e5c20489f8',
        '84c4c5decdc777236f7214bff9010d76a5a28bad5fce86c8e3e6f825cf1a4426',
        '16177c5b379194c6ad6b6ec9a6171e97af072e70f1a7053e5198c05cb11561fb',
        'fc6d5e3ad4a43dbedbd40c5e037120981ef7138e1c8197b4e9ad2beb9ddbc1ab', EMPTY),
}


def plan_path(generation):
    return EVIDENCE/f'rocq-reuse-review-v{generation}/plan.json'


def tool_checks():
    for name,h in TOOLS.items():
        published.committed(EVIDENCE.parent/(name+'.py'), h)
    own = Path(__file__).absolute()
    need(own == REPO/EVIDENCE.parent/'rocq_reuse_review.py', 'unexpected driver path')
    with directory(own.parent) as fd:
        sha=digest(copies.single_file(fd,own.name))
    return digest(published.committed(own.relative_to(REPO),sha))


def object_indexes(generation, trials):
    if generation in (1, 2):
        names = (['agua-effects-copies-v1', 'agua-effects-copies-v2',
                  'agua-pin-copies-v1', 'agua-rows-copies-v1',
                  *(f'agua-worker-copies-v{i}' for i in range(1,6))]
                 if generation == 1 else ['agua-branch-copies-v1', 'agua-startup-copies-v1'])
        pins = {}
        for name in names:
            p = name+'/index.json.gz'
            with directory(REPO/EVIDENCE/name) as fd:
                pins[p] = digest(copies.single_file(fd,'index.json.gz'))
    else:
        path = EVIDENCE/f'rocq-staged-sources-v{generation}/manifest.json'
        pins = parse(published.committed(path, staged.NEW_MANIFESTS[generation]))['prior']
    need(digest(encode(pins)) == PINS[generation].indexes, 'changed object recovery catalogs')
    output = {}
    for rel,key in pins.items():
        data = published.committed(EVIDENCE/rel,key)
        doc = parse(gzip.decompress(data) if rel.endswith('.gz') else data)
        rows = doc.get('copies',doc)
        for n in trials.keys() & rows.keys():
            need(n not in output, 'ambiguous object recovery')
            output[n] = {p:v[0] for p,v in rows[n].items()}
    need(output.keys() == trials.keys(), 'incomplete object recovery index')
    return output


def roster(generation):
    pins = PINS[generation]
    folder = EVIDENCE/f'rocq-staged-sources-v{generation}'
    plan = parse(published.committed(folder/'plan.json',pins.plan))
    archives,trials = plan['archives'],plan['trials']
    specs = {}
    if generation in (1,2):
        original = staged.roster() if generation == 1 else staged.roster_v2()
    else:
        _,original,specs = staged.recent(generation)
    need(plan['schema'] == generation and archives == original and archives.keys() == trials.keys()
         and len(trials)==pins.count and plan['base']==(None if generation==4 else archive.V4)
         and all(plan[k] is False for k in FLAGS), 'changed historical selection')
    for n in trials:
        need(copies.RETRY_NAME.fullmatch(n) and 'audit' not in n
             and n not in staged.PROTECTED | staged.OTHER_PROTECTED, 'protected or malformed trial')
    for key,applied in ((pins.retired,True),(pins.checked,False)):
        record = parse(published.committed(folder/('retired.json' if applied else 'checked.json'),key))
        expected = dict(action='retire',applied=applied,only=None,root_mtime_repairs=[],
                        bytes=sum(v['bytes'] for v in trials.values()) if applied else 0,
                        changes={n:v['count'] if applied else 0 for n,v in trials.items()},
                        plan_sha256=pins.plan,**FLAGS)
        need(encode(record)==encode(expected), 'incomplete staged-source retirement')
    objects = object_indexes(generation,trials)
    return {n:(archives[n],trials[n],specs.get(n),objects[n]) for n in trials}


# Preserve every reviewed start/exit pair, including two historical incidental
# matches (v10 paths formerly matched v1). New paths use component equality.
HISTORICAL = {
    1: frozenset((
        'agua-worker-call-audit-v1',
        'agua-worker-copy-loop-v1',
        'agua-worker-copy-loop-v2',
        'agua-worker-copy-loop-v3',
        'agua-worker-copy-loop-v5',
        'agua-worker-copy-loop-v6',
        'agua-worker-copy-loop-v7',
        'agua-worker-copy-prep-v2',
        'agua-worker-copy-prep-v3',
        'agua-worker-joint-params-v1',
        'agua-worker-joint-params-v10',
        'agua-worker-joint-params-v11',
        'agua-worker-joint-params-v12',
        'agua-worker-joint-params-v2',
        'agua-worker-joint-params-v3',
        'agua-worker-joint-params-v4',
        'agua-worker-joint-params-v5',
        'agua-worker-joint-params-v6',
        'agua-worker-joint-params-v7',
        'agua-worker-joint-params-v8',
        'agua-worker-joint-params-v9',
        'agua-worker-reader-joined-v1',
        'x64-rom-copy-loop-v1',
        'x64-rom-copy-loop-v10',
        'x64-rom-copy-loop-v2',
        'x64-rom-copy-loop-v3',
        'x64-rom-copy-loop-v4',
        'x64-rom-copy-loop-v5',
        'x64-rom-copy-loop-v6',
        'x64-rom-copy-loop-v7',
        'x64-rom-copy-loop-v8',
        'x64-rom-copy-prep-v1',
        'x64-rom-copy-prep-v2',
        'x64-rom-copy-prep-v3',
        'x64-rom-reader-v1',
        'x64-rom-reader-v2',
        'x64-rom-reader-v3',
        'x64-rom-reader-v4',
    )),
    2: frozenset((
    )),
    3: frozenset((
        'agua-worker-copy-loop-v3',
        'agua-worker-copy-loop-v4',
        'agua-worker-copy-prep-v2',
        'agua-worker-list-stores-v1',
        'agua-worker-list-stores-v2',
        'agua-worker-nstr-entry-v1',
        'agua-worker-nstr-entry-v2',
        'agua-worker-nstr-entry-v3',
        'agua-worker-nstr-entry-v4',
        'agua-worker-nstr-entry-v5',
        'agua-worker-reader-audit-v1',
        'agua-worker-reader-joined-v1',
        'x64-rom-copy-loop-v1',
        'x64-rom-copy-loop-v4',
        'x64-rom-copy-loop-v5',
        'x64-rom-copy-loop-v8',
        'x64-rom-copy-loop-v9',
        'x64-rom-copy-prep-v3',
        'x64-rom-eq-return-v1',
        'x64-rom-eq-return-v2',
        'x64-rom-eq-return-v3',
        'x64-rom-reader-v4',
    )),
    4: frozenset((
    )),
}


def mentions(args,names):
    # Path components in positionals, --option=value, quoted shell strings,
    # lists of paths and module arguments. Never confuse v1 with v10.
    return any(n in names for arg in args for n in re.split(r'[^a-zA-Z0-9_.-]+',os.fsdecode(arg)))


def terminal(start,raw,end):
    wait=end.get('wait_status')
    return (start.get('kind')=='linux-driver-start' and end.get('kind')=='linux-driver-waitpid'
            and end.get('launch_sha256')==digest(raw)
            and all(type(start.get(k)) is int and start[k]>0 and end.get(k)==start[k]
                    for k in ('driver_pid','monitor_pid'))
            and type(wait) is int and 0<=wait<=65535
            and ((os.WIFEXITED(wait) and wait%256==0 and end['exit_code']==os.WEXITSTATUS(wait)
                  and end['signal'] is None)
                 or (wait<256 and os.WIFSIGNALED(wait) and end['signal']==os.WTERMSIG(wait)
                     and end['exit_code'] is None)))


def launch_inventory(generation,names,restoring=False):
    # A missing terminal record is unsafe even between commands. Additional
    # closed consumers stop a new retirement but cannot prevent recovery.
    historical=HISTORICAL[generation]
    records={}
    for p in sorted((REPO/EVIDENCE).glob('*/driver-start.json')):
        with directory(p.parent) as fd:
            raw=copies.single_file(fd,p.name,1<<20)
            start=parse(raw)
            args=start['argv']
            need(type(args) is list and args and all(type(t) is str for t in args),'malformed argv')
            relevant=mentions(args,names)
            focus=any(Path(t).name=='rocq_focus.py' for t in args)
            need(restoring or not (relevant and focus),'focused check needs these objects or result')
            exit_raw=copies.single_file(fd,'driver-exit.json',1<<20)
            need(terminal(start,raw,parse(exit_raw)), 'unmatched terminal record')
            name=p.parent.name
            if name in historical:
                records[name]=[digest(raw),digest(exit_raw)]
            else:
                need(restoring or not relevant,'new or missing direct consumer')
    need(records.keys()==historical and digest(encode(records))==PINS[generation].launches,
         'new or missing direct consumer')
    for name,(start,end) in records.items():
        published.committed(EVIDENCE/name/'driver-start.json',start)
        published.committed(EVIDENCE/name/'driver-exit.json',end)


def active(argv):
    if not argv:
        return False
    cmd=argv[0].rsplit(b'/',1)[-1]
    if cmd in (b'coqc',b'coqdep',b'coqchk',b'rocq',b'rocqchk',b'rocqc',
               b'ocamlrun',b'ocamlc',b'ocamlopt',b'ocamlobjinfo'):
        return True
    drivers=(b'rocq_',b'hol_',b'diagnose_hol_',b'linux_job',b'replay_hol_',
             b'restore_rocq_origins',b'focus',b'driver_exit')
    return any(s.rsplit(b'/',1)[-1].startswith(drivers) and
               (s.endswith(b'.py') or (j and argv[j-1]==b'-m')) and not any(x in s for x in (b' ',b'\n'))
               for j,s in enumerate(argv))


def paths(proc):
    # Some cloud sandbox processes expose cmdline but deny these links.
    # Only EACCES on the supplemental cwd/fd probes can be ignored.
    entries=[proc/'cwd']
    try:
        entries.extend((proc/'fd').iterdir())
    except PermissionError as exc:
        if exc.errno!=errno.EACCES:
            raise
    for p in entries:
        try:
            yield os.readlink(p)
        except PermissionError as exc:
            if exc.errno!=errno.EACCES:
                raise
        except (FileNotFoundError,ProcessLookupError):
            continue


def quiet(names,procroot=Path('/proc')):
    for proc in procroot.glob('[0-9]*'):
        if proc.name==str(os.getpid()):
            continue
        try:
            command=(proc/'cmdline').read_bytes()
            if not command:
                continue
            argv=[a for a in command.split(b'\0') if a]
            need(not active(argv) and not mentions(argv,names), 'proof driver or historical reader active')
            if proc.stat().st_uid==os.geteuid():
                need(not mentions(paths(proc),names), 'open historical path')
        except (FileNotFoundError,ProcessLookupError):
            continue


def select(name,tree,trial,spec,retired):
    # Includes the full retry validator, or the explicit interrupted variant.
    staged_files = staged.sources(name,tree,spec)
    result = parse(tree['result.json'].data)
    historical = 'source_times' in trial
    if historical:
        need(spec is not None and 'times' in spec and staged_files.keys()==trial['source_times'].keys(),
             'unbound historical source times')
        for leaf,record in staged_files.items():
            record[2] = trial['source_times'][leaf]
    need(digest(encode(staged_files))==trial['selection_sha256'] and len(staged_files)==trial['count']
         and sum(d[-1] for d in staged_files.values())==trial['bytes']
         and set(staged_files)=={n+'.v' for n in result['reused_modules']}, 'staged roster mismatch')
    selected = set(SUMMARY)
    objects = {}
    for n in result['compiled_modules']+result['reused_modules']:
        p = 'compiled/'+n+'.json'
        marker = parse(tree[p].data)
        objects[n+'.vo'] = marker['object_sha256']
        if n+'.v' in staged_files:
            need(marker['kind']=='reused_successful_linux_compile' and marker['module']==n
                 and marker['original_compile_receipt']['receipt'].split('/evidence/')[0]!=str(BASE/name),
                 'not an external successful reuse')
            selected.add(p)
    need(len(selected)==len(staged_files)+3 and all(
         n[:-1] in staged_files and objects[n]==key for n,key in retired.items()),'object index mismatch')
    protected = set()
    for ref in result['commands']:
        local = str(Path(ref['receipt']).relative_to(BASE/name))
        receipt = parse(tree[local].data)
        need(receipt['cwd']==str(BASE/name),'foreign command')
        protected.update((*receipt['inputs'],*receipt['expected_outputs'],*receipt.get('outputs',{})))
    need(not protected.intersection(str(BASE/name/k) for k in selected | retired.keys()),
         'command input or output selected')
    return sorted(selected),staged_files,objects



def attrs(fd):
    st=os.fstat(fd)
    need(st.st_uid==os.geteuid() and st.st_gid==os.getegid() and not os.listxattr(fd)
         and not st.st_mode & 0o7000,'unexpected ownership, permissions, ACL or xattr')
    return st


def linked(root,compiled,name):
    with directory(BASE/name) as expected:
        need(os.path.samestat(os.fstat(root),os.fstat(expected)),'moved build')
        need(os.path.samestat(os.fstat(compiled),os.stat('compiled',dir_fd=expected,
             follow_symlinks=False)),'moved marker directory')


def read_file(fd,leaf):
    with os.fdopen(os.open(component(leaf),READ,dir_fd=fd),'rb') as stream:
        st=attrs(stream.fileno())
        copies.metadata(st)
        need(st.st_size<=archive.MAX_FILE,'oversized entry')
        data=stream.read(st.st_size+1)
        need(len(data)==st.st_size and archive.snapshot(st)==archive.snapshot(os.fstat(stream.fileno())),
             'file changed during read')
    return archive.Entry(stat.S_IMODE(st.st_mode),st.st_mtime_ns,data),st


def examine(root,tree,selected,staged_files,objects,retired,action,saved,spec):
    """Compare all surviving evidence and reconstruct only prior authorized gaps in memory."""
    actual,live,access,alloc = {},set(),{},{}
    chosen=set(selected)
    def walk(parent,prefix):
        before=attrs(parent)
        actual[prefix]=archive.Entry(stat.S_IMODE(before.st_mode),before.st_mtime_ns,None)
        if prefix in ('','compiled'):
            access[prefix]=before.st_atime_ns
        for leaf in os.listdir(parent):
            component(leaf)
            key=prefix+'/'+leaf if prefix else leaf
            st=os.stat(leaf,dir_fd=parent,follow_symlinks=False)
            if stat.S_ISDIR(st.st_mode):
                need(key in tree and tree[key].data is None,'unexpected subdirectory')
                child=os.open(leaf,READ|os.O_DIRECTORY,dir_fd=parent)
                try:
                    need(archive.snapshot(st)==archive.snapshot(os.fstat(child)),'directory changed')
                    walk(child,key)
                finally:
                    os.close(child)
                continue
            copies.metadata(st)
            is_object=not prefix and leaf.endswith('.vo')
            need((is_object and leaf in objects and leaf not in retired)
                 or (key in tree and key not in staged_files),'unexpected or rehydrated file: '+key)
            entry,current=read_file(parent,leaf)
            need(archive.snapshot(st)==archive.snapshot(current),'replaced entry')
            if is_object:
                need(digest(entry.data)==objects[leaf],'retained object changed')
                live.add(leaf)
            else:
                need(entry.data==tree[key].data and entry.mode==tree[key].mode,
                     'retained evidence changed: '+key)
                actual[key]=entry
                if key in chosen:
                    access[key]=current.st_atime_ns
                    alloc[key]=current.st_blocks*512
        need(archive.snapshot(before)==archive.snapshot(os.fstat(parent)), 'directory changed during scan')
    walk(root,'')
    need(live==objects.keys()-retired.keys(),'unexpected surviving objects')
    missing=chosen-actual.keys()
    need(saved is not None or not missing,'incomplete original metadata')
    need(action!='retire' or not missing or missing==chosen,'partial change requires restore')
    path_order=['','compiled',*selected]
    if saved is not None:
        for key in ('atime','mtime'):
            need(type(saved[key]) is list and len(saved[key])==len(path_order)
                 and all(type(v) is int and 0<=v<2**63 for v in saved[key]),'wrong saved times')
        prior=dict(zip(path_order,saved['mtime'],strict=True))
        access=dict(zip(path_order,saved['atime'],strict=True))
    for leaf,row in staged_files.items():
        actual[leaf]=archive.Entry(row[1],row[2],tree[leaf].data)
    for key in missing:
        actual[key]=archive.Entry(tree[key].mode,prior[key],tree[key].data)
    repairs=[]
    if action=='restore':
        for key in ('','compiled'):
            if actual[key].mtime!=prior[key]:
                repairs.append(key)
                actual[key]=archive.Entry(actual[key].mode,prior[key],None)
    if spec is not None and 'times' in spec:
        copies.history_times(tree,actual,'check',spec['times'])
    else:
        need(tree==actual,'changed evidence, timestamps or directory membership')
    record=dict(count=len(chosen), bytes=sum(len(tree[key].data) for key in selected),
                allocation=sum(alloc.values()) if saved is None else saved['allocation'],
                atime=[access[k] for k in path_order],mtime=[actual[k].mtime for k in path_order],
                selection_sha256=digest(encode({k:[digest(tree[k].data),tree[k].mode,
                             len(tree[k].data)] for k in selected})))
    need(saved is None or encode(record)==encode(saved),'saved trial differs from pinned selection')
    return record,missing,repairs


def load(name,base,roster_entry):
    pin,trial,spec,retired=roster_entry
    if base is None:
        root,tree=archive.read_base(published.committed(EVIDENCE/name/'build.tar.gz',pin))
    else:
        key=published.committed(EVIDENCE/name/'build.retry.xz',pin)
        root,tree=archive.decode(base,archive.V4,key)
    need(root==name,'archive root mismatch')
    selected,staged_files,objects=select(name,tree,trial,spec,retired)
    return tree,selected,staged_files,objects,retired,spec


def inspect(name,root,compiled,base,entry,action,saved):
    linked(root,compiled,name)
    trial=load(name,base,entry)
    record,missing,repairs=examine(root,*trial[:-1],action,saved,trial[-1])
    linked(root,compiled,name)
    pending=sorted(set(trial[1])-missing if action=='retire' else missing if action=='restore' else ())
    return record,trial,pending,repairs


def publish(parent,leaf,entry,mtime,atime):
    """Read back and fsync an unnamed inode. Link only if the target is absent."""
    component(leaf)
    fd=os.open('.',os.O_RDWR|os.O_TMPFILE,0o600,dir_fd=parent)
    with os.fdopen(fd,'w+b') as stream:
        need(stream.write(entry.data)==len(entry.data),'short restore')
        stream.seek(0)
        need(stream.read(len(entry.data)+1)==entry.data,'restore readback failed')
        os.fchmod(fd,entry.mode)
        os.utime(fd,ns=(atime,mtime))
        os.fsync(fd)
        st=attrs(fd)
        need(st.st_nlink==0 and st.st_size==len(entry.data) and stat.S_IMODE(st.st_mode)==entry.mode
             and st.st_mtime_ns==mtime and st.st_atime_ns==atime,'recovery metadata mismatch')
        os.link('/proc/self/fd/'+str(fd),leaf,dst_dir_fd=parent,follow_symlinks=True)
        return os.fstat(fd)


def probe_link(native,mode,stamp):
    # Exercise the complete publication path on the same filesystem before
    # any retirement. Never touch a pre-existing or concurrently replaced leaf.
    fd=os.open('recovery',READ|os.O_DIRECTORY,dir_fd=native)
    try:
        dst=attrs(fd)
        need(dst.st_dev==os.fstat(native).st_dev and not dst.st_mode & 0o022,
             'missing private recovery staging directory on native filesystem')
        leaf='.reuse-review-'+secrets.token_hex(16)
        expected=archive.Entry(mode,stamp,b'recovery link probe')
        written=publish(fd,leaf,expected,stamp,stamp)
        os.fsync(fd)
        actual,current=read_file(fd,leaf)
        need(actual==expected and current.st_atime_ns==stamp
             and archive.snapshot(current)==archive.snapshot(written)
             and archive.snapshot(current)==archive.snapshot(os.stat(leaf,dir_fd=fd,follow_symlinks=False)),
             'link probe changed')
        os.unlink(leaf,dir_fd=fd)
        os.fsync(fd)
    finally:
        os.close(fd)


def change(name,root,compiled,trial,pending,record,action):
    tree,selected,staged_files,objects,retired,spec=trial
    positions={key:i for i,key in enumerate(['','compiled',*selected])}
    try:
        for key in pending:
            linked(root,compiled,name)
            location,_,leaf=key.rpartition('/')
            need(location in ('','compiled') and key in positions and key not in ('','compiled'),
                 'nonlocal metadata path')
            fd=compiled if location else root
            i=positions[key]
            entry=tree[key]
            if action=='retire':
                current,sig=read_file(fd,leaf)
                need(current.data==entry.data and current.mode==entry.mode and current.mtime==record['mtime'][i]
                     and archive.snapshot(sig)==archive.snapshot(os.stat(leaf,dir_fd=fd,follow_symlinks=False)),
                     'changed before retirement')
                os.unlink(leaf,dir_fd=fd)
            else:
                publish(fd,leaf,entry,record['mtime'][i],record['atime'][i])
    finally:
        linked(root,compiled,name)
        for slot,fd in ((1,compiled),(0,root)):
            os.utime(fd,ns=(record['atime'][slot],record['mtime'][slot]))
            os.fsync(fd)
    _,missing,_=examine(root,tree,selected,staged_files,objects,retired,'check',record,spec)
    need(missing==(set(selected) if action=='retire' else set()), 'incomplete update')
    linked(root,compiled,name)


def opened(stack,names,native):
    fds={}
    signatures=set()
    device=os.fstat(native).st_dev
    for n in names:
        root=os.open(component(n),READ|os.O_DIRECTORY,dir_fd=native)
        stack.callback(os.close,root)
        compiled=os.open('compiled',READ|os.O_DIRECTORY,dir_fd=root)
        stack.callback(os.close,compiled)
        for fd in (root,compiled):
            st=attrs(fd)
            need(st.st_dev==device and st.st_ino not in signatures, 'aliased directory or different filesystem')
            signatures.add(st.st_ino)
        linked(root,compiled,n)
        fds[n]=(root,compiled)
    return fds


def execute(action,generation,checksum=None,apply=False,only=None):
    need(type(generation) is int and generation in PINS and action in ('plan','retire','restore')
         and (not (apply or only is not None or checksum is not None) if action=='plan' else
              isinstance(checksum,str) and copies.SHA256.fullmatch(checksum)), 'invalid request')
    with ExitStack() as stack:
        p=stack.enter_context(directory(DEFAULT_LOCK.parent))
        lock=stack.enter_context(os.fdopen(os.open(DEFAULT_LOCK.name,archive.READ,dir_fd=p),'rb'))
        copies.metadata(os.fstat(lock.fileno()))
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        native=stack.enter_context(directory(BASE))
        fcntl.flock(native,fcntl.LOCK_EX|fcntl.LOCK_NB)
        quiet([])
        driver=tool_checks()
        roster_entries=roster(generation)
        need(only is None or only in roster_entries,'unreviewed build')
        names=[only] if only is not None else sorted(roster_entries)
        quiet(names)
        launch_inventory(generation,roster_entries,action=='restore')
        original=None if action=='plan' else published.committed(plan_path(generation),checksum)
        rows={} if original is None else parse(original)['trials']
        need(original is None or rows.keys()==roster_entries.keys(),'trial roster mismatch')
        base=None
        if generation!=4:
            _,base=archive.read_base(published.committed(staged.BASE_ARCHIVE,archive.V4))
        fds=opened(stack,names,native)
        space=os.fstatvfs(native)
        allocated=logical=needed=total=0
        work,probes={},{}
        for n in names:
            record,trial,pending,repairs=inspect(n,*fds[n],base,roster_entries[n],action,rows.get(n))
            rows[n]=record
            work[n]=(len(pending),digest(encode(pending)),repairs)
            for key in pending:
                item=trial[0][key]
                logical+=len(item.data)
                needed+=(len(item.data)+space.f_frsize-1)//space.f_frsize
                total+=1
                probes.setdefault(item.mode,item.mtime)
            allocated+=record['allocation']
            del trial,record,pending
        plan=dict(schema=1,generation=generation,driver_sha256=driver,pins=PINS[generation]._asdict(),
                  uid=os.geteuid(),gid=os.getegid(),trials=rows,**FLAGS)
        if action=='plan':
            return plan
        need(encode(plan)+b'\n'==original, 'plan differs from reviewed metadata')
        if apply:
            quiet(names)
            launch_inventory(generation,roster_entries,action=='restore')
            if action=='restore':
                need(needed+64<space.f_bavail and total+16<space.f_favail,'insufficient space for recovery')
            else:
                for mode,stamp in probes.items():
                    probe_link(native,mode,stamp)
            for n in names:
                if not (work[n][0] or work[n][2]):
                    continue
                record,trial,pending,repairs=inspect(n,*fds[n],base,roster_entries[n],action,rows[n])
                need(work[n]==(len(pending),digest(encode(pending)),repairs),'changed before update')
                quiet(names)
                change(n,*fds[n],trial,pending,record,action)
                del trial,record,pending
        return dict(action=action,applied=apply,generation=generation,only=only,plan_sha256=checksum,
                    count=total,bytes=logical,original_allocation=allocated,
                    changes={n:v[0] for n,v in work.items()},
                    repair_directories={n:v[2] for n,v in work.items() if v[2]},**FLAGS)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=('plan','retire','restore'))
    parser.add_argument('--generation',type=int,required=True,choices=tuple(PINS))
    parser.add_argument('--sha256')
    parser.add_argument('--only')
    parser.add_argument('--apply',action='store_true')
    args=parser.parse_args()
    report=execute(args.action,args.generation,args.sha256,args.apply,args.only)
    sys.stdout.buffer.write(encode(report)+b'\n')
