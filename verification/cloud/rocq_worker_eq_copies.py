"""Retire and restore exact worker-call duplicates from three failed diagnostics only.

Use only when none of the targets is a current compiler origin. Pause all
proof jobs, storage operations and historical readers. The successful ROM
selection and all original compiler inputs and outputs remain untouched.
"""
import argparse
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
import sys

import rocq_worker_guard_copies as guard
import rocq_startup_copies as copies
import rocq_diagnostic_archive as retry
from rocq_diagnostic_archive import digest, directory, encode, need, parse

EQ1, EQ2, EQ3 = (f'x64-rom-eq-return-v{i}' for i in (1,2,3))
STORES = 'agua-worker-list-stores-v1'
ENTRY = 'agua-worker-nstr-entry-v5'
TARGETS = (EQ1, EQ2, STORES)
PARENTS = {EQ1:(ENTRY,), EQ2:(EQ1,), EQ3:(EQ2,), STORES:(ENTRY,guard.AUDIT)}
# Count only unprotected exact matches. The remaining imports must stay live.
COUNTS = {EQ1:1554, EQ2:1612, STORES:5952}
FOLDER = guard.EVIDENCE / 'agua-worker-eq-copies-v1'
MANIFEST = FOLDER/'manifest.json'
PLAN = FOLDER/'plan.json'
MANIFEST_SHA = '6275f7e7d560df64f2ec44b7743f80cbe57771b1120e1ceff904b8d01b1b4a61'


def review():
    manifest = parse(guard.committed(MANIFEST,MANIFEST_SHA))
    pins,targets = manifest['pins'],manifest['superseded']
    need(manifest['schema'] == 3 and manifest['audit'] == guard.AUDIT
         and manifest['current'] == EQ3 and targets.keys() == set(TARGETS)
         and pins.keys() == set(TARGETS) | {EQ3,ENTRY}
         and all(manifest[k] is False for k in guard.FLAGS)
         and guard.PROTECTED.isdisjoint(targets)
         and not set(guard.SERIES).intersection(targets), 'wrong or protected build')
    for name,fields in pins.items():
        key = 'comparison.json' if name == STORES else 'retry-plan.json'
        need(fields.keys() == guard.SIDECARS | {key}, 'wrong sidecars')
    raw = guard.committed(guard.EVIDENCE.parent/'rocq_worker_guard_copies.py',manifest['guard_sha256'])
    need(raw == Path(guard.__file__).read_bytes(), 'different worker guard')
    return manifest


def record(name,manifest,base):
    # ENTRY is a read-only predecessor, never included in the target roster.
    tree,result = guard.archived(name,dict(manifest,current=ENTRY) if name == ENTRY else manifest,base)
    key,prefix = ('comparison.json','matched_') if name == STORES else ('retry-plan.json','')
    meta = parse(guard.committed(guard.EVIDENCE/name/key,manifest['pins'][name][key]))
    need(meta['source_hashes'] == len(parse(tree['source-pins.json'].data))
         and meta[prefix+'plan_sha256'] == digest(tree['source-plan.json'].data)
         and meta[prefix+'pins_sha256'] == digest(tree['source-pins.json'].data)
         and all(meta[k] is False for k in guard.FLAGS), 'changed source plan')
    if name in TARGETS:
        need(result['status'] == 'failed' and len(result['failed_modules']) == 1
             and result['blocked_modules'], 'expected closed failure')
    else:
        need(name in (ENTRY,EQ3) and result['status'] == 'compiled_diagnostic_not_kernel_checked'
             and not result['failed_modules'] and not result['blocked_modules'], 'incomplete retained trial')
    return tree,result


def validate_parents(name,tree,result,parents,audited):
    identity = parse(tree['identity.json'].data)
    need([o['path'] for o in identity['origins']] == [str(guard.BASE/n) for n in PARENTS[name]],
         'wrong parent roster')
    for origin in identity['origins']:
        parent = Path(origin['path']).name
        if parent != guard.AUDIT:
            need(origin['identity_sha256'] == digest(parents[parent]['identity.json'].data),
                 'wrong parent identity')
    for m in result['reused_modules']:
        path = 'compiled/'+m+'.json'
        row = parse(tree[path].data)
        # retry.validate has already joined the marker and receipt references
        # with the trial's immutable origin_metadata_and_artifact_hashes.
        parent = Path(row['origin_marker']['path']).parents[1].name
        if parent == guard.AUDIT:
            need(audited.get(m+'.vo') == (row['object_sha256'],row['source_sha256']),
                 'different direct audit import')
            continue
        raw = parents[parent][path].data
        old = parse(raw)
        ref = old.get('original_compile_receipt') or {k:old[k] for k in ('receipt','receipt_sha256')}
        need(row['origin_marker']['sha256'] == digest(raw)
             and row['original_compile_receipt'] == ref
             and all(row[k] == old[k] for k in ('object_sha256','source_sha256','dependencies')),
             'wrong copied marker: '+m)


def eligible(name,tree,audited):
    need(name in TARGETS, 'protected trial')
    # The full archive validator checks outputs == expected_outputs for
    # successes and requires failures to have no outputs. The existing
    # selector additionally rejects nonlocal .vo paths in every request.
    available = copies.select(name,tree,batch='main-closed',reviewed=TARGETS)
    rows = {leaf:key for leaf,key in available.items()
            if audited.get(leaf) == (key,digest(tree[leaf[:-1]].data))}
    need(len(rows) == COUNTS[name], 'different reviewed selection')
    return rows


def inspect(name,fd,tree,anchor,audited,saved,action):
    candidates = eligible(name,tree,audited)
    actual,objects = retry.scan_fd(fd,objects=True)
    guard.matches(tree,actual,action)
    if saved is not None:
        guard.check_rows(saved,candidates)
    retry.validate(name,actual,{**candidates,**objects} if saved is not None else objects)
    rows,pending = {},[]
    for leaf,key in sorted(candidates.items()):
        need(digest(guard.single_file(anchor,leaf[:-1])) == audited[leaf][1], 'audit source differs')
        _,rows[leaf],sig = guard.compare(fd,anchor,leaf,key,None if saved is None else saved[leaf])
        need((sig is not None) == (leaf in objects), 'working inventory changed')
        if (action == 'retire' and sig is not None) or (action in ('restore','check') and sig is None):
            pending.append(leaf)
    return rows,pending,tree[''].mtime


def preflight(dirs,anchor,audited,manifest,base,saved,action):
    # No sibling working directory is needed for selective recovery.
    # Use archived predecessor markers, never their object payloads.
    parents = {ENTRY:record(ENTRY,manifest,base)[0]}
    rows = {} if saved is None else dict(saved)
    pending,stamps = {},{}
    for name in (EQ1,EQ2,EQ3,STORES):
        if name == EQ3 and EQ3 not in dirs:
            continue
        if name == STORES and name not in dirs:
            continue
        if name in (EQ1,EQ2) and not dirs.keys() & {EQ1,EQ2}:
            continue
        tree,result = record(name,manifest,base)
        validate_parents(name,tree,result,parents,audited)
        if name in (EQ1,EQ2):
            if name == EQ2:
                del parents[EQ1]
            parents[name] = tree
        if name not in dirs:
            continue
        if name == EQ3:
            current = guard.current_objects(name,dirs[name],manifest,base,(tree,result))
            need(all(current.get(k) == audited[k] for n in (EQ1,EQ2) if n in dirs for k in rows[n]),
                 'incomplete successor coverage')
            del parents[EQ2]
            continue
        rows[name],pending[name],stamps[name] = inspect(name,dirs[name],tree,anchor,audited,
            None if saved is None else saved[name],action)
    return rows,pending,stamps


def execute(action,checksum=None,apply=False,only=None):
    need(action in ('plan','retire','restore') and (only is None or only in TARGETS)
         and (not (checksum or apply or only) if action == 'plan'
              else isinstance(checksum,str) and guard.SHA256.fullmatch(checksum)), 'invalid request')
    with ExitStack() as stack:
        parent = stack.enter_context(directory(guard.DEFAULT_LOCK.parent))
        lock = stack.enter_context(os.fdopen(os.open(guard.DEFAULT_LOCK.name,retry.READ,dir_fd=parent),'rb'))
        guard.metadata(os.fstat(lock.fileno()))
        fcntl.flock(lock,fcntl.LOCK_EX | fcntl.LOCK_NB)
        native = stack.enter_context(directory(guard.BASE))
        fcntl.flock(native,fcntl.LOCK_EX | fcntl.LOCK_NB)
        manifest = review()
        anchor = stack.enter_context(directory(guard.BASE/guard.AUDIT))
        audited = guard.recovery(anchor)
        _,base = retry.read_base(guard.committed(guard.BASE_ARCHIVE,retry.V4))
        saved = None if action == 'plan' else parse(guard.committed(PLAN,checksum))['copies']
        need(saved is None or saved.keys() == set(TARGETS), 'wrong index roster')
        dirs = {n:stack.enter_context(directory(guard.BASE/n)) for n in TARGETS if only in (None,n)}
        if action != 'restore' and only != STORES:
            dirs[EQ3] = stack.enter_context(directory(guard.BASE/EQ3))
        stats = [os.fstat(fd) for fd in [native,anchor,*dirs.values()]]
        need(len({s.st_ino for s in stats}) == len(stats) and len({s.st_dev for s in stats}) == 1,
             'aliased builds or different filesystems')
        def attached():
            guard.attached(guard.AUDIT,anchor)
            for name,fd in dirs.items():
                guard.attached(name,fd)
        rows,pending,stamps = preflight(dirs,anchor,audited,manifest,base,saved,action)
        attached()
        plan = dict(schema=1,audit=guard.AUDIT,bindings=guard.AUDIT_PINS,manifest_sha256=MANIFEST_SHA,
                    base=retry.V4,copies=rows,**guard.FLAGS)
        if action == 'plan':
            return plan
        need(digest(encode(plan)+b'\n') == checksum, 'different recovery plan')
        attrs = [rows[n][leaf] for n,work in pending.items() for leaf in work]
        if apply:
            if action == 'retire':
                for mode,stamp in {r[1]:r[2] for r in attrs}.items():
                    guard.roundtrip(native,mode,stamp)
            elif attrs:
                fs = os.fstatvfs(native)
                need(sum((r[3]+fs.f_frsize-1)//fs.f_frsize for r in attrs) < fs.f_bavail
                     and len(attrs) < fs.f_favail,'insufficient restore space')
            for n,work in pending.items():
                attached()
                guard.change(n,dirs[n],native,anchor,rows[n],work,stamps[n],action == 'retire')
            final,left,_ = preflight(dirs,anchor,audited,manifest,base,saved,
                                     'retire' if action == 'retire' else 'check')
            attached()
            need(final == rows and not any(left.values()) and guard.recovery(anchor) == audited,
                 'incomplete operation or changed audit')
        return dict(action=action,applied=apply,only=only,sha256=checksum,
                    changes={n:len(v) for n,v in pending.items()},bytes=sum(r[3] for r in attrs),**guard.FLAGS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=('plan','retire','restore'))
    parser.add_argument('--sha256')
    parser.add_argument('--only',choices=TARGETS)
    parser.add_argument('--apply',action='store_true')
    args = parser.parse_args()
    sys.stdout.buffer.write(encode(execute(args.action,args.sha256,args.apply,args.only))+b'\n')
