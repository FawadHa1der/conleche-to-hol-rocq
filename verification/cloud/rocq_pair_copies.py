"""Reversible removal of audited duplicate imports in paired ROM failures v1–v6.

Use only with all proof jobs, other storage tools and historical readers idle.
No proof credit. Keep every successful compile and the full v7 working tree.
"""
import argparse
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
import sys

import rocq_worker_eq_copies as eq
import rocq_worker_guard_copies as guard
import rocq_startup_copies as copies
import rocq_diagnostic_archive as retry
import rocq_joint_review as joint
from rocq_diagnostic_archive import digest, directory, encode, need, parse
from rocq_plan_delta import unpack

PREFIX = 'x64-rom-pair-report-v'
TARGETS = tuple(PREFIX+str(i) for i in range(1,7))
CURRENT = PREFIX+'7'
SERIES = (*TARGETS,CURRENT)
# Reused, compiled, timed out, source errors, blocked.
OUTCOMES = dict(zip(SERIES, (
    (1676,3,1,2,13), (1679,5,2,0,9), (1684,2,1,0,8), (1686,0,1,0,8),
    (1686,5,1,0,10), (1691,0,1,0,10), (1691,0,1,0,10),
),strict=True))
# Ordered import lists and hashes of all 1,691 successful source rows.
CURRENT_ROWS = '61d19e6670d54162291b3861bd8bb41fc3c8175ea61698b76352cf25a7850bd3'
FOLDER = guard.EVIDENCE / 'x64-rom-pair-copies-v1'
MANIFEST,PLAN = FOLDER/'manifest.json',FOLDER/'plan.json'
MANIFEST_SHA = 'bf9a4587066fa667186215ce594bd2a9b5d2e943efa68196ef739809112b8c28'
EQ_SHA = '4943a134c15f3a20b5d9d8b08b3f038503996c7492f868dc142e1ecf319a886a'
# The command used a versioned interpreter path. Avoid binding historical
# evidence to an alias used to invoke this independent storage tool.
PYTHON = '/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
INTERPRETER_SHA = 'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
MONITOR = '50fc6a44d9320d6ffb869c279a80c1964ae9cbba04d44298c992f2bf7de54aa1'
ROOTS = ['X64DriverRomVector','X64DriverRomNamesLoop','X64DriverRomPair',
         'X64RomPairAssumptions','X64DriverInitialReader','X64InitialReaderAssumptions']
REPORTS = {
    ROOTS[3]:'8362015466943953f18f4dd4f333b2e4b2ef282b1f18b01f68575762d3704f5a',
    ROOTS[5]:'2abe7107ff9fd30be54f35d7a5dc681086917c2c18fda8ebd913a9e5d0700832',
}
# Each digest binds the complete sorted leaf -> audited object SHA-256 map.
SELECTIONS = dict(zip(TARGETS, (
    (1522,'407d231779075d4fd7ee26194dda553fece54556adb07d4eef7635ed7d1d979b'),
    (1584,'14bd8fadc58f71ec177038df527a48175db9d0ed48754950b8ae2885c3bc8517'),
    (1608,'94528649cac5d33e302bbbceebf7010e9fd51feb962ac7aeec0ffae45545fa55'),
    (1629,'6357e0d231ed3a286f29cc9015c3dc2187ae92dc8ab15dac65ff62a0b3c2ed01'),
    (1596,'c894368f41878bbad56f2c8393ba3e8c3445e3f9fbf08377fc850e6adba83e81'),
    (1632,'1e7ae00d22e976b1d14dc4efee160eb317c57927af3cfc53508503ab6f2aa832'),
),strict=True))


def sidecars(name):
    key = 'comparison.json' if name in (TARGETS[0],PREFIX+'5') else 'retry-plan.json'
    return guard.SIDECARS | {key,'driver-start.json','verify.json','delta.json',
                             'launch-tool-return.json','terminal-tool-return.json'}


def validate_manifest(doc):
    pins,targets,current = doc['pins'],doc['superseded'],doc['current']
    need(doc == dict(schema=4,audit=guard.AUDIT,current=current,pins=pins,
                     superseded=targets,eq_sha256=EQ_SHA,**guard.FLAGS)
         and all(doc[k] is False for k in guard.FLAGS)
         and targets.keys() == set(TARGETS) and current == CURRENT and pins.keys() == set(SERIES)
         and guard.PROTECTED.isdisjoint(targets)
         and set((*guard.SERIES,*eq.TARGETS,eq.EQ3,guard.AUDIT)).isdisjoint(targets),
         'wrong or protected build')
    need(all(row.keys() == sidecars(n) and all(guard.SHA256.fullmatch(v) for v in row.values())
             for n,row in pins.items()) and all(guard.SHA256.fullmatch(v) for v in targets.values()), 'unreviewed publication')
    return doc


def review():
    manifest = validate_manifest(parse(guard.committed(MANIFEST,MANIFEST_SHA)))
    raw = guard.committed(guard.EVIDENCE.parent/'rocq_worker_eq_copies.py',EQ_SHA)
    need(raw == Path(eq.__file__).read_bytes(), 'different predecessor checker')
    return manifest


def validate_trial(name,tree,result):
    expected = ROOTS[:4] if name in TARGETS[:4] else ROOTS
    plan = parse(tree['source-plan.json'].data)
    modules = plan['modules']
    need(plan['targets'] == expected and len(modules) == (1695 if name in TARGETS[:4] else 1702)
         and all(modules[n]['sha256'] == sha for n,sha in REPORTS.items() if n in expected),
         'changed paired scope or reports')
    reused,new,timeouts,errors,blocked = OUTCOMES[name]
    problem = f'{timeouts} compiler timeouts, {errors} source errors, {blocked} blocked modules'
    need(result['status'] == 'failed' and result['compile_only'] is True
         and result['recursive_kernel_checked'] is result['partial_certificate_issued'] is False
         and all(result[k] is False for k in guard.FLAGS)
         and result['failure'] == problem and len(result['reused_modules']) == reused
         and len(result['compiled_modules']) == new and len(result['failed_modules']) == timeouts+errors
         and len(result['blocked_modules']) == blocked, 'wrong diagnostic outcome')
    if name == CURRENT:
        need(set(result['failed_modules']) == {'X64RomVectorTail'}
             and digest(encode({m:modules[m] for m in result['reused_modules']})) == CURRENT_ROWS,
             'wrong retained v7 success set')


def record(name,manifest,base,shared):
    tree,result = guard.archived(name,manifest,base)
    validate_trial(name,tree,result)
    pins = manifest['pins'][name]
    def doc(k):
        return parse(guard.committed(guard.EVIDENCE/name/k,pins[k]))
    info = doc('archive.json')
    need(info['resource_stop'] is None and doc('verify.json') ==
         dict(info,compared=True,restored=False),'incomplete archive comparison')
    compare = 'comparison.json' in pins
    meta = doc('comparison.json' if compare else 'retry-plan.json')
    prefix = 'matched_' if compare else ''
    plan,sources = unpack(shared,doc('delta.json'))
    need(plan == tree['source-plan.json'].data and sources == tree['source-pins.json'].data
         and meta['source_hashes'] == info['modules'] and all(meta[k] is False for k in guard.FLAGS)
         and meta[prefix+'plan_sha256'] == digest(plan) and meta[prefix+'pins_sha256'] == digest(sources),
         'changed source plan')
    identity = parse(tree['identity.json'].data)
    launch,terminal = doc('launch-tool-return.json'),doc('terminal-tool-return.json')
    start,end = doc('driver-start.json'),doc('driver-exit.json')
    guard.committed(guard.EVIDENCE/name/'driver.log',end['log_sha256'])
    flags = ['--compile-only','--keep-going']
    if 'trial_seconds' in identity:
        flags.append('--short-trials')
    argv = joint.argv_for(name,'agua',[o['path'] for o in identity['origins']],flags)
    argv[0] = PYTHON
    need(start['interpreter_sha256'] == INTERPRETER_SHA
         and identity['profile'] == 'agua' and identity['keep_going'] is identity['compiler_timing'] is True
         and start['driver_sha256'] == identity['driver_sha256'] and start['monitor_sha256'] == MONITOR
         and start['kind'] == 'linux-driver-start' and start['argv'] == argv
         and start['cwd'] == launch['arguments']['workdir'] == str(joint.driver_exit.ROOT)
         and launch['tool'] == 'exec_command' and launch['arguments']['cmd'] == joint.launch_command(argv)
         and end['launch_tool_sha256'] == pins['launch-tool-return.json']
         and end['launch_sha256'] == pins['driver-start.json']
         and all(start[k] == end[k] for k in ('driver_pid','monitor_pid'))
         and all(start[k] is False for k in guard.FLAGS) and terminal['tool'] == 'write_stdin'
         and terminal['arguments']['session_id'] == launch['result']['session_id']
         and terminal['result']['exit_code'] == end['exit_code'], 'wrong launch or terminal')
    return tree,result


def predecessor(base,audited):
    # Follow the reviewed Eq chain without consulting sparse sibling folders.
    old = eq.review()
    parent = eq.ENTRY
    previous = eq.record(parent,old,base)[0]
    for name in (eq.EQ1,eq.EQ2,eq.EQ3):
        tree,result = eq.record(name,old,base)
        eq.validate_parents(name,tree,result,{parent:previous},audited)
        previous,parent = tree,name
    return previous


def lineage(name,tree,result,parent,previous):
    # retry.validate already binds the path and marker hashes to the trial's
    # origin_metadata_and_artifact_hashes. Also join each original receipt,
    # source, object and dependency map to the preceding published marker.
    identity = parse(tree['identity.json'].data)
    prior = parse(previous['identity.json'].data)
    need(identity['origins'] == [dict(path=str(guard.BASE/parent),
                                      identity_sha256=digest(previous['identity.json'].data))]
         and all(identity[k] == prior[k] for k in joint.TOOLCHAIN), 'wrong parent or toolchain')
    old_result = parse(previous['result.json'].data)
    successes = set(old_result['compiled_modules']+old_result['reused_modules'])
    need(successes == set(result['reused_modules']), 'missing predecessor successes')
    for m in result['reused_modules']:
        path = 'compiled/'+m+'.json'
        marker = parse(tree[path].data)
        raw = previous[path].data
        old = parse(raw)
        ref = old.get('original_compile_receipt') or {k:old[k] for k in ('receipt','receipt_sha256')}
        need(marker['origin_marker'] == dict(path=str(guard.BASE/parent/path),sha256=digest(raw))
             and marker['original_compile_receipt'] == ref
             and all(marker[k] == old[k] for k in ('object_sha256','source_sha256','dependencies')),
             'wrong copied marker or original receipt: '+m)


def eligible(name,tree,audited):
    need(name in TARGETS,'protected trial')
    available = copies.select(name,tree,batch='main-closed',reviewed=TARGETS)
    rows = {leaf:key for leaf,key in available.items()
            if audited.get(leaf) == (key,digest(tree[leaf[:-1]].data))}
    need((len(rows),digest(encode(rows))) == SELECTIONS[name], 'different reviewed selection')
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


def check_current(name,fd,manifest,base,tree,result,rows,audited):
    current = guard.current_objects(name,fd,manifest,base,(tree,result))
    reused = set(result['reused_modules'])
    need(all(leaf[:-3] in reused and current.get(leaf) == audited[leaf]
             for target in TARGETS for leaf in rows[target]), 'incomplete successor coverage')
    # No proof or compiler process. Re-read originals and direct inputs, including
    # the surviving failed-trial objects consumed by every successful compiler.
    identity = parse(tree['identity.json'].data)
    origins = joint.inc.Origins([guard.BASE/name],*(identity[k] for k in joint.TOOLCHAIN))
    checked = joint.inc.inspect_origins(origins)
    pin = manifest['pins'][name]['check-origins.log']
    need(checked == parse(guard.committed(guard.EVIDENCE/name/'check-origins.log',pin)),
         'changed successor compiler receipts')
    need(all(guard.BASE/n/leaf not in origins.hashes for n in TARGETS for leaf in rows[n]),
         'live compiler input would be removed')


def preflight(dirs,anchor,audited,manifest,base,saved,action):
    shared = joint.shared_plan()
    previous,parent = predecessor(base,audited),eq.EQ3
    rows = {} if saved is None else dict(saved)
    pending,stamps = {},{}
    current = manifest['current']
    for name in SERIES:
        tree,result = record(name,manifest,base,shared)
        lineage(name,tree,result,parent,previous)
        previous,parent = tree,name
        if name == current:
            if action in ('plan','retire'):
                check_current(name,dirs[name],manifest,base,tree,result,rows,audited)
        elif name in TARGETS and name not in dirs:
            guard.check_rows(saved[name],eligible(name,tree,audited))
        elif name in dirs:
            rows[name],pending[name],stamps[name] = inspect(name,dirs[name],tree,anchor,audited,
                None if saved is None else saved[name],action)
    return rows,pending,stamps


def execute(action,checksum=None,apply=False,only=None):
    need(action in ('plan','retire','restore') and (only is None or only in TARGETS)
         and (not (checksum or apply or only) if action == 'plan'
              else isinstance(checksum,str) and guard.SHA256.fullmatch(checksum)), 'invalid request')
    manifest = review()
    with ExitStack() as stack:
        parent = stack.enter_context(directory(guard.DEFAULT_LOCK.parent))
        lock = stack.enter_context(os.fdopen(os.open(guard.DEFAULT_LOCK.name,retry.READ,dir_fd=parent),'rb'))
        guard.metadata(os.fstat(lock.fileno()))
        fcntl.flock(lock,fcntl.LOCK_EX | fcntl.LOCK_NB)
        native = stack.enter_context(directory(guard.BASE))
        fcntl.flock(native,fcntl.LOCK_EX | fcntl.LOCK_NB)
        anchor = stack.enter_context(directory(guard.BASE/guard.AUDIT))
        audited = guard.recovery(anchor)
        _,base = retry.read_base(guard.committed(guard.BASE_ARCHIVE,retry.V4))
        saved = None if action == 'plan' else parse(guard.committed(PLAN,checksum))['copies']
        need(saved is None or saved.keys() == set(TARGETS), 'wrong index roster')
        dirs = {n:stack.enter_context(directory(guard.BASE/n)) for n in TARGETS if only in (None,n)}
        if action != 'restore':
            name = manifest['current']
            dirs[name] = stack.enter_context(directory(guard.BASE/name))
        stats = [os.fstat(fd) for fd in [native,anchor,*dirs.values()]]
        need(len({s.st_ino for s in stats}) == len(stats) and len({s.st_dev for s in stats}) == 1,
             'aliased builds or different filesystems')
        def attached():
            guard.attached(guard.AUDIT,anchor)
            for name,fd in dirs.items():
                guard.attached(name,fd)
        rows,pending,stamps = preflight(dirs,anchor,audited,manifest,base,saved,action)
        attached()
        plan = dict(schema=1,uid=os.geteuid(),gid=os.getegid(),audit=guard.AUDIT,bindings=guard.AUDIT_PINS,manifest_sha256=MANIFEST_SHA,
                    base=retry.V4,copies=rows,**guard.FLAGS)
        if action == 'plan':
            need(not any(pending.values()),'incomplete plan')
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
