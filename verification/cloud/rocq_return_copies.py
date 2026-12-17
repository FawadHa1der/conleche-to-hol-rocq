"""Reversible retirement of redundant imports in return diagnostics v1 through v5.

Keep the successful paired ROM v8 and return v6 builds complete. Run only
with all proof jobs, storage tools and historical readers idle. No proof credit.
"""
import argparse
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
import sys

import rocq_pair_copies as pair
import rocq_group_report as group
import rocq_worker_guard_copies as guard
import rocq_startup_copies as copies
import rocq_diagnostic_archive as retry
import rocq_joint_review as joint
from rocq_diagnostic_archive import digest, directory, encode, need, parse
from rocq_plan_delta import unpack

PREFIX = 'x64-rom-check-return-v'
TARGETS = tuple(PREFIX + str(i) for i in range(1, 6))
# Live inputs to separate focused coqdep and coqc runs are outside SERIES.
# See rocq_focus_inputs.py and the published focus-inputs.json.
FOCUS_ORIGINS = frozenset(TARGETS[1:4])
CURRENT = PREFIX + '6'
PARENT = 'x64-rom-pair-report-v8'
SERIES = (PARENT, *TARGETS, CURRENT)
FOLDER = guard.EVIDENCE / 'x64-rom-check-return-copies-v1'
MANIFEST, PLAN = FOLDER / 'manifest.json', FOLDER / 'plan.json'
MANIFEST_SHA = '338203a32438d6c5041296aec873c104a59007f514afb5c212b9fd6c66874acf'
PAIR_SHA = '7a17c84290822d398f884c31349b4d9f170f758095509f8b049f7d603451ca25'
GROUP_SHA = '922f6fcf007d27a270990c5c31f0a6a9ca6149e81d9ec1bd1080be00818681f7'
PARENT_ARCHIVE = '547ad8bee74f2c6df3c50c84e57a1abb1f3d03b20e3574c3db4d3107dbf96adf'
# Each digest binds the full ordered imports and source hashes for the selection.
COMPLETE = {
    PARENT: 'd87e18a11652e567e20359ea832fe3c27cc62bff8e76f862ac98829d53cd3560',
    CURRENT: 'b592bd8cc2af04a35ac271899920c02466e56bde1287854ebccf9048f05dda49',
}
# Reused, compiled, timed out, source errors, blocked.
OUTCOMES = dict(zip(SERIES, (
    (1691,11,0,0,0), (1702,28,0,2,55), (1730,33,1,4,19),
    (1763,5,1,1,17), (1768,11,1,0,7), (1779,1,0,1,6), (1780,7,0,0,0),
), strict=True))
ROOTS = pair.ROOTS + [
    'X64DriverRomLs', 'X64DriverReservedCalls', 'X64DriverReservedReturn',
    'X64DriverFrontPair', 'X64DriverCheckASlots', 'X64DriverFrontReturned',
    'X64DriverAllPins', 'X64DriverInstallFold', 'X64InstallFoldSource',
    'X64FrontAuditAssumptions', 'X64DriverCheckAComplete', 'X64CheckAReturnAssumptions',
]
REPORTS = {**pair.REPORTS,
    ROOTS[15]: '51819fe1139a628b54c0270a661b8ef487b02f7eda9c3a5a7f1b6e194786891a',
    ROOTS[17]: '8032435d8d9a5d9cd22883abd8fa3085e6d8cc6f37e275ff2667c217f16c9770',
}
QUERIES = {
    'x64-rom-pair-report-v1': (ROOTS[3], 18, 55),
    'x64-rom-initial-source-v1': (ROOTS[5], 6, 44),
    'x64-rom-front-audit-v1': (ROOTS[15], 74, 448),
    TARGETS[0]: (ROOTS[17], 9, 46),
}
# Complete leaf -> audited object SHA-256 maps, independently pinned per target.
SELECTIONS = dict(zip(TARGETS, (
    (1531,'68fa4048419459aa1db3964202042f1d7df1628b393430398c0540e122e79e8b'),
    (1499,'ed9a401348f6d4b56b16eea60d5841966f3a415c7cb59d0e9bedf11738add113'),
    (1522,'3905e4c1b2430c665e1d4d24065ad955c85b087807558bbaa5cd21e96cd65ff1'),
    (1599,'136d6af909b072a862ab9facee80170c5705279d5d4ddb24c9077d3959bdaaf5'),
    (1635,'be435083640c983d3fb4bd6e9b01be6009c1fbc4d32330b1b27d00b06522362b'),
), strict=True))


def sidecars(name):
    key = 'comparison.json' if name == TARGETS[0] else 'retry-plan.json'
    fields = guard.SIDECARS | {key, 'driver-start.json', 'verify.json', 'delta.json',
                               'launch-tool-return.json', 'terminal-tool-return.json'}
    if name in COMPLETE:
        fields.update(f'closed-{n}.json' for n in (REPORTS if name == CURRENT else pair.REPORTS))
    if name == CURRENT:
        fields.update(('coverage.json', 'recheck-merged.json'))
    return fields


def validate_manifest(doc):
    pins, targets, outputs = doc['pins'], doc['superseded'], doc['outputs']
    need(doc == dict(schema=5, audit=guard.AUDIT, current=CURRENT, pins=pins,
                     superseded=targets, parent=PARENT, parent_archive_sha256=PARENT_ARCHIVE,
                     pair_sha256=PAIR_SHA, group_sha256=GROUP_SHA, outputs=outputs, **guard.FLAGS)
         and all(doc[k] is False for k in guard.FLAGS)
         and targets.keys() == set(TARGETS) and pins.keys() == outputs.keys() == set(SERIES)
         and guard.PROTECTED.isdisjoint(targets)
         and set((*guard.SERIES, *pair.SERIES, guard.AUDIT, CURRENT, PARENT)).isdisjoint(targets),
         'wrong or protected build')
    need(all(row.keys() == sidecars(n) and all(guard.SHA256.fullmatch(v) for v in row.values())
             for n,row in pins.items())
         and all(guard.SHA256.fullmatch(v) for v in (*targets.values(), *outputs.values())),
         'unreviewed publication')
    return doc


def review():
    manifest = validate_manifest(parse(guard.committed(MANIFEST, MANIFEST_SHA)))
    for module, name, pin in ((pair, 'rocq_pair_copies.py', PAIR_SHA),
                              (group, 'rocq_group_report.py', GROUP_SHA)):
        raw = guard.committed(guard.EVIDENCE.parent / name, pin)
        need(raw == Path(module.__file__).read_bytes(), 'different reviewed checker')
    return manifest


def validate_trial(name, tree, result):
    expected = pair.ROOTS if name == PARENT else ROOTS
    plan = parse(tree['source-plan.json'].data)
    modules = plan['modules']
    need(plan['targets'] == expected and len(modules) == (1702 if name == PARENT else 1787)
         and all(modules[n]['sha256'] == sha for n,sha in REPORTS.items() if n in expected),
         'changed scope or reports')
    reused,new,timeouts,errors,blocked = OUTCOMES[name]
    need(result['compile_only'] is True
         and result['recursive_kernel_checked'] is result['partial_certificate_issued'] is False
         and all(result[k] is False for k in guard.FLAGS)
         and len(result['reused_modules']) == reused and len(result['compiled_modules']) == new
         and len(result['failed_modules']) == timeouts + errors
         and len(result['blocked_modules']) == blocked, 'wrong diagnostic outcome')
    if name in COMPLETE:
        need(result['status'] == 'compiled_diagnostic_not_kernel_checked' and not result.get('failure')
             and sorted(result['compiled_modules'] + result['reused_modules']) == sorted(modules)
             and digest(encode(modules)) == COMPLETE[name], 'wrong retained success set')
    else:
        prefix = f'{timeouts} compiler timeouts, ' if timeouts else ''
        need(result['status'] == 'failed' and result['failure'] ==
             prefix + f'{errors} source errors, {blocked} blocked modules', 'wrong failure')


def record(name,manifest,base,shared):
    # The complete predecessor is pinned separately and never a retirement target.
    pins = manifest['pins'][name]
    if name == PARENT:
        need(parse(guard.committed(guard.EVIDENCE/name/'archive.json',
                                   pins['archive.json']))['archive_sha256'] == PARENT_ARCHIVE,
             'changed paired v8')
        manifest = dict(manifest,current=PARENT)
    tree,result = guard.archived(name,manifest,base)
    validate_trial(name,tree,result)
    archive = guard.EVIDENCE/name/'new-compiler-outputs.tar.gz'
    output_sha = manifest['outputs'][name]
    line = f'{output_sha}  {archive}\n'.encode()
    guard.committed(archive, output_sha)
    need(guard.committed(archive.with_suffix('.gz.sha256'),digest(line)) == line,
         'different original output index')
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
    argv[0] = pair.PYTHON
    need(start['interpreter_sha256'] == pair.INTERPRETER_SHA
         and identity['profile'] == 'agua' and identity['keep_going'] is identity['compiler_timing'] is True
         and start['driver_sha256'] == identity['driver_sha256'] and start['monitor_sha256'] == pair.MONITOR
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


def predecessor(base,shared):
    # Start at the pinned pair v7 retry archive, not any sparse working
    # directory. Actual original receipts are rechecked below.
    return pair.record(pair.CURRENT,pair.review(),base,shared)[0]


def closed_reports(manifest):
    """Join all v6 coverage rows to the four original commands and timed logs."""
    pins = manifest['pins'][CURRENT]
    root = guard.EVIDENCE/CURRENT
    coverage = parse(guard.committed(root/'coverage.json',pins['coverage.json']))
    need(coverage['modules'] == 1787 and coverage['reports'].keys() == QUERIES.keys()
         and coverage['recursive_kernel_checked'] is False
         and all(coverage[k] is False for k in guard.FLAGS), 'changed report coverage')
    files, names = set(), set()
    for pub, (target,nfiles,nnames) in QUERIES.items():
        row = coverage['reports'][pub]
        leaf = f'closed-{target}.json'
        need(row['closed_sha256'] == pins[leaf] and row['report'] == target
             and (row['files'],row['names']) == (nfiles,nnames), 'changed report binding')
        if target in pair.REPORTS:
            need(pins[leaf] == manifest['pins'][PARENT][leaf], 'changed inherited receipt')
        q = parse(guard.committed(guard.EVIDENCE/pub/'queries.json',row['manifest_sha256']))
        need((q['report'],q['files'],q['names']) == (target,nfiles,nnames)
             and q['report_sha256'] == REPORTS[target], 'changed query')
        closed = parse(guard.committed(root/leaf,pins[leaf]))
        need(closed == group.checked_report(guard.BASE/CURRENT,q), 'changed closed report')
        files.update(q['queries'])
        for group_names in q['queries'].values():
            names.update(group_names)
    need(len(files) == coverage['distinct_files'] == 107
         and len(names) == coverage['distinct_names'] == 593, 'missing distinct queries')


def eligible(name,tree,audited):
    need(name in TARGETS, 'protected trial')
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
    if name == CURRENT:
        reused = set(result['reused_modules'])
        need(all(leaf[:-3] in reused and current.get(leaf) == audited[leaf]
                 for target in TARGETS for leaf in rows[target]), 'incomplete successor coverage')
    # The inspector re-hashes the original command receipts and their inputs.
    # Historical candidate inventories may mention copies, the live check may not.
    identity = parse(tree['identity.json'].data)
    origins = joint.inc.Origins([guard.BASE/name],*(identity[k] for k in joint.TOOLCHAIN))
    checked = joint.inc.inspect_origins(origins)
    pin = manifest['pins'][name]['check-origins.log']
    need(checked == parse(guard.committed(guard.EVIDENCE/name/'check-origins.log',pin)),
         'changed successor compiler receipts')
    need(all(guard.BASE/n/leaf not in origins.hashes for n in TARGETS for leaf in rows[n]),
         'live compiler input would be removed')
    if name == CURRENT:
        closed_reports(manifest)


def preflight(dirs,anchor,audited,manifest,base,saved,action):
    shared = joint.shared_plan()
    previous,parent = predecessor(base,shared),pair.CURRENT
    rows = {} if saved is None else dict(saved)
    pending,stamps = {},{}
    for name in SERIES:
        tree,result = record(name,manifest,base,shared)
        pair.lineage(name,tree,result,parent,previous)
        previous,parent = tree,name
        if name == PARENT:
            paired = tree,result
            continue
        if name == CURRENT:
            if action in ('plan','retire'):
                check_current(name,dirs[name],manifest,base,tree,result,rows,audited)
                # The complete paired predecessor is never reduced to a sparse origin.
                check_current(PARENT,dirs[PARENT],manifest,base,*paired,rows,audited)
        elif name not in dirs:
            guard.check_rows(saved[name],eligible(name,tree,audited))
        else:
            rows[name],pending[name],stamps[name] = inspect(name,dirs[name],tree,anchor,audited,
                None if saved is None else saved[name],action)
    return rows,pending,stamps


def execute(action,checksum=None,apply=False,only=None):
    need(action in ('plan','retire','restore') and (only is None or only in TARGETS)
         and (not (checksum or apply or only) if action == 'plan'
              else isinstance(checksum,str) and guard.SHA256.fullmatch(checksum)), 'invalid request')
    if action == 'retire' and apply:
        selected = TARGETS if only is None else (only,)
        need(FOCUS_ORIGINS.isdisjoint(selected), 'protected direct focus inputs')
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
            for name in (PARENT,CURRENT):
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
    parser = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('action',choices=('plan','retire','restore'))
    parser.add_argument('--sha256')
    parser.add_argument('--only',choices=TARGETS)
    parser.add_argument('--apply',action='store_true')
    args = parser.parse_args()
    sys.stdout.buffer.write(encode(execute(args.action,args.sha256,args.apply,args.only))+b'\n')
