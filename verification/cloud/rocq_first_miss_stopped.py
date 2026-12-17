"""Reversible working-copy storage for two stopped first-miss kernel attempts.

Only both named builds’ top-level reused .vo copies may be retired.
Keep all four compiler origins permanently intact. Run with proof, inspection
and storage jobs idle. Restore before any historical replay or source change
to those origins. No compiler is invoked and no proof credit is conferred.
"""
import argparse
from contextlib import ExitStack
from dataclasses import dataclass
import fcntl
import io
import os
from pathlib import Path
import re
import shlex
import stat
import sys
import tarfile

import zstandard as zstd
import rocq_audit_objects as audit
import rocq_diagnostic_archive as archive
import rocq_plan_delta as delta
import rocq_refused_copies as published
import rocq_reuse_review as guard
from linux_job import DEFAULT_LOCK
from rocq_diagnostic_archive import digest, directory, encode, need, parse, snapshot

BASE, REPO, EV = published.BASE, published.REPO, published.EVIDENCE
FLAGS = archive.FLAGS
INDEX = EV/'agua-worker-first-miss-stopped-copies-v1/plan.json'
ORIGINS = {'agua-worker-call-audit-v1': 7186, 'agua-worker-nstr-entry-v5': 40,
           'x64-rom-eq-return-v3': 7, 'agua-worker-first-miss-build-v7': 488}
SOURCES = ('linux-generated','checker-byte-groups-v1','checker-link-segments-v3')
PROFILE = 'agua-worker-first-miss'
SHARED = '5a54cf249d839a99958f0d35098d36e55241fb9f0fe7d6b2ca0140c0f09ddd10'
CLOSURE = 'f311726ec420443893f1c4b591eee36b11b4f5db725fd2dc3fdd5bc1ca66c8e6'


@dataclass(frozen=True)
class Stop:
    name: str
    attempt: str
    receipt: str
    request: str
    result: str
    samples: int
    low: int
    peak: int
    starts: int
    last: bytes
    size: int
    tar: str
    pins: dict


V1 = Stop(
    name='agua-worker-first-miss-audit-v1',
    attempt='20261217T200410-77e8052f04834946a869843724eb7535',
    receipt='ab62a69b981d696575c75f2fe1b1156f7fff25c3c144f390aba00bed77cf03f5',
    request='3b38ef35bd361a855430cd00c10cfc973b1a4f02fa5af892bfb40fdc9c9b4130',
    result='8f1d69e0713be7d914f521532c4387e243dd4e7f7dfb1add353f9cf1e9738262',
    samples=14099, low=7448592384, peak=11839180800, starts=658, last=b'AguaCheckerInlineBatch043',
    size=156313600, tar='fdfa82cbfb7b97ead71c9600615f1b59634a7da41fb45a18e708601173cb447e',
    pins={
        'build.tar.zst': '3f5183354d673bdb41c121a3d11136774521d2beb0ae6c0c6522e5276a1ff4f7',
        'build.tar.zst.sha256': 'ac35a93f09645834426eac4b0e7f8e169c5544b52e090dfaf1f8490896c05a37',
        'delta.json': '6496f18bd11a3e78c9294f809458e120ad00a1108dd925c11b396ed8250d166d',
        'driver-start.json': '6df67dbd460adb69957d190e3404c2b4fbedb86ccb9b9d5b1c768b568f390d5b',
        'driver-exit.json': '3ac743652f012cbda037acc54b761d4a4bda260dcda3c2b745a559e5aaca6d90',
        'driver.log': '1691944f582ae43fe6ad2ddb546ebfd4243eb52dd08f8e2f1498f820f0229734',
        'inspect-stop.log': '0d237cae7cd84982d0a8a485858d70cebbc07650c05fae320e8694fe9e4916d6',
        'launch-tool-return.json': 'b3b59a0d30b4cb667482d0a5cc6c789a0edd3598f250564f58397b2c2925cd91',
        'terminal-tool-return.json': 'e36006f63ce90d2206d4d36099cea739ee2113824cd4cbfef0f775be8abc8e1a',
        'origins.json': '44545982250a52006e951a21c6fb17b187cd6522861eda88f27b251af8cc281c',
    })
V2 = Stop(
    name='agua-worker-first-miss-audit-v2',
    attempt='20261217T204108-9138c017da044b798263e7c357c2ef27',
    receipt='7c9cd740938b26878c7a2556bf111cfaa01d63763d68801886cf63a1d2741cd3',
    request='535c71900a4e6cbdb783c6516131c83e3e199bdf8de00755702af65b222befe0',
    result='e9986bea6aaaf5c447f1be97a440c0287b13102f3812c936f9ad6fe406b59bc5',
    samples=12130, low=7503446016, peak=11839287296, starts=647, last=b'AguaCheckerInlineBatch054',
    size=155002880, tar='f5f15b72d9fa2ea45296e17890eeda1f6e427c005c19d3d85fcb0fbac4f021b3',
    pins={
        'build.tar.zst': '512cb1f586644457de8d71db3db32ff4db5acb0dca9b8ac2067dcaf068716902',
        'build.tar.zst.sha256': '21b6002785752770b302ddf1f947bb178271d5ffc688e9ff9db2fb3138354f04',
        'delta.json': '6496f18bd11a3e78c9294f809458e120ad00a1108dd925c11b396ed8250d166d',
        'driver-start.json': 'b0c12eb8b2f7dfadb6567828ce3a00f276e93068e2376d28384073a7668dfba9',
        'driver-exit.json': 'c38e9bc72047e284d81e6bcd6c630a0312257b466a365dfd800802f570de75c7',
        'driver.log': 'c5f6a40d84ec1bd5f34c5ab49a0ff3852957b74ecf6cd5c89c457a4a731e741e',
        'inspect-stop.log': 'bd5683efc24b780152b4b948e756ddfe0d935d5668f2de25c001340f4fc400a1',
        'launch-tool-return.json': '829166ed742de472fa314db3291ec72366c43de4c00335005e2e89adb3591224',
        'terminal-tool-return.json': 'b8dad13a82f5437c40eab340cce24873082238606f01125eda61d192b7d658bd',
        'origins.json': '5d2045f47baf2387c5e13abe2ada7d85414ac4b9966f3ca038215c9fb9c9d954',
    })
STOPS = (V1,V2)
HOLD = (V1.name,V2.name,*ORIGINS)
TOOLS = {k:guard.TOOLS[k] for k in ('rocq_diagnostic_archive','rocq_startup_copies',
                                     'rocq_refused_copies','linux_job','hol_log_cold')}
TOOLS.update(rocq_audit_objects='83b9196ece9a212256b2ed39ad140f1547c868a0f8b3b20267b3da1af6954a9d',
             rocq_reuse_review='ea62ff317aa13dcf450d2dc2cb9391355dc29c6f5e8b0d62953ccbd932d2a4c6',
             rocq_fresh_v2='437f1a1d9c950bb555b89a3ac7daf54d8e9eab6cceafea5e34f63e5af53120fa',
             rocq_plan_delta='bad0e9651e6581d1c3e3ebb7482cd7345db2451aa7075e5864f7fc9e167f0b3e')


@dataclass
class Stopped:
    stop: Stop
    tree: dict
    spec: dict
    owners: dict
    plan: dict
    objects: dict


def read_tree(stop,raw):
    need(digest(raw)==stop.pins['build.tar.zst'], 'changed build archive')
    data=zstd.ZstdDecompressor(max_window_size=1<<26).decompress(
        raw,max_output_size=stop.size,allow_extra_data=False)
    need(len(data)==stop.size and digest(data)==stop.tar,'different decompressed archive')
    tree={}
    with tarfile.open(fileobj=io.BytesIO(data),mode='r:') as tar:
        for member in tar:
            root,*parts=archive.parts(member.name)
            key='/'.join(parts)
            need(root==stop.name and key not in tree and member.type in (tarfile.DIRTYPE,tarfile.REGTYPE)
                 and not member.issparse() and 0<=member.size<=archive.MAX_FILE,
                 'unsafe archive path, entry or size')
            payload=None if member.isdir() else tar.extractfile(member).read()
            need(member.size==(0 if payload is None else len(payload)),'wrong tar size')
            tree[key]=archive.Entry(member.mode,int(member.mtime*10**9),payload)
        need(len(tree)==15498 and len(data)-tar.offset>=1024 and not any(data[tar.offset:]),
             'wrong archive inventory or terminator')
    archive.tree_ok(tree)
    return tree


def selection(stop,spec,change,read):
    """Derive the ordered union from the four historical source deltas."""
    need([r['name'] for r in spec['origins']]==list(ORIGINS) and spec['assignment']==list(ORIGINS.values())
         and spec['build']==stop.name and spec['profile']==PROFILE and spec['delta']==digest(change)
         and all(spec[k] is False for k in FLAGS),'wrong build or origins')
    via=read(EV/'agua-output-report-v1/delta.json',SHARED)
    base=read(EV/'agua-elf-request-rows-v1/plan.json',audit.SOURCE)
    shared,_=delta.unpack(base,parse(via))
    raw,pins=delta.unpack(shared,parse(change))
    plan=parse(raw)
    owners,targets={},[]
    for row in spec['origins']:
        old,pin=delta.unpack(shared,parse(read(EV/row['name']/'delta.json',row['delta'])))
        selection=parse(old)
        need(row['plan_sha256']==digest(old) and row['source_pins_sha256']==digest(pin)
             and row['targets']==selection['targets'] and row['modules']==len(selection['modules']),
             'changed origin delta or roster')
        targets.extend(row['targets'])
        for m in selection['order']:
            need(plan['modules'][m]==selection['modules'][m],'conflicting source, path or imports')
            owners.setdefault(m,row['name'])
        start=read(EV/row['name']/'driver-start.json',row['start'])
        end=parse(read(EV/row['name']/'driver-exit.json',row['exit']))
        review=parse(read(EV/row['name']/'check-origins.log',row['review']))
        checked,=review['origins']
        need(guard.terminal(parse(start),start,end) and end['exit_code']==0
             and end['result_sha256']==row['result'] and parse(start)['driver_sha256']==row['driver_sha256']
             and all(d[k] is False for d in (review,parse(start),end) for k in FLAGS)
             and checked['origin']==str(BASE/row['name']) and review['proof_job_run'] is False
             and checked['verified_successful_compiles']==checked['plan_modules']==row['modules']
             and checked['missing_success_markers']==0,'unverified compiler origin')
    need(plan['order']==list(owners) and plan['targets']==targets and len(targets)==spec['targets']==195
         and len(owners)==spec['modules']==7721 and spec['kernel_inputs']==15450
         and sum(len(e['imports']) for e in plan['modules'].values())==spec['imports']==112020
         and {k:list(owners.values()).count(k) for k in ORIGINS}==ORIGINS
         and digest(delta.encode(owners))==spec['assignment_sha256']
         and digest(raw)==spec['plan_sha256'] and digest(pins)==spec['source_pins_sha256']
         and digest(encode({m:[e['sha256'],e['imports']] for m,e in plan['modules'].items()}))
             ==spec['closure_sha256']==CLOSURE,'different closure, roots, pins or compiler assignments')
    return owners,plan,raw,pins


def launch(stop,spec,docs,identity):
    argv=spec['argv']
    start,end,launch,terminal=(parse(docs[k]) for k in ('driver-start.json','driver-exit.json',
                                                     'launch-tool-return.json','terminal-tool-return.json'))
    actual=shlex.split(launch['arguments']['cmd'])
    need(guard.terminal(start,docs['driver-start.json'],end) and end['wait_status']==256
         and end['exit_code']==1 and end['result_sha256']==stop.result
         and end['log_sha256']==digest(docs['driver.log'])
         and end['launch_tool_sha256']==digest(docs['launch-tool-return.json'])
         and launch['tool']=='exec_command' and terminal['tool']=='write_stdin'
         and launch['result']['session_id']==terminal['arguments']['session_id']
         and terminal['result']['exit_code']==1
         and launch['arguments']['workdir']==start['cwd']==str(REPO)
         and start['argv']==argv and actual==['exec',*argv[:3],'verification/cloud/driver_exit.py',*argv[3:]]
         and argv[-2:]==['--build',str(BASE/stop.name)] and '--compile-only' not in argv
         and [argv[i+1] for i,x in enumerate(argv) if x=='--origin']==[str(BASE/n) for n in ORIGINS]
         and start['driver_sha256']==identity['driver_sha256']
         and all(start[k]==spec[k] for k in ('interpreter_sha256','monitor_sha256'))
         and all(d[k] is False for d in (start,end,identity) for k in FLAGS),'driver or monitor mismatch')
    return start['driver_pid']


def stopped(stop,result,receipt,files,pid,review):
    leader=receipt['leader']
    need(result['status']=='failed' and result['recursive_kernel_checked'] is False
         and result['failure']=='command failed: '+str(BASE/stop.name/'evidence'/stop.attempt)
         and 'kernel_receipt' not in result and 'assumption_categories' not in result
         and receipt['status']=='resource_stopped' and receipt['exit_code']==-15
         and receipt['failure']=='RuntimeError: live memory reserve' and leader['ppid']==pid
         and receipt['stop_action']==[dict(pid=leader['pid'],signal=15,start_ticks=leader['start_ticks'])]
         and parse(files['admission.json'])['effective_headroom_bytes']>=21<<30,
         'not the reviewed live reserve stop')
    low,peak,elapsed=1<<64,0,-1
    samples=files['samples.jsonl'].splitlines()
    for raw in samples:
        sample=parse(raw)
        member,=sample['members']
        need(low>=7<<30 and elapsed<sample['elapsed_seconds']
             and all(member[k]==leader[k] for k in ('pid','ppid','pgrp','start_ticks')),
             'sample order or process identity')
        peak=max(peak,member['rss_bytes'])
        low=min(low,sample['memory']['effective_headroom_bytes'])
        elapsed=sample['elapsed_seconds']
    starts=re.findall(rb'^Checking library: ConLeche\.([A-Za-z0-9_]+)$',files['command.log'],re.M)
    need(len(samples)==stop.samples and low==receipt['minimum_headroom_bytes']==stop.low
         and peak==receipt['sampled_peak_group_rss_bytes']==stop.peak
         and len(starts)==len(set(starts))==stop.starts and starts[-1]==stop.last
         and set(map(bytes.decode,starts))<set(result['reused_modules'])
         and b'CONTEXT SUMMARY' not in files['command.log']
         and all((k+v).encode() in review.splitlines() for k,v in
                 (('Result ',stop.result),('Kernel receipt ',stop.receipt),('Request SHA256 ',stop.request))),
         'unexpected sample, log or kernel review')


def commands(stop,tree,spec,meta,result,plan,objects,pid,review):
    root=BASE/stop.name
    sources={str(root/(m+'.v')):row['sha256'] for m,row in plan['modules'].items()}
    controls=spec['controls']
    prefix=BASE/'opam/conleche-linux/bin'
    deps=['-R','.','ConLeche',*(n+'.v' for n in plan['order'])]
    jobs=[['coqc','--version'],['ocamlc','-version'],['coqc','-where'],['coqdep','-sort',*deps],
          ['coqdep',*deps],['coqchk','-o','-R','.','ConLeche',*('ConLeche.'+n for n in plan['targets'])]]
    inputs=controls.copy()
    seen=set()
    for i,(job,ref) in enumerate(zip(jobs,result['commands'],strict=True)):
        if i==3:
            inputs.update(sources)
        if i==5:
            inputs.update({str(root/leaf):key for leaf,key in objects.items()})
        path=Path(ref['receipt'])
        need(path.parent.parent==root/'evidence' and path.name=='receipt.json' and path not in seen,
             'nonlocal or repeated receipt')
        seen.add(path)
        folder=path.parent.relative_to(root)
        raw=tree[str(folder/path.name)].data
        receipt=parse(raw)
        evidence={'request.json','admission.json','samples.jsonl','command.log'}
        if i!=5:
            evidence.add('final-memory.json')
        files={k:tree[str(folder/k)].data for k in evidence}
        req=parse(files['request.json'])
        tool=job[0]
        policy=(30,1) if i<3 else (120,1) if i<5 else (21600,14)
        need(ref['receipt_sha256']==digest(raw) and receipt['evidence_files']=={k:digest(v) for k,v in files.items()}
             and req['status']=='not_started' and req['failure'] is req['exit_code'] is None
             and all(receipt[k]==v for k,v in req.items() if k not in ('status','failure','exit_code'))
             and all(d[k] is False for d in (req,receipt) for k in FLAGS)
             and req['cwd']==str(root) and req['runner_sha256']==controls[str(root/'controls/linux_job.py')]
             and req['command']==[str(prefix/tool),*job[1:]] and req['inputs']==inputs
             and req['executable']==dict(path=str(prefix/('ocamlc.opt' if tool=='ocamlc' else tool)),
                                         sha256=meta['tool_sha256'][tool])
             and req['policy']==audit.inc.fresh.runner_policy(policy[0],policy[1]<<30)
             and req['expected_outputs']==[] and not receipt.get('outputs'),'command or input map differs')
        if i<5:
            need(receipt['status']==audit.PASS and receipt['exit_code']==0 and receipt['failure'] is None,
                 'unsuccessful preflight')
        else:
            need(path.parent.name==stop.attempt and digest(raw)==stop.receipt and digest(files['request.json'])==stop.request
                 and len(inputs)==spec['kernel_inputs'],'wrong stopped command')
            stopped(stop,result,receipt,files,pid,review)
    order=result['reused_modules']
    audit.inc.fresh.validate_order(order,plan['modules'],plan['order'])
    need(parse(tree['coqdep.json'].data)==dict(order=order,**result['commands'][3])
         and parse(tree['dependency-adjacency.json'].data)==dict(
             imports={m:sorted(row['imports']) for m,row in plan['modules'].items()},**result['commands'][4]),
         'dependency reports differ')


def verified(stop,read):
    docs={k:read(EV/stop.name/k,pin) for k,pin in stop.pins.items()}
    need(docs['build.tar.zst.sha256']==f"{stop.pins['build.tar.zst']}  {EV/stop.name/'build.tar.zst'}\n".encode(),
         'incorrect archive publication')
    spec=parse(docs['origins.json'])
    owners,plan,raw,pins=selection(stop,spec,docs['delta.json'],read)
    tree=read_tree(stop,docs.pop('build.tar.zst'))
    meta,result=(parse(tree[k+'.json'].data) for k in ('identity','result'))
    pid=launch(stop,spec,docs,meta)
    root=BASE/stop.name
    origins=[dict(path=str(BASE/r['name']),identity_sha256=r['identity']) for r in spec['origins']]
    prior=result['origin_metadata_and_artifact_hashes']
    need(tree['source-plan.json'].data==raw and tree['source-pins.json'].data==pins
         and meta['origins']==origins and meta['profile']==PROFILE
         and meta['plan_sha256']==digest(raw) and meta['source_pins_sha256']==digest(pins)
         and all(prior[str(BASE/r['name']/file)]==r[key] for r in spec['origins']
                 for file,key in [('identity.json','identity'),('source-plan.json','plan_sha256')])
         and meta['compile_only'] is meta['keep_going'] is meta['compiler_timing'] is False
         and result['compile_only'] is result['partial_certificate_issued'] is False
         and all(result[k] is False for k in FLAGS) and digest(tree['result.json'].data)==stop.result
         and not result['compiled_modules'] and not result['failed_modules'] and not result['blocked_modules']
         and sorted(result['reused_modules'])==sorted(owners),'changed status, source or origin')
    controls=spec['controls']
    need(controls=={**meta['helper_snapshots'],str(root/'identity.json'):digest(tree['identity.json'].data),
                    str(root/'source-plan.json'):digest(raw),str(root/'source-pins.json'):digest(pins)}
         and len(controls)==8 and meta['driver_sha256']==controls[str(root/'controls/rocq_incremental.py')]
         and all(digest(tree[str(Path(p).relative_to(root))].data)==pin for p,pin in controls.items()),
         'wrong eight controls')
    objects={}
    for m,n in owners.items():
        row=plan['modules'][m]
        marker=parse(tree['compiled/'+m+'.json'].data)
        parent=BASE/n
        path=str(parent/'compiled'/(m+'.json'))
        key=marker['object_sha256']
        ref=marker['original_compile_receipt']
        need(marker['module']==m and marker['kind']=='reused_successful_linux_compile'
             and all(marker[k] is False for k in FLAGS)
             and marker['origin_marker']==dict(path=path,sha256=prior[path])
             and marker['source_sha256']==row['sha256']==digest(tree[m+'.v'].data)==prior[str(parent/(m+'.v'))]
             and key==prior[str(parent/(m+'.vo'))] and audit.copies.SHA256.fullmatch(key)
             and prior[ref['receipt']]==ref['receipt_sha256']
             and not Path(ref['receipt']).is_relative_to(root)
             and marker['dependencies']=={d:dict(object_sha256=objects[d+'.vo']) for d in row['imports']},
             'unverified source, origin, compiler reference or dependency: '+m)
        objects[m+'.vo']=key
    commands(stop,tree,spec,meta,result,plan,objects,pid,docs['inspect-stop.log'])
    return Stopped(stop,tree,spec,owners,plan,objects)


def source_bytes(path,raw):
    need('..' not in path.parts and any(path.is_relative_to(root) for root in
         (REPO,*(BASE/k for k in SOURCES))), 'source outside approved roots')
    with directory(path.parent) as fd:
        need(guard.read_file(fd,path.name)[0].data==raw,'changed original proof source: '+str(path))


def check_origins(case,dirs,check_sources):
    """Require the historical four direct compiler trees, never a successor audit."""
    identity=parse(case.tree['identity.json'].data)
    for row in case.spec['origins']:
        n=row['name']
        fd=dirs[n][0]
        for file,key in (('identity.json','identity'),('result.json','result'),
                         ('source-plan.json','plan_sha256'),('source-pins.json','source_pins_sha256')):
            raw=guard.read_file(fd,file)[0].data
            need(digest(raw)==row[key],'changed compiler origin: '+n+'/'+file)
            if key=='identity':
                meta=parse(raw)
                need(meta['driver_sha256']==row['driver_sha256'] and meta['profile']==row['profile']
                     and meta['compile_only'] is row['compile_only']
                     and all(meta[k]==identity[k] for k in ('runtime','library_sha256','tool_sha256')),
                     'wrong origin identity or toolchain')
            if key=='result':
                result=parse(raw)
                need(result['compile_only'] is row['compile_only']
                     and result['recursive_kernel_checked'] is (not row['compile_only'])
                     and not result['failed_modules'] and not result['blocked_modules']
                     and all(result[k] is False for k in FLAGS),'wrong compiler outcome')
        guard.linked(*dirs[n],n)
    for m,n in case.owners.items():
        entry=case.plan['modules'][m]
        staged=case.tree[m+'.v'].data
        need(guard.read_file(dirs[n][0],m+'.v')[0].data==staged,'changed compiler source: '+m)
        if check_sources:
            source_bytes(REPO/entry['path'],staged)
        marker=parse(case.tree['compiled/'+m+'.json'].data)
        raw=guard.read_file(dirs[n][1],m+'.json')[0].data
        original=parse(raw)
        ref=original.get('original_compile_receipt',original)
        need(digest(raw)==marker['origin_marker']['sha256'] and
             original['kind'] in ('compiled','reused_successful_linux_compile')
             and all(original[k]==marker[k] for k in ('module','source_sha256','object_sha256','dependencies'))
             and all(original[k] is False for k in FLAGS)
             and marker['original_compile_receipt']=={k:ref[k] for k in ('receipt','receipt_sha256')},
             'origin compiler marker or direct inputs changed: '+m)


def protected(names,action):
    """A new dependent blocks retirement; a closed consumer may not block recovery."""
    seen=set()
    stops={s.name:s.pins for s in STOPS}
    for p in (REPO/EV).glob('*/driver-start.json'):
        n=p.parent.name
        with directory(p.parent) as fd:
            raw=audit.copies.single_file(fd,p.name,1<<20)
            start=parse(raw)
            argv=start['argv']
            end=audit.copies.single_file(fd,'driver-exit.json',1<<20)
            need(type(argv) is list and argv and all(type(a) is str for a in argv)
                 and guard.terminal(start,raw,parse(end)),'unfinished or invalid launch: '+n)
            if n in stops:
                need(digest(raw)==stops[n][p.name] and digest(end)==stops[n]['driver-exit.json'],
                     'wrong stopped launch')
            if action in ('plan','retire'):
                need(not guard.mentions(argv,set(stops)-{n}),'direct consumer of stopped copies: '+n)
            seen.add(n)
    need(seen.issuperset(names),'missing terminal launch')


def pair(case,dirs,leaf,saved=None):
    """The restoration bytes always come from the assigned compiler origin."""
    need(leaf in case.objects and leaf.endswith('.vo'),'not an authorized working object')
    n=case.owners[leaf[:-3]]
    key=case.objects[leaf]
    data,attrs,src=published.read_member(dirs[n][0],leaf)
    need(digest(data)==key and 0<len(data)<=audit.LIMIT and not attrs[0]&0o022,
         'altered recovery bytes or unsafe permissions: '+leaf)
    old=None if saved is None else saved['copy']
    try:
        actual,copy,target=audit.read(dirs[case.stop.name][0],leaf,key,old)
    except FileNotFoundError:
        need(saved is not None,'missing copy before plan')
        target=None
        copy=old
    else:
        need(actual==data and src[:2]!=target[:2],'unequal or aliased working copy')
    need(len(copy)==5 and copy[0]==key and copy[1]==0o600 and copy[3]==len(data)
         and all(type(k) is int and 0<=k<2**63 for k in copy[1:]),'invalid copy metadata')
    record=dict(origin=n,source=attrs,copy=copy)
    need(saved is None or record==saved,'changed compiler or stopped object metadata')
    return data,record,(src,target)


def inspect(case,dirs,action,saved):
    target=dirs[case.stop.name][0]
    tree,live=audit.snapshot_tree(target)
    history=audit.copies.history_times(case.tree,tree,action,None if saved is None else saved['history'])
    need(live<=case.objects.keys() and (action=='restore' or not live or live==case.objects.keys())
         and (saved is not None or live==case.objects.keys()),'unknown or partially retired copies')
    del tree
    check_origins(case,dirs,action in ('plan','retire'))
    rows,sigs={},{}
    for leaf in sorted(case.objects):
        prior=None if saved is None else saved['objects'][leaf]
        _,rows[leaf],sigs[leaf]=pair(case,dirs,leaf,prior)
        need((sigs[leaf][1] is not None)==(leaf in live),'copy selection changed')
    st=guard.attrs(target)
    record=dict(history=history,mode=stat.S_IMODE(st.st_mode),uid=st.st_uid,gid=st.st_gid,objects=rows,
                atime_ns=st.st_atime_ns if saved is None else saved['atime_ns'])
    need(type(record['atime_ns']) is int and 0<=record['atime_ns']<2**63
         and (saved is None or record==saved),'changed stopped inventory')
    return record,sigs,live


def update(case,dirs,record,sigs,pending,retire):
    fd,compiled=dirs[case.stop.name]
    try:
        for leaf in pending:
            row=record['objects'][leaf]
            guard.linked(fd,compiled,case.stop.name)
            guard.linked(*dirs[row['origin']],row['origin'])
            data,_,now=pair(case,dirs,leaf,row)
            need(sigs[leaf]==now,'replaced origin or working copy')
            if retire:
                source_bytes(REPO/case.plan['modules'][leaf[:-3]]['path'],case.tree[leaf[:-1]].data)
                with os.fdopen(os.open(leaf,audit.READ,dir_fd=fd),'rb') as stream:
                    fcntl.flock(stream,fcntl.LOCK_EX|fcntl.LOCK_NB)
                    need(snapshot(os.fstat(stream.fileno()))==now[1]==snapshot(os.stat(
                        leaf,dir_fd=fd,follow_symlinks=False)),'changed before retirement')
                    os.unlink(leaf,dir_fd=fd)
            else:
                need(now[1] is None,'unexpected restore target')
                audit.restore_one(fd,leaf,row['copy'],data)
    finally:
        guard.linked(fd,compiled,case.stop.name)
        os.utime(fd,ns=(record['atime_ns'],record['history']['root_ns']))
        os.fsync(fd)


def tool_checks():
    for module,pin in TOOLS.items():
        expected=EV.parent/(module+'.py')
        need(Path(sys.modules[module].__file__).resolve()==REPO/expected,'untrusted import: '+module)
        published.committed(expected,pin)
    driver=EV.parent/'rocq_first_miss_stopped.py'
    need(Path(__file__).absolute()==REPO/driver,'unexpected script location')
    with directory(REPO/driver.parent) as fd:
        pin=digest(audit.copies.single_file(fd,driver.name))
    return digest(published.committed(driver,pin))


def execute(action,checksum=None,apply=False):
    need(action in ('plan','verify','retire','restore') and (not apply or action in ('retire','restore'))
         and (checksum is None if action=='plan' else
              isinstance(checksum,str) and audit.copies.SHA256.fullmatch(checksum)), 'invalid action')
    with ExitStack() as stack:
        folder=stack.enter_context(directory(DEFAULT_LOCK.parent))
        lock=stack.enter_context(os.fdopen(os.open(DEFAULT_LOCK.name,archive.READ,dir_fd=folder),'rb'))
        audit.copies.metadata(os.fstat(lock.fileno()))
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        native=stack.enter_context(directory(BASE))
        fcntl.flock(native,fcntl.LOCK_EX|fcntl.LOCK_NB)
        guard.quiet(HOLD)
        driver=tool_checks()
        protected(HOLD,action)
        raw=None if action=='plan' else published.committed(INDEX,checksum)
        saved=None if raw is None else parse(raw)['trials']
        dirs=guard.opened(stack,HOLD,native)
        need(all(not os.fstat(fd).st_mode&0o022 for pair in dirs.values() for fd in pair),
             'writable by another user or group')
        cases,records,signatures,live={},{},{},{}
        # Both historical requests and both complete sets of compiler copies
        # must verify before even a temporary storage probe may take place.
        for stop in STOPS:
            n=stop.name
            c=cases[n]=verified(stop,published.committed)
            need(c.stop==stop,'swapped audit case')
            prior=None if saved is None else saved[n]
            records[n],signatures[n],live[n]=inspect(c,dirs,action,prior)
        a,b=cases.values()
        need(a.plan==b.plan and a.owners==b.owners and a.objects==b.objects
             and a.spec['origins']==b.spec['origins'],'different historical plans or object assignments')
        rows={(n,k):row for n,r in records.items() for k,row in r['objects'].items()}
        present={(n,k) for n in live for k in live[n]}
        need(action=='restore' or not present or present==rows.keys(),'partially retired pair needs restore')
        plan=dict(schema='first_miss_stopped_copies_v1',driver_sha256=driver,
                  pins={s.name:s.pins for s in STOPS},protected_origins=ORIGINS,trials=records,
                  bytes=sum(r['copy'][3] for r in rows.values()),proof_job_run=False,
                  recursive_kernel_checked=False,**FLAGS)
        for n in HOLD:
            guard.linked(*dirs[n],n)
        guard.quiet(HOLD)
        if action=='plan':
            return plan
        need(encode(plan)+b'\n'==raw,'different committed storage plan')
        retire=action=='retire'
        pending=sorted(present if retire else rows.keys()-present if action=='restore' else ())
        repair={n for n in cases if os.fstat(dirs[n][0]).st_mtime_ns!=records[n]['history']['root_ns']}
        if apply and (pending or repair):
            space=os.fstatvfs(native)
            blocks=[(rows[k]['copy'][3]+space.f_frsize-1)//space.f_frsize for k in pending]
            if retire:
                need(space.f_favail>1 and space.f_bavail>max(blocks),'insufficient probe space')
                guard.probe_link(native,0o600,rows[pending[0]]['copy'][2])
                for n,case in cases.items():
                    leaf=max(live[n],key=lambda k:rows[n,k]['copy'][3])
                    row=rows[n,leaf]
                    data,_,_=pair(case,dirs,leaf,row)
                    audit.restore_one(dirs[n][0],leaf,row['copy'],data,probe=True)
            else:
                need(space.f_favail>len(pending) and space.f_bavail>sum(blocks),'insufficient restore space')
            protected(HOLD,action)
            guard.quiet(HOLD)
            need(published.committed(INDEX,checksum)==raw and tool_checks()==driver,'publication changed')
            for n,case in cases.items():
                leaves=[leaf for name,leaf in pending if name==n]
                if leaves or n in repair:
                    update(case,dirs,records[n],signatures[n],leaves,retire)
            for n,case in cases.items():
                after,_,actual=inspect(case,dirs,'verify',records[n])
                need(records[n]==after and actual==(set() if retire else case.objects.keys()),
                     'incomplete operation: '+n)
            for n in HOLD:
                guard.linked(*dirs[n],n)
        return dict(action=action,applied=apply,plan_sha256=checksum,initially_present=len(present),
                    initial_counts={n:len(keys) for n,keys in live.items()},changes=len(pending),
                    bytes=sum(rows[k]['copy'][3] for k in pending),repair=sorted(repair),
                    proof_job_run=False,recursive_kernel_checked=False,**FLAGS)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    sub=parser.add_subparsers(required=True,dest='action')
    sub.add_parser('plan')
    for action in ('verify','retire','restore'):
        command=sub.add_parser(action)
        command.add_argument('--sha256',dest='checksum',required=True)
        if action!='verify':
            command.add_argument('--apply',action='store_true')
    sys.stdout.buffer.write(encode(execute(**vars(parser.parse_args())))+b'\n')
