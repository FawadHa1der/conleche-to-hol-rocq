"""Independent recovery of exact Main object duplicates in two superseded diagnostics.

Keep the kernel runs and the Main refused-audit recovery parents intact.
Run only with proof tasks, other storage tools and historical readers idle.
"""
import argparse
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
import re
import sys

from linux_job import DEFAULT_LOCK
import rocq_diagnostic_archive as archive
from rocq_diagnostic_archive import component, digest, directory, encode, need, parse
import rocq_refused_copies as refused
from rocq_refused_copies import BASE, EVIDENCE, FLAGS, committed
from rocq_staged_sources import roundtrip
from rocq_startup_copies import SHA256, check_rows, history_times, metadata
from rocq_superseded_copies import change, compare

CASE = refused.selection(2)
AUDIT = CASE.checked
REACH = 'main-stop-reachable-v1'
RACE = 'main-stop-race-v1'
TARGETS = (REACH, RACE)
PINS = {
    AUDIT: CASE.pins[AUDIT],
    REACH: {
        'build.tar.gz': '25e049a78deb4445bc72218fa89ae879e1ad5136e473e483bafe35939d1c6021',
        'driver.log': '21f908b783df9e006ad02f2bdeb48575a50de1772f77eeee594f4a4de742f472',
        'launch-tool-return.json': '9d88e10d839006a6ca550c3fe5d7cfd8e16b9c616317c233e725193e5296ff12',
        'terminal-tool-return.json': '096d0a620436dad4bb0224d482c043548d11efdb7dcbab82287f35074a7135d6',
    },
    RACE: {
        'build.tar.gz': 'a981b988d4cc4cdf1609863060b65bf65b2e08bdbce47ac06070d02f1144f193',
        'driver.log': 'a78ea7f7b8c0a900e2cf55759b6f4f8d8b4a58233c81277202796b6ae2ad9258',
        'launch-tool-return.json': '43da915160a3bfbb0f58afa79200ee623694ccd2b27b6ba848cfd95b9c755689',
        'terminal-tool-return.json': '27c86e20b68bb3347e820e1b5f2972514cb588250cc85d3c0f0d55c6ad79b6e3',
    },
}
INDEX = EVIDENCE / 'main-stop-diagnostic-copies-v1/index.json'
CHECKED = 1743
# modules, reuses, compiler name, surviving duplicates, logical bytes
EXPECTED = {
    REACH: (1744,1743,'SourceParallelWorkerStopReachable',1708,518706176),
    RACE: (1754,1742,'SourceParallelWorkerStopRace',1723,453729226),
}


def publication(name):
    docs = {key:committed(EVIDENCE/name/key,pin) for key,pin in PINS[name].items()}
    root,tree = archive.read_base(docs.pop('build.tar.gz'))
    need(root == name, 'wrong archive')
    return tree,docs


def successful_marker(tree, name):
    need(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', name), 'unsafe module name')
    raw = tree['compiled/'+name+'.json'].data
    row = parse(raw)
    need(row['module'] == name and all(row[k] is False for k in FLAGS)
         and SHA256.fullmatch(row['object_sha256'])
         and row['source_sha256'] == digest(tree[name+'.v'].data), 'wrong marker: '+name)
    return row,digest(raw)


def audit(tree, docs):
    # The same authenticated kernel selection used by both refused audit
    # recovery plans. Never write into the audit or either recovery parent.
    specs = refused.verify_run(CASE,AUDIT,tree,docs)
    receipt = parse(docs['kernel-receipt.json'])
    inputs = receipt['inputs']
    folder = BASE/AUDIT
    need(len(specs) == CHECKED and receipt['command'][1:6] == ['-silent','-o','-R','.','ConLeche']
         and receipt['failure'] is None, 'wrong checked closure')
    audited = {}
    for leaf,(key,_,_) in specs.items():
        marker,_ = successful_marker(tree,leaf[:-3])
        need(inputs[str(folder/leaf[:-1])] == marker['source_sha256'], 'wrong kernel source')
        audited[leaf] = (key,marker['source_sha256'])
    return audited


def review(name, tree, docs, predecessor, audited):
    """Check the historical preflight, exact final compiler request and predecessor."""
    need(name in TARGETS and name != AUDIT and name not in CASE.origins, 'protected build')
    total,reused,unit,count,_ = EXPECTED[name]
    parent = AUDIT if name == REACH else REACH
    folder = BASE/name
    cmd_start = parse(docs['launch-tool-return.json'])
    cmd_exit = parse(docs['terminal-tool-return.json'])
    argv = cmd_start['arguments']['cmd'].split()
    need(cmd_start['tool'] == 'exec_command' and '--compile-only' in argv
         and argv[argv.index('--build')+1] == str(folder)
         and argv[argv.index('--origin')+1] == str(BASE/parent)
         and cmd_exit['tool'] == 'write_stdin'
         and cmd_exit['arguments']['session_id'] == cmd_start['result']['session_id']
         and cmd_exit['result']['exit_code'] == int(name == RACE), 'wrong driver')
    identity,result,plan,pins,order,graph = [parse(tree[k+'.json'].data) for k in
        ('identity','result','source-plan','source-pins','coqdep','dependency-adjacency')]
    prior = result['origin_metadata_and_artifact_hashes']
    ident = digest(predecessor['identity.json'].data)
    entries = plan['modules']
    need(identity['schema'] == 'rocq_incremental_linux_identity_v1' and identity['profile'] == 'main'
         and result['schema'] == 'rocq_incremental_linux_result_v1'
         and identity['origins'] == [dict(path=str(BASE/parent),identity_sha256=ident)]
         and prior[str(BASE/parent/'identity.json')] == ident
         and result['compile_only'] is identity['compile_only'] is True
         and result['recursive_kernel_checked'] is result['partial_certificate_issued'] is False
         and not result.get('failed_modules') and not result.get('blocked_modules')
         and all(doc[k] is False for doc in (plan,identity,result) for k in FLAGS)
         and len(result['commands']) == 6, 'wrong diagnostic')
    need(plan['schema'] == 1 and plan['module_count'] == len(entries) == total
         and digest(tree['source-plan.json'].data) == identity['plan_sha256']
         and digest(tree['source-pins.json'].data) == identity['source_pins_sha256']
         and pins == {m:e['sha256'] for m,e in entries.items()}
         and graph['imports'] == {m:e['imports'] for m,e in entries.items()}
         and all(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',m)
                 and digest(tree[m+'.v'].data) == pins[m] for m in entries), 'wrong plan')
    for sequence in (plan['order'],order['order']):
        seen = set()
        for m in sequence:
            need(m in entries and m not in seen and set(entries[m]['imports']) <= seen, 'bad order')
            seen.add(m)
        need(seen == entries.keys(), 'incomplete order')
    copied,compiled = result['reused_modules'],result['compiled_modules']
    imports = set(copied)
    success = set(copied+compiled)
    need(len(copied) == reused and len(success) == reused+len(compiled)
         and {k for k in tree if k.startswith('compiled/')} == {'compiled/'+m+'.json' for m in success}
         and copied == [m for m in order['order'] if m in imports], 'wrong success roster')
    if name == REACH:
        need(success == entries.keys() and compiled == [unit]
             and result['status'] == 'compiled_diagnostic_not_kernel_checked', 'wrong reach result')
    else:
        need(not compiled and copied == order['order'][:reused] and order['order'][reused] == unit
             and result['status'] == 'failed' and identity['keep_going'] is True, 'wrong race result')
    markers = {m:successful_marker(tree,m)[0] for m in success}
    objects = {m+'.vo':row['object_sha256'] for m,row in markers.items()}
    for m,row in markers.items():
        need(row['dependencies'] == {d:dict(object_sha256=objects[d+'.vo'])
                                     for d in entries[m]['imports']}, 'changed dependencies')
        if m in compiled:
            need(row['kind'] == 'compiled', 'expected fresh output')
            continue
        old,sha = successful_marker(predecessor,m)
        source = str(BASE/parent/'compiled'/(m+'.json'))
        origin = old.get('original_compile_receipt') or {k:old[k] for k in ('receipt','receipt_sha256')}
        need(row['kind'] == 'reused_successful_linux_compile'
             and row['origin_marker'] == dict(path=source,sha256=sha)
             and row['original_compile_receipt'] == origin
             and all(old[k] == row[k] for k in ('source_sha256','object_sha256','dependencies'))
             and prior[source] == sha and prior[origin['receipt']] == origin['receipt_sha256']
             and prior[str(BASE/parent/(m+'.vo'))] == row['object_sha256'], 'wrong origin: '+m)

    controls = {str(folder/k):digest(tree[k].data) for k in
                ('source-plan.json','source-pins.json','identity.json')}
    helpers = {str(folder/'controls'/Path(p).name):h for p,h in identity['helpers'].items()}
    need(identity['helper_snapshots'] == helpers and all(
        digest(tree['controls/'+Path(k).name].data) == h for k,h in helpers.items()), 'helper mismatch')
    controls.update(helpers)
    args = ['-R','.','ConLeche']
    sources = [m+'.v' for m in plan['order']]
    commands = [('coqc',['--version']),('ocamlc',['-version']),('coqc',['-where']),
                ('coqdep',['-sort',*args,*sources]),('coqdep',[*args,*sources]),
                ('coqc',['-q',*args,unit+'.v'])]
    protected,receipts = set(),set()
    for j,(ref,(tool,params)) in enumerate(zip(result['commands'],commands,strict=True)):
        path = Path(ref['receipt']).relative_to(folder)
        key = str(path)
        need(len(path.parts) == 3 and path.parts[0] == 'evidence' and path.name == 'receipt.json'
             and key not in receipts and digest(tree[key].data) == ref['receipt_sha256'], 'receipt join')
        receipts.add(key)
        rc = parse(tree[key].data)
        ev = rc['evidence_files']
        need(all(digest(tree[str(path.parent/component(k))].data) == h for k,h in ev.items()),
             'changed evidence')
        rq = parse(tree[str(path.parent/'request.json')].data)
        inputs,outputs = dict(controls),[]
        if j in (3,4):
            inputs.update({str(folder/(m+'.v')):h for m,h in pins.items()})
            need(all((order if j==3 else graph)[k] == h for k,h in ref.items()), 'coqdep mismatch')
        if j == 5:
            inputs[str(folder/(unit+'.v'))] = pins[unit]
            inputs.update({str(folder/(m+'.vo')):objects[m+'.vo'] for m in entries[unit]['imports']})
            outputs = [str(folder/(unit+'.vo'))]
        need(rc['cwd'] == str(folder) and Path(rc['command'][0]).name == tool and rc['command'][1:] == params
             and rc['executable']['sha256'] == identity['tool_sha256'][tool]
             and rc['runner_sha256'] == helpers[str(folder/'controls'/'linux_job.py')]
             and rc['inputs'] == inputs and rc['expected_outputs'] == outputs
             and all(rq[k] == rc[k] for k in ('cwd','command','inputs','expected_outputs','policy',
                                                'runner_sha256','started_utc','executable'))
             and all(doc[k] is False for doc in (rq,rc) for k in FLAGS), 'request mismatch')
        protected.update(Path(k).name for k in [*inputs,*outputs])
        if j == 5 and name == RACE:
            admission = parse(tree[str(path.parent/'admission.json')].data)
            need(rc['status'] == 'admission_refused' and rc['exit_code'] is None and 'leader' not in rc
                 and not rc.get('outputs') and set(ev) == {'request.json','admission.json'}
                 and rc['failure'] == 'RuntimeError: insufficient measured headroom for cap plus reserve'
                 and result['failure'] == 'command failed: '+str(folder/path.parent)
                 and rc['policy']['rss_cap_bytes'] == 12*2**30 and rc['policy']['reserve_bytes'] == 7*2**30
                 and admission['effective_headroom_bytes'] == 18657292288 < 19*2**30,
                 'wrong admission refusal')
        else:
            need(rc['status'] == 'command_passed_not_proof_accepted' and rc['exit_code'] == 0
                 and rc['failure'] is None and rc['outputs'] == {k:objects[Path(k).name] for k in outputs}
                 and {'request.json','admission.json','command.log','samples.jsonl','final-memory.json'} <= ev.keys(),
                 'unsuccessful command')
            if j == 5:
                need(all(markers[unit][k] == v for k,v in ref.items())
                     and markers[unit]['resource_policy'] == rc['policy'], 'fresh receipt mismatch')
    need(receipts == {k for k in tree if k.startswith('evidence/') and k.endswith('/receipt.json')},
         'unaccounted command')
    selected = {m+'.vo':objects[m+'.vo'] for m in copied if m+'.vo' not in protected
                and audited.get(m+'.vo') == (objects[m+'.vo'],pins[m])}
    need(len(selected) == count, 'wrong number of exact duplicates')
    return objects,selected


def inspect(dirs, saved, action):
    """Check every publication before the first change. Keep the audit read-only."""
    fd = dirs[AUDIT]
    prior,docs = publication(AUDIT)
    audited = audit(prior,docs)
    live,objects = archive.scan_fd(fd,objects=True)
    checked = history_times(prior,live,'check',None if saved is None else saved['checked'])
    need(objects == {leaf:pair[0] for leaf,pair in audited.items()}, 'changed kernel objects')
    del live
    copies = {} if saved is None else dict(saved['copies'])
    times = {} if saved is None else dict(saved['times'])
    pending = {}
    for name in TARGETS:
        tree,docs = publication(name)
        expected,candidates = review(name,tree,docs,prior,audited)
        prior = tree
        if name not in dirs:
            continue
        actual,objects = archive.scan_fd(dirs[name],objects=True)
        times[name] = history_times(tree,actual,action,None if saved is None else times[name])
        if saved is not None:
            check_rows(copies[name],candidates)
        need((objects if saved is None else {**candidates, **objects}) == expected,
             'missing or changed input or original output')
        work = pending[name] = []
        rows = {}
        for leaf,key in sorted(candidates.items()):
            _,rows[leaf],sig = compare(dirs[name],fd,leaf,key,None if saved is None else copies[name][leaf])
            need((sig is not None) == (leaf in objects), 'working inventory changed')
            if (action == 'retire' and sig is not None) or (action in ('restore','check') and sig is None):
                work.append(leaf)
        need(sum(r[3] for r in rows.values()) == EXPECTED[name][4], 'unexpected byte total')
        copies[name] = rows
        del actual
    return dict(schema=1,audit=AUDIT,pins=PINS,checked=checked,copies=copies,times=times,**FLAGS),pending


def attached(dirs):
    for name,fd in dirs.items():
        with directory(BASE/name) as now:
            need(os.path.samestat(os.fstat(now),os.fstat(fd)), 'replaced directory')


def execute(action, checksum=None, apply=False, only=None):
    need(action in ('plan','retire','restore') and (only is None or only in TARGETS)
         and (not (checksum or apply or only) if action == 'plan'
              else isinstance(checksum,str) and SHA256.fullmatch(checksum)), 'invalid request')
    with ExitStack() as stack:
        parent = stack.enter_context(directory(DEFAULT_LOCK.parent))
        lock = stack.enter_context(os.fdopen(os.open(DEFAULT_LOCK.name,archive.READ,dir_fd=parent),'rb'))
        metadata(os.fstat(lock.fileno()))
        fcntl.flock(lock,fcntl.LOCK_EX | fcntl.LOCK_NB)
        native = stack.enter_context(directory(BASE))
        fcntl.flock(native,fcntl.LOCK_EX | fcntl.LOCK_NB)
        dirs = {n:stack.enter_context(directory(BASE/n))
                for n in (AUDIT,*TARGETS) if n == AUDIT or only is None or only == n}
        stats = [os.fstat(fd) for fd in [native,*dirs.values()]]
        need(len({s.st_ino for s in stats}) == len(stats) and len({s.st_dev for s in stats}) == 1,
             'aliased builds or different filesystems')
        saved = None if action == 'plan' else parse(committed(INDEX,checksum))
        if saved is not None:
            need(saved['times'].keys() == saved['copies'].keys() == set(TARGETS),'wrong roster')
        index,pending = inspect(dirs,saved,action)
        attached(dirs)
        if action == 'plan':
            return index
        need(digest(encode(index)+b'\n') == checksum, 'different recovery plan')
        attrs = [index['copies'][n][leaf] for n,work in pending.items() for leaf in work]
        if apply:
            if action == 'retire':
                for mode,stamp in {r[1]:r[2] for r in attrs}.items():
                    roundtrip(native,mode,stamp)
            elif attrs:
                space = os.fstatvfs(native)
                need(sum((r[3]+space.f_frsize-1)//space.f_frsize for r in attrs) < space.f_bavail
                     and len(attrs) < space.f_favail, 'insufficient restore space')
            for name,work in pending.items():
                attached(dirs)
                change(name,dirs[name],native,dirs[AUDIT],index['copies'][name],work,
                       index['times'][name]['root_ns'],action == 'retire')
            final,remaining = inspect(dirs,saved,'retire' if action == 'retire' else 'check')
            attached(dirs)
            need(final == index and not any(remaining.values()), 'incomplete change')
        return dict(action=action,applied=apply,only=only,sha256=checksum,
                    changes={n:len(work) for n,work in pending.items()},
                    bytes=sum(r[3] for r in attrs),**FLAGS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=('plan','retire','restore'))
    parser.add_argument('--sha256')
    parser.add_argument('--only',choices=TARGETS)
    parser.add_argument('--apply',action='store_true')
    args = parser.parse_args()
    sys.stdout.buffer.write(encode(execute(args.action,args.sha256,args.apply,args.only))+b'\n')
