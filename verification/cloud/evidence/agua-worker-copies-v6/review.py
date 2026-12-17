"""Read the published Rocq records for this fixed storage proposal. No live trees."""
from pathlib import Path
import io
import json
import tarfile
import re

import rocq_startup_copies as copies
import rocq_diagnostic_archive as retry
import rocq_focus_inputs as focus
from rocq_diagnostic_archive import digest, encode, need, parse, read_path

E = Path('verification/cloud/evidence')
C = E.parent
N = '/workspace/.proof-native/'
ARCHIVED_DRIVER = '3c5a45df48bc8c52a7a7c701a441f76273c8227c9e80c66f6c8cc532f7933f20'
PIN = '6f60399a0c8e05381e6db681c5cb67159ae4d16874b2ace0971af1bee47462ea'
W = tuple('agua-worker-rules-audit-v'+str(i) for i in range(1,6))
S = tuple('x64-rom-store-prefix-v'+str(i) for i in range(1,5))
H = 'agua-worker-rule-histories-v1'
X = 'x64-rom-check-a-prefix-v1'
Y = 'x64-rom-check-a-prefix-v2'
TARGET = (*W[:-1], *S[:-1])
CHAIN = (*W,H,*S,X,Y)
DIRECT = {**dict(zip(W,(*W[1:],H))), **dict(zip(S,(*S[1:],X)))}
SUCCESS = (W[-1],H,S[-1],Y)
RETAIN = {
    W[-1]:'c947936b47cff738349c29d6f2c4dec12b0889afcb929bde49705a62a5736aad',
    H:'4659298c95f44625d49b56d64281514561c52756b01e81be24cc90104bc4020a',
    S[-1]:'6151d1db26ff07ba9475adabbe23a14ec6ac8b2e8e264419d698582001bc5412',
    Y:'24887b0c74b6c70539a7c62e5c5ff156215eaad6a2894d4265e5c1c4ae6dd978',
    X:'37b110c04500e286876728f1e653af3234abc7e78a3eeefc53e616e30d044453',
}
TAIL = focus.Case('x64-rom-pair-report-v7','x64-rom-tail-focus-v1','X64RomVectorTail',1691,
    '7c3cbd6a5b37626f8b0182f2a8927db49686fec062ad3f9946c4ebebb2a6d847',
    'eda71003db7cd39c4aa1cbeeb62d08a9c2c02389849446117b0960f14736fff7')
TOOLS = {
    'rocq_startup_copies':'e1c8060b11691c7d4db3803a2ec12c0269fce1370fbbaa134c6bf612d840c677',
    'rocq_diagnostic_archive':'47264c3bc2b378be7a8ca8e1d754ea4d45661799348c1770f7d44e1df2cd21f4',
    'rocq_timeout':'fe3e9cbbab2c321d073380152ff576bbf3da77660c4826b4c6a66d246182875c',
    'rocq_focus_inputs':'102f5cc6320c52809edd308c1d0abd2f9d0b7db458fce6e51746c668c91e1ae0',
    'restore_rocq_origins':'e75ad8f659875fa91adfa94b88100e9ceabe007b6973eb7eb52bb54a7271c4ec',
    'rocq_incremental':'6f25778b83cfbf8b22d8f8698d522ef9386efd714aac4f94bac8b81046d9c21a',
}
def doc(p):
    return parse(p.read_bytes())


def no_overlap(objects, paths):
    hits = set(objects).intersection(paths)
    need(not hits, 'direct consumer or new retirement overlap: '+str(sorted(hits)[:2]))


def inventory():
    for name,h in TOOLS.items():
        read_path(C/(name+'.py'),h)
    proposed = parse(read_path(copies.MANIFESTS/(PIN+'.json'),PIN))
    need(tuple(sorted(proposed)) == TARGET and len(set(proposed.values())) == len(TARGET), 'roster')
    reserved = {copies.origins.STARTUP,copies.origins.QUEUE,copies.origins.ORDERED,
                *copies.origins.AUDIT_ORIGINS}
    for roster in copies.BATCHES.values():
        reserved.update(roster)
    other = []
    for path in sorted(copies.MANIFESTS.glob('*.json')):
        m = parse(read_path(path,path.stem))
        if path.stem == PIN:
            need(m == proposed, 'installed proposal')
            continue
        reserved.update(m)
        other.append(path.stem)
    no_overlap(TARGET,reserved)
    for n,h in proposed.items():
        need(copies.RETRY_NAME.fullmatch(n) and copies.SHA256.fullmatch(h), 'name or hash')
    selectors = sorted(set(C.glob('rocq_*copies.py')) | {C/p for p in [
         'rocq_cold_cache.py','rocq_staged_sources.py','rocq_audit_objects.py','restore_rocq_origins.py']})
    for p in selectors:
        source = p.read_text()
        need(not any(word in source for word in ('agua-worker-rules-audit','x64-rom-store-prefix')),
             'check new storage selector '+str(p))
    starts,matched,focused = 0,{},set()
    for path in sorted(E.glob('*/driver-start.json')):
        launch = doc(path)
        argv = launch.get('argv',[])
        starts += 1
        if any(str(item).endswith('/rocq_focus.py') for item in argv):
            focused.add(path.parent.name)
        for name in TARGET:
            if name not in str(launch) or path.parent.name == name:
                continue
            need(path.parent.name == DIRECT[name] and name not in matched
                 and [argv[k+1] for k,v in enumerate(argv) if v == '--origin'] == [N+name],
                 'new consumer of '+name+': '+str(path))
            matched[name] = path.parent.name
    need(set(matched) == set(TARGET) and focused == {case.focus for case in (*focus.CASES,TAIL)},
         'new or missing driver or focus')
    return proposed, dict(other_manifests=other,selectors=[p.name for p in selectors],
                          launches=starts,immediate=matched)


def closed(name,tree):
    report,names,log_key = {
        Y:('X64AlignedCheckAAssumptions',41,'command_log_sha256'),
        W[-1]:('AguaLWorkerRulesAssumptions',618,'command_log_sha256'),
        H:('AguaLPendingRuleHistories',44,'log_sha256'),
        S[-1]:('X64AlignedStoreAssumptions',39,'command_log_sha256'),
    }[name]
    d=doc(E/name/('closed-queries.json' if name==H else 'closed-'+report+'.json'))
    if name==H:
        need(d['module']==report and d['closed']==len(d['groups'])==1
             and len(set(d['groups'][0]))==len(d['groups'][0])==names, 'histories')
    else:
        need(d['report']==report and d['closed'] is True and d['names']==names, 'reports')
    m=parse(tree['compiled/'+report+'.json'].data)
    receipt=parse(tree[m['receipt'].removeprefix(N+name+'/')].data)
    need(m['receipt_sha256']==d['receipt_sha256']
         and receipt['evidence_files']['command.log']==d[log_key], 'closed log or receipt')
    return dict(report=report,names=names,receipt=m['receipt_sha256'])


def published(name, base, sha, sizes):
    directory = E/name
    packed = read_path(directory/'build.retry.xz',sha)
    found,tree = retry.decode(base,retry.V4,packed)
    need(found==name,'retry identity')
    counts = retry.validate(name,tree)
    archive = dict(counts, archive_sha256=sha,base_sha256=retry.V4,archive_bytes=len(packed))
    need(doc(directory/'archive.json')==archive
         and doc(directory/'verify.json')==dict(archive, compared=True, restored=False),'archive summary '+name)
    row,identity = (parse(tree[p].data) for p in ('result.json','identity.json'))
    exitcode = int(name not in SUCCESS)
    launch,exit = doc(directory/'driver-start.json'),doc(directory/'driver-exit.json')
    terminal = doc(directory/'terminal-tool-return.json')
    need(exit['exit_code']==exitcode==terminal['result']['exit_code'] and exit['signal'] is None
         and exit['wait_status']==256*exitcode and bool(counts['failed'])==bool(exitcode)
         and exit['result_sha256']==digest(tree['result.json'].data)
         and exit['launch_sha256']==digest((directory/'driver-start.json').read_bytes())
         and exit['log_sha256']==digest((directory/'driver.log').read_bytes())
         and launch['driver_sha256']==identity['driver_sha256']==ARCHIVED_DRIVER==digest(tree['controls/rocq_incremental.py'].data),
         'terminal result '+name)
    checks = doc(directory/'check-origins.log')
    need(checks['origins']==[dict(origin=N+name,plan_modules=counts['modules'],
         copied_original_compiles=counts['reused'],verified_successful_compiles=counts['new']+counts['reused'],
         missing_success_markers=counts['failed']+counts['blocked'])] and checks['proof_job_run'] is False,
         'origin inventory '+name)
    if counts['new']:
        p = directory/'new-compiler-outputs.tar.gz'
        h = (directory/(p.name+'.sha256')).read_text().split()[0]
        with tarfile.open(fileobj=io.BytesIO(read_path(p,h)),mode='r:gz') as tar:
            actual={}
            for member in tar:
                need(member.isfile() and member.name not in actual, 'object namespace')
                value=digest(tar.extractfile(member).read())
                actual[member.name]=value
                need(sizes.setdefault(value,member.size)==member.size, 'size mismatch')
            need(actual=={name+'/'+n+'.vo': parse(tree['compiled/'+n+'.json'].data)['object_sha256']
                          for n in row['compiled_modules']},'original object archive '+name)
    return tree,row,identity,counts


def review():
    proposal,scope=inventory()
    _,base=retry.read_base(read_path(E/'agua-pending-erec-suffix-v4/build.tar.gz',retry.V4))
    focus_rows=[]
    for case in (*focus.CASES, TAIL):
        original=focus.origin_data(case,base)
        no_overlap(TARGET,(case.origin,))
        focus_rows.append(focus.audit(case,focus.focus_files(case),original))
    selected,protected,markers,summary,receipts,sizes = {},set(),{}, {},{},{}
    reports,origins={},{}
    for name in CHAIN:
        tree,row,identity,counts=published(name,base,{**proposal,**RETAIN}[name],sizes)
        prefix=N+name+'/'
        item=dict(commands=counts['commands'],failed=counts['failed'],blocked=counts['blocked'],
                  local_compiles=counts['new'],reused=counts['reused'],result=digest(tree['result.json'].data))
        if name in SUCCESS:
            reports[name]=closed(name,tree)
        summary[name]=item
        for ref in row['commands']:
            command=parse(tree[ref['receipt'].removeprefix(prefix)].data)
            dependencies={p for p in (*command['inputs'],*command['expected_outputs']) if p.endswith('.vo')}
            protected.update(dependencies)
            receipts[ref['receipt']]=(ref['receipt_sha256'],dependencies)
        own={n+'.vo' for n in row['compiled_modules']}
        for leaf in own:
            need(prefix+leaf in protected,'original output missing from receipts')
        current={}
        for n in row['compiled_modules']+row['reused_modules']:
            leaf='compiled/'+n+'.json'
            entry=tree[leaf].data
            marker=parse(entry)
            ref=marker.get('original_compile_receipt') or {
                'receipt':marker['receipt'],'receipt_sha256':marker['receipt_sha256']}
            info=(marker['source_sha256'],marker['object_sha256'],ref,marker['dependencies'])
            origins[marker['object_sha256']]=ref['receipt'].removeprefix(N).split('/')[0]
            if marker['kind']=='reused_successful_linux_compile':
                source=marker['origin_marker']
                if name not in (W[0],S[0]):
                    need(markers[source['path']]==(source['sha256'],info),'lineage '+name+' '+n)
            if any(ref['receipt'].startswith(N+trial+'/') for trial in TARGET):
                need(receipts[ref['receipt']][0]==ref['receipt_sha256'],'original command reference')
            current[prefix+leaf]=(digest(entry),info)
        markers=current
        if name in TARGET:
            available=copies.select(name,tree,batch='main-closed',reviewed=TARGET)
            need(available==copies.select(name,tree,batch=None,reviewed=TARGET),'cross-directory reference')
            independent={n+'.vo': parse(tree['compiled/'+n+'.json'].data)['object_sha256']
                         for n in row['reused_modules'] if prefix+n+'.vo' not in protected}
            need(available==independent and not (available.keys() & own),'independent candidate roster')
            selected.update({prefix+obj:sha for obj,sha in available.items()})
            item.update(candidate_count=len(available),candidate_map_sha256=digest(encode(available)),
                        protected_reuses=len(row['reused_modules'])-len(available))
        direct={o['path']+'/' for o in identity['origins']}
        referenced=selected.keys() & row['origin_metadata_and_artifact_hashes'].keys()
        need(all(path.rsplit('/',1)[0]+'/' in direct and
                 row['origin_metadata_and_artifact_hashes'][path]==selected[path] for path in referenced),
             'nonparent or changed object in historical origin inventory')
        item['direct_origin_snapshot_overlap']=len(referenced)
        if name in SUCCESS:
            for trial in (W[:-1] if name in (W[-1],H) else S[:-1]):
                root=N+trial+'/'
                for p,h in selected.items():
                    if p.startswith(root):
                        need(current[prefix+'compiled/'+p[len(root):-3]+'.json'][1][1]==h,
                             'absent from retained successor')
        del tree,row,identity
    no_overlap(selected,protected)
    return dict(scope=scope,manifest_sha256=PIN,trials=summary,closed=reports,focus=focus_rows,
         commands=len(receipts),protected_paths=len(protected),overlap=0,
         candidates=len(selected),unique_objects=len(set(selected.values())),
         complete_selection_sha256=digest(encode(selected)),live_inspection=False,
         proof_job_run=False,**retry.FLAGS),selected,sizes,origins


if __name__=='__main__':
    report,_,_,_=review()
    print(json.dumps(report,indent=2,sort_keys=True))
