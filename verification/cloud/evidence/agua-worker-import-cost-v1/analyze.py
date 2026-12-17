"""Source-only comparison. Read a fixed plan, completed receipts and a few .v files.
Print a JSON summary. No proof commands or evidence writes.
"""
from pathlib import Path
from hashlib import sha256
from statistics import median
from types import SimpleNamespace
import json,sys,re
if not __debug__: raise ValueError('cannot disable checks')
OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[3]
C=ROOT/'verification/cloud'
A=Path('/workspace/.proof-native/agua-worker-rules-audit-v1')
E=C/'evidence'/A.name
T='AguaLPendingTempList'
AF=T+'After'
CASES={T+'PiMove': ['Frontier','FrontierReset'],T+'ScratchIwList':['RomCopy'],AF+'PiCopy':['Cells']}
def digest(b):return sha256(b).hexdigest()
def match(p,h,limit=5000000):
    assert p.resolve(strict=True)==p and 0<p.stat().st_size<=limit,p
    b=p.read_bytes()
    assert digest(b)==h,p
    return b
def source(n):
    return match(A/(n+'.v'),modules[n]['sha256'],50000).decode()
match(C/'rocq_dependencies.py','e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c')
sys.path.insert(0,str(C))
from rocq_dependencies import uncomment, imports
from rocq_incremental import validate_plan
delta=json.loads(match(E/'delta.json','27f22d855e3ff65413c1c1091381ae21e3c1cbf7114e69822771a469b6428a62'))
plan=json.loads(match(A/'source-plan.json',delta['plan_sha256']))
modules=plan['modules']
order=plan['order']
assert len(order)==6345 and len(plan['targets'])==24
adj=json.loads(match(A/'dependency-adjacency.json','bb365d4a5086cdfe1600311862778510cb5f6fac0b89d510f02c4cf8f569efc1'))
assert adj['imports']=={n:v['imports'] for n,v in modules.items()}
assert sum(map(len,adj['imports'].values()))==86788
queries=json.loads(match(E/'queries.json','c4c3c83afee8196ccbc06e75ebb7ab0aff1ae38bf7a56a0063db9ad3fd938c94'))
assert queries['names']==sum(map(len,queries['queries'].values()))==618
assert modules[queries['report']]['sha256']==queries['report_sha256']
assert set(modules[queries['report']]['imports'])==set(queries['queries']) and len(queries['queries'])==177
with (E/'driver.log').open('rb') as f:
    raw=b''.join(f.readline() for _ in range(6189))
assert digest(raw)=='cacfb1cd6b88c55e950d0f6dfca7806fab6e368a5e703e009da74cc0b8d23a7a'
compiled_order=json.loads(match(A/'coqdep.json','ae6b543ac27080dff0ce4b4937a06a26650ab9527d4bcb40834ec63cc5e79ecf'))['order']
assert len(compiled_order)==len(order) and set(compiled_order)==set(order)
states={}
for i,line in enumerate(raw.decode().splitlines()):
    m=re.fullmatch(str(i+1)+r'/6345 (\w+): (.+)',line)
    assert m and m[1]==compiled_order[i]
    states[m[1]]=m[2]
def reach(tbl):
    validate_plan(dict(plan,modules=tbl),{n:v['sha256'] for n,v in tbl.items()})
    paths={}
    for i,n in enumerate(order):
        p=1<<i
        for k in tbl[n]['imports']:p|=paths[k]
        paths[n]=p
    return paths
def empty(parent,req):
    return not any(re.search(r'\b'+re.escape(x)+r'\b',parent) for x in req)
def header(name,src):
    matches=list(re.finditer(r'From\s+ConLeche\s+Require\s+Import\s+([\w\s]+)\.(?=\s)',src))
    assert len(matches)==1
    return matches[0]
def revision(n,src):
    h=header(n,src)
    names=[AF+x for x in CASES[n]]
    a,b=h.span(1)
    part=src[a:b]
    for name in names:
        assert part.split().count(name)==1
        part=re.sub(r' '+name+r'\b','',part)
    new=src[:a]+part+src[b:]
    if n==AF+'PiCopy':
        before=AF+'Cells.low_read'
        after='AguaLArenaPoolCopy0Memory.pool_read_low'
        assert new.count(before)==1 and 'AguaLArenaPoolCopy0Memory' in part.split()
        assert 'Proof.' in new.split('Theorem copy ',1)[1].split(before)[0]
        new=new.replace(before,after)
        def shape(src,key,var):
            m=re.search(r'Lemma '+key+r' m '+var+r' : ([^.]+)\.',src)
            return re.sub(r'\s+','',re.sub(r'\b'+var+r'\b','x',m[1]))
        assert shape(source(AF+'Cells'),'low_read','x')==shape(source('AguaLArenaPoolCopy0Memory'),'pool_read_low','address')=='Ux<1099511627776->poolReadmx=readWordm(tier00)x'
    assert empty(uncomment(new),names)
    assert imports(SimpleNamespace(read_text=lambda:new))==sorted(set(modules[n]['imports'])-set(names))
    return new
def measured(n):
    marker=A/'compiled'/(n+'.json')
    assert marker.stat().st_size<100000
    record=json.loads(marker.read_bytes())
    assert record['module']==n and record['kind']=='compiled' and record['source_sha256']==modules[n]['sha256']
    assert sorted(record['dependencies'])==modules[n]['imports']
    receipt=Path(record['receipt'])
    assert receipt.parent.parent==A/'evidence'
    r=json.loads(match(receipt,record['receipt_sha256'],100000))
    assert r['command'][-1]==n+'.v' and '-time' in r['command']
    assert r['status']=='command_passed_not_proof_accepted' and r['exit_code']==0
    assert r['inputs'][str(A/(n+'.v'))]==record['source_sha256']
    assert r['outputs'][str(A/(n+'.vo'))]==record['object_sha256']
    for dep,item in record['dependencies'].items():
        assert r['inputs'][str(A/(dep+'.vo'))]==item['object_sha256']
    data=match(receipt.parent/'command.log',r['evidence_files']['command.log'],200000).decode()
    imports=re.findall(r'(?m)^Chars (\d+) - (\d+) \[From~ConLeche~Require~Import.*\] ([0-9.]+) secs \(([0-9.]+)u,([0-9.]+)s\)',data)
    assert len(imports)==1,n
    start,end,elapsed,user,system=imports[0]
    text=source(n)
    assert header(n,text).group(0)==text.encode()[int(start):int(end)].decode()
    return dict(name=n,closure=original[n].bit_count(),imports=len(modules[n]['imports']),seconds=float(elapsed),
                user=float(user),system=float(system),total=r['elapsed_seconds'],
                peak_mib=round(r['sampled_peak_group_rss_bytes']/2**20),receipt=record['receipt_sha256'])
def stats(rows):
    return {k:[min(v),median(v),max(v)] for k in ['seconds','peak_mib','closure','imports']
            for v in [[x[k] for x in rows]]}|dict(samples=len(rows),total_import=round(sum(x['seconds'] for x in rows),3))
original=reach(modules)
def main():
    observed=[measured(n) for n in compiled_order[6063:6189] if n.startswith(T) and states[n]=='compiled']
    heavy=stats([r for r in observed if r['closure']>=6000])
    light=stats([r for r in observed if 3300<=r['closure']<=3600])
    comparison=round(heavy['seconds'][1]-light['seconds'][1],3)
    updates=modules.copy()
    report={}
    for n in CASES:
        assert states[n].startswith('blocked by ')
        assert n in queries['queries'] and not (A/'compiled'/(n+'.json')).exists()
        src=source(n)
        assert modules[n]['imports']==imports(A/(n+'.v'))
        proposal=revision(n,src)
        req=imports(SimpleNamespace(read_text=lambda:proposal))
        updates[n]=dict(modules[n],imports=req,sha256=digest(proposal.encode()))
        report[n]=dict(status=states[n],prior_sha256=modules[n]['sha256'],proposed_sha256=updates[n]['sha256'],
                      removed=sorted(set(modules[n]['imports'])-set(req)),queries=queries['queries'][n])
    revised=reach(updates)
    affected={n:[original[n].bit_count(),revised[n].bit_count()] for n in order if original[n]!=revised[n]}
    assert original[queries['report']]==revised[queries['report']]
    assert all(row['sha256']==updates[n]['sha256'] for n,row in modules.items() if n not in CASES)
    assert all(revised[n]&original[n]==revised[n] for n in order)
    assert all(states.get(n)!='compiled' for n in affected)
    overlap={}
    for suffix in ['Scratch','Direct','RomCopy','RomPaths']:
        n=AF+suffix
        roots=[k for k in modules[n]['imports'] if not any(original[k]&original[p]==original[k] for p in modules[n]['imports'] if p!=k)]
        overlap[n]={k:original[k].bit_count() for k in roots}
    result=dict(plan=delta['plan_sha256'],samples=observed,heavy=heavy,light=light,closure_exclusive_roots=overlap,
                median_gap_seconds=comparison,estimated_seconds_three=round(3*comparison,2),candidate=report,
                changed_closures=affected,total_modules=len(revised),total_targets=len(plan['targets']),
                direct_edges=sum(len(v['imports']) for v in updates.values()),queries=queries['names'],
                full_port_complete=False,proof_acceptance=False)
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
