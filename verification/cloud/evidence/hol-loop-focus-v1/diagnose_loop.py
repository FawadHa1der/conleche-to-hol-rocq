#!/usr/bin/env python3
"""Focused row 127 diagnostics. No registration or acceptance.

Default --case fuel checks only the projection fuel family. Use --case loop for
the first seven exports. The structural wrapper is left to complete replay.
--execute requires exactly the same preflight as a full core diagnostic.
"""
import argparse
import json
from pathlib import Path
import re
import sys
import tempfile
from hashlib import sha256
DIR=Path(__file__).resolve().parent
CORE=DIR.parent/'hol-123-next'/'diagnose_core.py'
FAST=DIR.parent/'hol-beyond-110'/'future'/'diagnose_hol_114_116.py'
def validate_tools():
    for path,expected in [
        (CORE,'2149cf967c1000ca7cee87920cbe169a4cc90349574ec9d04c4b9271ea33ac84'),
        (FAST,'a092681986c2643f0845c287e73605341bbdda05eac8356ad29f23e65c6c7974')]:
        if sha256(path.read_bytes()).hexdigest()!=expected:
            raise ValueError('changed diagnostic '+str(path))
validate_tools()
sys.path.insert(0,str(CORE.parent))
import diagnose_core as base
from diagnose_core import arithmetic,diag,digest,exclusive_json,ext,lanes,sha,src,fast,key_of,is_proof,bindings,guarded_proof
src.require(Path(base.__file__).resolve()==CORE and Path(fast.__file__).resolve()==FAST,'wrong tool path')
UNITS={**base.UNITS,114:fast.ROWS[114],127:'Source_cached_core_loop'}
SHAPES={**base.SHAPES,114:10,127:8}
CASES={case:{127:tuple(range(1,n+1))} for case,n in [('fuel',3),('projection',4),('step',5),('loop',7)]}
EDGES={127:((),('127_1',),('127_1',),('127_2','127_3'),('127_4',),('127_5',),('127_6',),('127_7',))}
PINS={
"fuel":"62bea29bfc510ebd04a9dc960f9d723f87f0e04805105148b2da958415285d8d",
"projection":"100277c8e25f8a46ae25bca7b798d073545c49d6de8801240c42906809cbe558",
"step":"7c2cfbef05520e014489fb7d538f183b60bbc9e8ad714e2d6ed1c0587096c7da",
"loop":"fc52f619133d9f0b546d4a922ec93c75fe937e168373516ce57adefe606a502b"
}

def prerequisites(providers,files,pins,indices):
    if indices==[127]:
        pieces=diag.prerequisites(providers,pins)
        u='Source_cached_bulk_step_joins'
        lines=diag.provider(u,providers,pins).splitlines(True)
        code=''.join(lines[13:25])
        src.require(code.startswith('let SOURCE_FUEL_RUNS_THREE = prove') and code.rstrip().endswith(';;'),'truncated fuel join')
        return pieces+[(u,14,code)]
    pieces=base.prerequisites(providers,files,pins,indices)
    used={(u,n+j) for u,n,t in pieces for j in range(len(t.splitlines()))}
    for u,a,b in [('Source_whnf_loop',16,16),('Source_cached_inference_operations',16,17),('Source_io_let',13,17)]:
        lines=diag.provider(u,providers,pins).splitlines(True)
        code=''.join(lines[a-1:b])
        covered={(u,i) for i in range(a,b+1)}
        src.require(code.startswith('let ') and code.rstrip().endswith(';;') and used.isdisjoint(covered),'invalid extra range '+u)
        pieces.append((u,a,code))
        used.update(covered)
    return pieces

def prepare_common():
    pins,helper,_=arithmetic.prepare(diag.ROOT,False)
    for path in [Path(__file__),CORE,*(Path(m.__file__) for m in
                 (fast,diag,src,diag.chain,diag.reads,diag.s2,lanes,ext,ext.knot))]:
        pins[str(path.resolve())]=sha(path)
    core=src.read(diag.ROOT/'hol-linux-core-build-v3/hol_fast_inlined.ml',diag.CORE_SHA,pins).decode()
    rows,_,providers=diag.source_plan(pins)
    external={u for row in rows[110:127] for u in row['dependency_units']}-{r['unit'] for r in rows}
    prior=sorted({r['unit'] for r in rows[:110]}|external)
    plan,files,_,opens=ext.extension(prior+[ext.knot.ARITH_UNIT,ext.knot.TERMINAL],pins,127)
    for i,u in UNITS.items():
        row=plan['ordered_sources'][i-111]
        meta=row['source']
        src.require(row['unit']==u and row['order']==i and len(row['expected_exports'])==SHAPES[i]
                    and len(row['type_bindings'])==int(i==112) and digest(files[u.lower()+'.ml'])==meta.get('staged_sha256',meta['sha256']),
                    'changed active source '+u)
        allowed={111:[ext.SUPPORT[1],ext.SUPPORT[3]],121:[ext.knot.ARITH_UNIT],124:[ext.knot.ARITH_UNIT]}
        src.require(opens[u]==allowed.get(i,[]),'changed opens '+u)
    return rows,providers,plan,files,pins,helper,core


def select(case,source,pins,candidates=None):
    rows,providers,plan,files=source[:4]
    wanted=CASES[case]
    indices=sorted(UNITS)
    defaults,actual,targets,changed,proofs={},{},[],[],[]
    for i in indices:
        u=UNITS[i]
        filename=u.lower()+'.ml'
        original=text=files[filename].decode()
        if candidates and i in wanted and (candidates/filename).is_file():
            path=candidates/filename
            text=src.read(path,sha(path),pins).decode()
        baseline=bindings(rows[i-1],original,plan,original)
        variant=bindings(rows[i-1],text,plan,original)
        src.require(list(baseline)==list(variant) and defaults.keys().isdisjoint(baseline),
                    'renamed or ambiguous binding '+u)
        if i==114:
            required='SOURCE_CACHED_CORE_RUN_LOCAL'
            baseline=variant={required:baseline[required]}
        if case=='fuel' and i!=127:
            continue
        if case=='fuel' and i==127:
            baseline={k:v for k,v in baseline.items() if is_proof(v[2])}
            variant={k:v for k,v in variant.items() if is_proof(v[2])}
        defaults.update(baseline)
        actual.update(variant)
        changed.extend(key for key in baseline if baseline[key][2]!=variant[key][2])
        names=[key for key in baseline if is_proof(baseline[key][2])]
        proofs.extend(names)
        targets.extend(names[n-1] for n in wanted.get(i,()))
    required=fast.trim(list(defaults.values()),[defaults[k] for k in targets])
    keys=[key_of(t) for _,_,t in required]
    src.require(set(targets)<=set(keys),'missing selected proof')
    src.require(not candidates or set(changed)&set(keys),'no changed candidate proof retained')
    pre=fast.trim(prerequisites(providers,files,pins,[127] if case=='fuel' else indices),required)
    post=[actual[k] for k in keys]
    src.require('SOURCE_CACHED_MEMO_CORE' not in keys,'structural wrapper in isolated case')
    # Candidates never select extra dependencies, including in sequential mode.
    slots={key:f'{i}_{j}' for i in EDGES for j,key in enumerate(
        (e['local_name'] for e in plan['expected_exact_exports'] if e['unit']==UNITS[i]),1)}
    visible=set()
    for key in keys:
        if key in slots:
            refs=set(re.findall(src.IDENT,src.LITERAL.sub(' ',actual[key][2])))
            deps=[k for k in slots if k!=key and k in refs]
            row,index=map(int,slots[key].split('_'))
            src.require(set(deps)<=visible and tuple(slots[k] for k in deps)==EDGES[row][index-1],
                        'changed dependency list '+key)
            visible.add(key)
    src.require(visible==set(targets),'unrequested diagnostic branch')
    owners={k:u for u,_,t in pre+post for k in src.ml_names(src.LITERAL.sub(' ',t))}
    opens={rows[i-1]['unit']:rows[i-1]['dependencies']['current_source_open_order'] for i in indices}
    for u,n,t in post:
        refs=set(re.findall(src.IDENT,src.LITERAL.sub(' ',t)))
        absent=sorted(k for k in refs&owners.keys() if owners[k] not in {*opens[u],u})
        src.require(not absent,f'{u}:{n} missing source opens {absent}')
    signature=digest(json.dumps(pre+required,separators=(',',':')).encode())
    src.require(PINS.get(case)==signature,'changed selection '+case+' '+signature)
    trial=dict(case=case,targets=[actual[k][0]+'.'+k for k in targets],
               omitted=[k for k in proofs if k not in keys],
               prerequisite_exports=[k for k in keys if k in proofs and k not in targets],
               replacements=[k for k in changed if k in keys],prerequisite_sha256=signature,
               inputs={UNITS[i]:digest(files[UNITS[i].lower()+'.ml']) for i in indices},
               proof_acceptance=False,full_port_complete=False)
    return pre,post,trial,opens


def assemble(case,source,trace=False,candidates=None,independent=False):
    rows,providers,plan,files,pins,helper,core=source
    pins=pins.copy()
    pre,post,trial,opens=select(case,source,pins,candidates)
    support=files['hol_knot_sets.ml']
    cache=files['hol_knot_cache_arithmetic.ml']
    diag.check_names([(u,n,t,{*opens.get(u,[]),u}) for u,n,t in pre+post],
                     core,helper.decode(),(support+cache).decode())
    events=[]
    before=[diag.OBSERVE]
    if trace:
        before.append(lanes.TRACE)
    before.extend(diag.instrument(u,n,t,events,trace) for u,n,t in pre)
    before.append(diag.MARKER % ('TRY','SET_SUPPORT'))
    events.append('SET_SUPPORT')
    units={'hol_knot_arithmetic':helper,'core_prerequisites':'\n'.join(before).encode(),
           'hol_knot_sets':support,'hol_knot_cache_arithmetic':cache}
    emitted=set()
    graph={}
    for i in EDGES:
        keys=[k['local_name'] for k in plan['expected_exact_exports'] if k['unit']==UNITS[i]]
        for j,(key,parents) in enumerate(zip(keys,EDGES[i],strict=True),1):
            graph[key]=(UNITS[i],str(i)+'_'+str(j),parents)
    active={}
    sequence=list(dict.fromkeys(u for u,n,t in post))
    for u in sequence:
        header=['open Hol_fast;;','open Core_prerequisites;;']
        if not emitted:
            header.append(diag.MARKER % ('OK','SET_SUPPORT'))
        if u==UNITS[111]:
            header+=['open Hol_knot_sets;;','open Hol_knot_cache_arithmetic;;']
        if u in (UNITS[121],UNITS[124]):
            header.append('open Hol_knot_arithmetic;;')
        header+=['open '+v+';;' for v in opens[u] if v in emitted]
        for v,n,t in post:
            if v!=u:continue
            q=src.QUOTED.match(t)
            if independent and q and q[1] in graph:
                block=guarded_proof(v,n,t,q,graph,active,events,trace)
                header.append(block)
            else:
                header.append(diag.instrument(v,n,t,events,trace))
        if u==sequence[-1]:
            if independent:
                slots=[(u0+'.' if u0!=u else '')+'core_result_'+i for u0,i in active.values()]
                src.require(slots,'empty independent case')
                header.append('let () = if not (List.for_all (function Some _ -> true | None -> false) ['+
                              ';'.join(slots)+']) then failwith "incomplete core diagnosis";;')
            header.append(diag.ENDS)
        units[u.lower()]=('\n'.join(header)+'\n').encode()
        emitted.add(u)
    trial.update(independent=independent,diagnostic_slots=active,events=events,trace=trace,prerequisite_proofs=units['core_prerequisites'].count(
        b'chained_check "')+len(trial['prerequisite_exports']))
    return pins,units,trial


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--case',choices=CASES,default='fuel')
    ap.add_argument('--candidates',type=Path)
    ap.add_argument('--trace',action='store_true')
    ap.add_argument('--independent',action='store_true')
    ap.add_argument('--execute',action='store_true')
    args=ap.parse_args()
    candidate=args.candidates.resolve(strict=True) if args.candidates else None
    pins,units,trial=assemble(args.case,prepare_common(),args.trace,candidate,args.independent)
    print(json.dumps(dict(case=args.case,trace=args.trace,independent=args.independent,
                          targets=len(trial['targets']),prerequisite_proofs=trial['prerequisite_proofs'],
                          events=len(trial['events']),replacements=trial['replacements'],inputs=len(pins),
                          modules=len(units),proof_acceptance=False,full_port_complete=False)),flush=True)
    if not args.execute:return
    build=Path(tempfile.mkdtemp(dir=DIR))
    print(build,flush=True)
    for name in ('home','tmp'):
        (build/name).mkdir()
    for name,data in units.items():
        path=build/(name+'.ml')
        path.write_bytes(data)
        pins[str(path)]=sha(path)
    exclusive_json(build/'trial.json',trial)
    pins[str(build/'trial.json')]=sha(build/'trial.json')
    try:
        lines=arithmetic.run_trial(diag.ROOT,build,pins,list(units))
    except SystemExit:
        logs=sorted((build/'evidence').glob('*/command.log'),key=lambda p:p.stat().st_mtime_ns)
        if logs:
            lines=logs[-1].read_text(errors='replace').splitlines()
            for line in lines:
                if line.startswith(('B113_FAIL ','B113_BLOCKED ')):
                    print(line,flush=True)
            print(diag.failure_hint(lines),flush=True)
        raise
    diag.check_trace(lines,trial['events'])
    print('Selected diagnostics passed. Full replay and registration still required.')


if __name__=='__main__':
    main()
