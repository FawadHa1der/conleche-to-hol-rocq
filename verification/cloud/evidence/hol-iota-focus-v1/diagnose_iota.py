#!/usr/bin/env python3
"""Exact-statement diagnostics for cached iota rows 120–122, without registration.

Source preparation only by default. The supervised --execute path always uses a
fresh scratch directory and the arithmetic runner's normal limits.
"""
import argparse
import json
from pathlib import Path
import re
import sys
import tempfile
DIR=Path(__file__).resolve().parent
sys.path.append(str(DIR.parent/'hol-beyond-110'/'future'))
import diagnose_hol_114_116 as fast
from diagnose_hol_114_116 import arithmetic,diag,digest,exclusive_json,ext,lanes,sha,src

UNITS={111:diag.TARGETS[0],115:fast.ROWS[115],120:'Source_cached_iota_certificates',
       121:'Source_cached_iota_inputs',122:'Source_cached_iota_fire'}
SHAPES={111:12,115:6,120:9,121:9,122:6}
CASES={'120-head':{120:(1,2,3,4,5)},'120':{120:tuple(range(1,10))},
       '121':{121:tuple(range(1,10))},'122-head':{120:(),121:(),122:(1,3,5)},
       'both':{120:tuple(range(1,10)),121:tuple(range(1,10))},
       'all':{120:tuple(range(1,10)),121:tuple(range(1,10)),122:tuple(range(1,7))}}
PINS={
 '120-head':'f53da0fd7fd981d632eedfcda6137c50173f67ff173b8ed81289296fc5f25cdc',
 '120':'77efe6cf2b870cda82554e270f703503441b5de2ca34fce393c7639188e42068',
 '121':'39c1d19fab09978390ffc38f1aead09fc4591b7c7757f7d4e07d5ef49303fb99',
 '122-head':'335dfc92cf6d9cbb494d26295d2578f709a9582263ba98f42fa21945f185c190',
 'both':'a7b2922ef99882c5c6d940bd5552920307556ea0b6d7d7b8da5df3c00dce41c4',
 'all':'96153e8905093b41ac2f14c62c97a417195a6a32e3f0218fbe20216daeb7156a',
}
EDGES = {
 120:((),('120_1',),(),('120_3',),(),('120_4','120_5'),('120_6',),('120_6','120_7'),('120_8',)),
 121:((),('121_1',),(),('121_3',),(),('121_5',),('121_6',),('121_7',),('121_4',)),
 122:((),('121_8',),(),('120_3','120_9','121_9','122_3'),('120_3','122_3'),('122_1','122_2','122_4','122_5')),
}
FRAME={
 'Level_compare':[(168,170)],
 'Source_syntax':[(129,134),(136,141),(143,148),(174,185)],
 'Source_io':[(12,14)],
 'Source_io_app':[(13,17)],
 'Source_list_inst':[(69,105)],
 'Source_bulk_instantiation':[(7,60)],
 'Source_cached_call_composition':[(14,20),(45,56)],
 'Source_cached_bulk_step_joins':[(14,25)],
 'Plain_rule':[(20,23)],
 'Source_shift_iota_lists':[(8,14)],
}
FIRE={
 'Source_iota':[(92,97)],
 'Source_fuel_run_composition':[(14,16),(20,24)],
 'Source_parameters':[(8,24)],
 'Source_constants':[(34,35)],
 'Source_value_scope':[(6,10),(43,46)],
 'Source_projection_run':[(8,15)],
 'Source_rule_scope':[(8,12),(16,65)],
 'Source_cached_constant_reads':[(12,15),(24,32),(52,67)],
 'Source_cached_constant_backing':[(9,28),(45,67)],
 'Source_cached_constant_effects':[(11,18),(49,56)],
}


def prepare_common():
    pins,helper,_=arithmetic.prepare(diag.ROOT,False)
    for path in [Path(__file__),*(Path(m.__file__) for m in
                 (fast,diag,src,diag.chain,diag.reads,diag.s2,lanes,ext,ext.knot))]:
        pins[str(path.resolve())]=sha(path)
    core=src.read(diag.ROOT/'hol-linux-core-build-v3/hol_fast_inlined.ml',diag.CORE_SHA,pins).decode()
    rows,_,providers=diag.source_plan(pins)
    external={u for row in rows[110:122] for u in row['dependency_units']}-{r['unit'] for r in rows}
    prior=sorted({r['unit'] for r in rows[:110]}|external)
    plan,files,_,opens=ext.extension(prior+[ext.knot.ARITH_UNIT,ext.knot.TERMINAL],pins,122)
    for i,u in UNITS.items():
        row=plan['ordered_sources'][i-111]
        meta=row['source']
        src.require(row['unit']==u and row['order']==i and len(row['expected_exports'])==SHAPES[i]
                    and not row['type_bindings'] and digest(files[u.lower()+'.ml'])==meta.get('staged_sha256',meta['sha256']),
                    'changed active source '+u)
        allowed={111:[ext.SUPPORT[1],ext.SUPPORT[3]],121:[ext.knot.ARITH_UNIT]}
        src.require(opens[u]==allowed.get(i,[]),'changed opens '+u)
    return rows,providers,plan,files,pins,helper,core


def bindings(row,text,plan,original):
    u=row['unit']
    diag.target_source(row,original,text)
    for flag,field in ((True,'expected_exact_exports'),(False,'expected_exact_declaration_bindings')):
        expected=[(b['local_name'],b['quotation']) for b in plan[field] if b['unit']==u]
        got=[(m[1],m[3]) for m in src.QUOTED.finditer(text) if m[2].startswith('prove')==flag]
        src.require(got==expected,'changed exact statement '+u)
    start=text.index('let ')
    span=text[start:text.index('let '+u.lower()+'_theorems')]
    result={}
    for key,a,b,line in diag.split(span):
        q=src.QUOTED.match(span[a:b])
        src.require(q and key==q[1] and key not in result,'unrecognized binding '+u)
        result[key]=(u,line+text.count('\n',0,start),span[a:b])
    src.require(list(result)==[m[1] for m in src.QUOTED.finditer(text)],'missing bindings '+u)
    return result


def prerequisites(providers,files,pins,fire):
    pieces=fast.prerequisites('115',providers,files,pins)
    used={(u,n+j) for u,n,t in pieces for j in range(len(t.splitlines()))}
    for u,spans in (FRAME|(FIRE if fire else {})).items():
        lines=diag.provider(u,providers,pins).splitlines(True)
        for a,b in spans:
            next_lines={(u,j) for j in range(a,b+1)}
            code=''.join(lines[a-1:b])
            src.require(0<a<=b<=len(lines) and used.isdisjoint(next_lines) and code.startswith('let ')
                        and code.rstrip().endswith(';;'),'overlapping or truncated range '+u)
            pieces.append((u,a,code))
            used.update(next_lines)
    return pieces


def select(case,source,pins,candidates=None):
    rows,providers,plan,files=source[:4]
    wanted=CASES[case]
    indices=([111] if 120 in wanted else []) + [115]+sorted(wanted)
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
        defaults.update(baseline)
        actual.update(variant)
        changed.extend(key for key in baseline if baseline[key][2]!=variant[key][2])
        names=[key for key in baseline if src.QUOTED.match(baseline[key][2])[2].startswith('prove')]
        proofs.extend(names)
        targets.extend(names[n-1] for n in wanted.get(i,()))
    required=fast.trim(list(defaults.values()),[defaults[k] for k in targets])
    keys=[src.QUOTED.match(t)[1] for _,_,t in required]
    src.require(set(targets)<=set(keys),'missing selected proof')
    src.require(not candidates or set(changed)&set(keys),'no changed candidate proof retained')
    pre=fast.trim(prerequisites(providers,files,pins,122 in wanted),required)
    post=[actual[k] for k in keys]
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
    units={'hol_knot_arithmetic':helper,'iota_prerequisites':'\n'.join(before).encode(),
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
        header=['open Hol_fast;;','open Iota_prerequisites;;']
        if not emitted:
            header.append(diag.MARKER % ('OK','SET_SUPPORT'))
        if u==UNITS[111]:
            header+=['open Hol_knot_sets;;','open Hol_knot_cache_arithmetic;;']
        if u==UNITS[121]:
            header.append('open Hol_knot_arithmetic;;')
        header+=['open '+v+';;' for v in opens[u] if v in emitted]
        for v,n,t in post:
            if v!=u:continue
            q=src.QUOTED.match(t)
            if independent and q[1] in graph:
                block=guarded_proof(v,n,t,q,graph,active,events,trace)
                header.append(block)
            else:
                header.append(diag.instrument(v,n,t,events,trace))
        if u==sequence[-1]:
            if independent:
                slots=[(u0+'.' if u0!=u else '')+'iota_result_'+i for u0,i in active.values()]
                src.require(slots,'empty independent case')
                header.append('let () = if not (List.for_all (function Some _ -> true | None -> false) ['+
                              ';'.join(slots)+']) then failwith "incomplete iota diagnosis";;')
            header.append(diag.ENDS)
        units[u.lower()]=('\n'.join(header)+'\n').encode()
        emitted.add(u)
    trial.update(independent=independent,diagnostic_slots=active,events=events,trace=trace,prerequisite_proofs=units['iota_prerequisites'].count(
        b'chained_check "')+len(trial['prerequisite_exports']))
    return pins,units,trial


def guarded_proof(unit,n,text,q,graph,active,events,trace):
    """Enclose the proof and separate conclusion check, never the declarations."""
    key=q[1]
    owner,i,parents=graph[key]
    refs=set(re.findall(src.IDENT,src.LITERAL.sub(' ',text)))
    deps=[k for k in graph if k!=key and k in refs]
    src.require(owner==unit and key not in active and all(k in active for k in deps)
                and tuple(active[k][1] for k in deps)==parents,'changed dependency list '+key)
    tag=f'{unit}:{n}:{key}'
    events.append(tag)
    proof=lanes.instrument(text,unit.lower()+'.ml',n) if trace else text
    src.require(proof.endswith(';;') and src.QUOTED.findall(proof)==src.QUOTED.findall(text),
                'changed traced proof '+tag)
    result=['let iota_result_'+i+' =']
    if deps:
        variables=[(active[k][0]+'.' if active[k][0]!=unit else '')+'iota_result_'+active[k][1] for k in deps]
        result.append('  match ('+', '.join(variables)+') with')
        result.append('  | ('+', '.join('Some '+k for k in deps)+') ->')
    result+=['    (Printf.printf "\\nB113_TRY '+tag+'\\n%!";',
             '     try','       '+proof[:-2]+' in',
             f'       let () = chained_check "{tag}" `{q[3]}` {key} in',
             '       Some '+key,
             '     with Failure message ->',
             '       Printf.printf "\\nB113_FAIL '+tag+' %S\\n%!" message; None)']
    if deps:
        result.append('  | _ -> Printf.printf "\\nB113_BLOCKED '+tag+'\\n%!"; None')
    active[key]=(owner,i)
    return '\n'.join(result)+';;'


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--case',choices=CASES,default='120')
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
