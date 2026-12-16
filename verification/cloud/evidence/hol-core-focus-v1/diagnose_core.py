#!/usr/bin/env python3
"""Exact-statement diagnostics for iota and core rows 123–126, without registration.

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

UNITS={111:diag.TARGETS[0],112:diag.TARGETS[1],115:fast.ROWS[115],116:fast.ROWS[116],
       117:'Source_cached_fabrication',118:'Source_cached_projection_reduction',
       119:'Source_cached_major_rescue',120:'Source_cached_iota_certificates',
       121:'Source_cached_iota_inputs',122:'Source_cached_iota_fire',
       123:'Source_cached_iota_selected',124:'Source_cached_iota_run',
       125:'Source_beta_chained_normalization',126:'Source_cached_core_spine'}
SHAPES={111:12,112:3,115:6,116:11,117:4,118:6,119:9,120:9,121:9,122:6,123:3,124:5,125:9,126:7}
ALL={i:tuple(range(1,SHAPES[i]+1)) for i in (123,124,125,126)}
CASES={'selected':{123:(1,)},'123':{123:ALL[123]},
       '124-head':{123:(),124:(1,2,3)},'iota':{123:ALL[123],124:ALL[124]},
       '125':{125:ALL[125]},'through-beta':{i:ALL[i] for i in (123,124,125)},
       'all':ALL.copy()}
PINS={
 'selected':'ee832382eac790d1bc5d146b9568738f7abaf366e4619554adbcd07bebf54b19',
 '123':'09de7c99101d07d48773980cb5d87e5d8d74c94789d23708a36a8313a04769d5',
 '124-head':'0e739cfe55501200a519350b42875f905381567951936140b277e9ddc01fb13f',
 'iota':'00c807329224fb0d68085427b14a9d7d8433fcb28912c8056111bddf8b512206',
 '125':'197d13c3355a411e04d58742b4858f6f97a37f317677c82d7dcdbac215ed113b',
 'through-beta':'f3008e0108e90105ada1a059fb249d5d3b7f72bbf6f64df8302c2641c69157fd',
 'all':'a0869c99b2ff2e502530d3df16ba7a520a20c8bdfbd1ab42011b61bb68c07456',
}
EDGES={
 123:((),('123_1',),('123_2',)),
 124:((),('124_1',),(),('123_2','123_3','124_3'),('124_4',)),
 125:((),(),('125_1',),('125_2',),('125_3','125_4'),('125_5',),('125_4',),('125_6','125_7'),('125_8',)),
 126:(('124_2',),(),('125_4',),('125_4',),('125_4','126_2'),(),
      ('124_5','125_6','125_8','126_1','126_3','126_4','126_5','126_6')),
}
MAJOR={
    'Source_syntax':[(106,106)],
    'Source_major':[(107,110)],
    'Source_nest_context':[(12,13)],
    'Source_nest_syntax':[(7,9)],
    'Source_table_records':[(9,28)],
    'Source_indexed_env':[(17,25),(40,41),(85,92)],
    'Source_indexed_literal_guards':[(11,19),(28,31)],
    'Source_literal_sound':[(184,192)],
    'Source_bulk_syntax':[(23,27)],
    'Source_shift_calls':[(21,25)],
    'Source_projection_fields':[(24,26)],
    'Source_projection_select':[(7,25),(37,46)],
    'Source_major_branches':[(5,43)],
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


SELECTED={
 'Source_rule_scope':[(13,15)],
 'Source_cached_constant_reads':[(20,23),(42,51),(87,114)],
 'Source_cached_constant_backing':[(37,44),(76,83)],
 'Source_cached_constant_effects':[(30,48),(65,72)],
 'Source_iota_facts':[(7,49)],
 'Source_shift_iota_prepared':[(8,13),(21,30)],
}
RUN={'Source_shift_iota_run':[(7,13)]}
SPINE={'Source_io':[(15,19)]}
# Previously checked exact source declaration of const_value.
ADDED_DIGEST='1043fea1246a8c81ee208c0bb1d3b0e6bb930f382d6a43822fc9c5e311dd64c2'


def prepare_common():
    pins,helper,_=arithmetic.prepare(diag.ROOT,False)
    for path in [Path(__file__),*(Path(m.__file__) for m in
                 (fast,diag,src,diag.chain,diag.reads,diag.s2,lanes,ext,ext.knot))]:
        pins[str(path.resolve())]=sha(path)
    core=src.read(diag.ROOT/'hol-linux-core-build-v3/hol_fast_inlined.ml',diag.CORE_SHA,pins).decode()
    rows,_,providers=diag.source_plan(pins)
    external={u for row in rows[110:126] for u in row['dependency_units']}-{r['unit'] for r in rows}
    prior=sorted({r['unit'] for r in rows[:110]}|external)
    plan,files,_,opens=ext.extension(prior+[ext.knot.ARITH_UNIT,ext.knot.TERMINAL],pins,126)
    for i,u in UNITS.items():
        row=plan['ordered_sources'][i-111]
        meta=row['source']
        src.require(row['unit']==u and row['order']==i and len(row['expected_exports'])==SHAPES[i]
                    and len(row['type_bindings'])==int(i==112) and digest(files[u.lower()+'.ml'])==meta.get('staged_sha256',meta['sha256']),
                    'changed active source '+u)
        allowed={111:[ext.SUPPORT[1],ext.SUPPORT[3]],121:[ext.knot.ARITH_UNIT],124:[ext.knot.ARITH_UNIT]}
        src.require(opens[u]==allowed.get(i,[]),'changed opens '+u)
    return rows,providers,plan,files,pins,helper,core


def bindings(row,text,plan,original):
    u=row['unit']
    diag.target_source(row,original,text)
    for flag,field in ((True,'expected_exact_exports'),(False,'expected_exact_declaration_bindings')):
        expected=[(b['local_name'],b['quotation']) for b in plan[field] if b['unit']==u]
        got=[(m[1],m[3]) for m in src.QUOTED.finditer(text) if m[2].startswith('prove')==flag]
        src.require(got==expected,'changed exact statement '+u)
    types=[r['quotation'] for r in plan['expected_type_bindings'] if r['unit']==u]
    src.require([m[2] for m in src.DATATYPE.findall(text)]==types,'changed exact datatype '+u)
    start=text.index('let ')
    span=text[start:text.index('let '+u.lower()+'_theorems')]
    result={}
    for key,a,b,line in diag.split(span):
        q=src.QUOTED.match(span[a:b]) or src.DATATYPE.match(span[a:b])
        src.require(q and key==q[1] and key not in result,'unrecognized binding '+u)
        result[key]=(u,line+text.count('\n',0,start),span[a:b])
    src.require(list(result)==[m[1] for m in src.DATATYPE.finditer(text)]+[m[1] for m in src.QUOTED.finditer(text)],'missing bindings '+u)
    return result


def prerequisites(providers,files,pins,indices):
    pieces=fast.prerequisites('116' if 119 in indices else '115',providers,files,pins)
    used={(u,n+j) for u,n,t in pieces for j in range(len(t.splitlines()))}
    ranges=[FRAME]
    if 119 in indices:
        ranges.append(MAJOR)
    if 122 in indices:
        ranges.extend([FIRE,SELECTED])
    if 124 in indices:
        ranges.append(RUN)
    if 126 in indices:
        ranges.append(SPINE)
    for table in ranges:
        for u,spans in table.items():
            lines=diag.provider(u,providers,pins).splitlines(True)
            for a,b in spans:
                next_lines={(u,j) for j in range(a,b+1)}
                if 119 in indices and (u,a,b)==('Source_fuel_run_composition',20,24):
                    src.require(next_lines<=used,'missing monotonicity binding')
                    continue
                code=''.join(lines[a-1:b])
                src.require(0<a<=b<=len(lines) and used.isdisjoint(next_lines) and code.startswith('let ')
                            and code.rstrip().endswith(';;'),'overlapping or truncated range '+u)
                if (u,a)==('Source_value_scope',6):
                    value=''.join(diag.provider('Con_leche',providers,pins).splitlines(True)[672:679]).rstrip()
                    src.require(digest(value.encode())==ADDED_DIGEST and
                                value.startswith('let const_value = new_recursive_definition constant_info_RECURSION'),
                                'changed const_value definition')
                    src.require(not any(('Con_leche',line) in used for line in range(673,680)),
                                'duplicated const_value definition')
                    pieces.append(('Con_leche',673,value))
                    used.update(('Con_leche',line) for line in range(673,680))
                pieces.append((u,a,code))
                used.update(next_lines)
    return pieces


def key_of(t):
    return (src.QUOTED.match(t) or src.DATATYPE.match(t))[1]


def is_proof(t):
    match=src.QUOTED.match(t)
    return match and match[2].startswith('prove')


def select(case,source,pins,candidates=None):
    rows,providers,plan,files=source[:4]
    wanted=CASES[case]
    indices={111,*wanted}
    if 123 in wanted:
        indices.update([115,120,121,122])
    if 124 in wanted:
        indices.update([116,117,118,119])
    if 125 in wanted:
        indices.add(112)
    indices=sorted(indices)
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
        names=[key for key in baseline if is_proof(baseline[key][2])]
        proofs.extend(names)
        targets.extend(names[n-1] for n in wanted.get(i,()))
    required=fast.trim(list(defaults.values()),[defaults[k] for k in targets])
    keys=[key_of(t) for _,_,t in required]
    src.require(set(targets)<=set(keys),'missing selected proof')
    src.require(not candidates or set(changed)&set(keys),'no changed candidate proof retained')
    pre=fast.trim(prerequisites(providers,files,pins,indices),required)
    post=[actual[k] for k in keys]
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
    result=['let core_result_'+i+' =']
    if deps:
        variables=[(active[k][0]+'.' if active[k][0]!=unit else '')+'core_result_'+active[k][1] for k in deps]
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
    ap.add_argument('--case',choices=CASES,default='123')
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
