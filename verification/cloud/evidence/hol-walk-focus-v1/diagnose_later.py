#!/usr/bin/env python3
"""Guarded diagnostics for the Boolean DAG walks and installation guards, rows 138–144.
Rows 138–141 use no prerequisite proofs, only exact HOL declarations.

Supervised replay only with --execute. No registration or proof acceptance.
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
EQUALITY=DIR.parent/'hol-eq-next'/'diagnose_batched.py'
FROZEN=DIR.parent/'hol-rows-111-166-v3'
def validate_tools():
    for path,expected in [
        (EQUALITY,'815e384a63d55f867125727cf3bf9593bff19c96d55b49752c30c547f7254bb2'),
        (CORE,'2149cf967c1000ca7cee87920cbe169a4cc90349574ec9d04c4b9271ea33ac84'),
        (FAST,'a092681986c2643f0845c287e73605341bbdda05eac8356ad29f23e65c6c7974')]:
        if sha256(path.read_bytes()).hexdigest()!=expected:
            raise ValueError('changed diagnostic '+str(path))
validate_tools()
sys.path.insert(0,str(CORE.parent))
import diagnose_core as base
from diagnose_core import arithmetic,diag,digest,exclusive_json,ext,lanes,sha,src,fast,key_of,is_proof,bindings,guarded_proof
src.require(Path(base.__file__).resolve()==CORE and Path(fast.__file__).resolve()==FAST,'wrong tool path')
sys.path.insert(0,str(EQUALITY.parent))
import diagnose_batched as eq
src.require(Path(eq.__file__).resolve()==EQUALITY,'wrong equality selector')
UNITS={
 138:'Source_bool_dag_memo',139:'Source_cached_resolution_walk',
 140:'Source_cached_parameter_cutoff',141:'Source_cached_parameter_walk',
 142:'Source_split_checks',143:'Source_cached_install_guards',144:'Source_cached_guard_frames'
}
EDGES={
 138:((),(),(),(),('138_3','138_4'),(),('138_5',),()),
 139:((),('138_2','138_7','138_8'),('138_1','139_2'),('139_1','139_3')),
 140:((),('140_1',),('140_2',),('138_2','138_7','140_3')),
 141:(('138_2','138_8','140_4'),('138_1','140_3','141_1')),
 142:((),(),('142_2',),('142_1','142_2','142_3'),('142_3',)),
 143:((),(),('139_4','141_2'),('139_4','141_2'),('143_3','143_4'),
      ('142_1','143_1','143_3'),('142_2','143_1','143_4'),('142_1','142_2','143_1','143_5')),
 144:(('142_1',),('142_2',),('143_1','143_3','144_1'),('143_1','143_4','144_2'),
      ('142_3','144_2'),('142_3','144_1','144_2'))
}
STAGED={
 138:'9284f65256c4e9fd57f8c8576848b554aa68315b169c30413bd9234152e7040d',
 139:'3fbda5d8cd62af1d63e2955787379fdc4d36d5a0647f986b6b27f022fb34d300',
 140:'b240b00150106dc6d43978a075715d091df604c415a4e14f27ab6d24a0baa911',
 141:'f09225424df881d4aeae8c51580470a153b8127ee886dd33816995b35cdb70b6',
 142:'4a9c9e1ff397fb81685aeb24c3d168d3f34b0638540ff170db167a36afde041f',
 143:'17f7f1edf1f4a12ed3891d49209dd71c12ecf7ea4274362418c472de47efaff5',
 144:'a637bc325d416b60222e0fa8efa89afc47c0768faac87c24e7c368513fda4a34'
}
PINS={
 'memo':'b22cdfc4e5fe3b6305bfeb1dcfd21d45200911bedd2de69dc0ef17a61edcd4c5',
 'params':'8618f04e823ea445b8dd3d0aee5a5d6979348bbce35cbae0d4e7b042ecf52b16',
 'resolve':'a76a8a8c5a9ce1b10960ca57f006f1991b5afae8f4202b7caf8faa358f20380a',
 'walk':'3b76a0bf91722641239bdd01a004ac80c57ffc4625ab6e49a12385e35e07cab4',
 'split':'394632be36af115efaab684fdbfadb380bb1bbaef5b112eeb6ade862c4401286',
 'sweep':'f5983fd8bffaee81cf4fffd841b0ae13c5ca59dbd9f301da2d98f6f8a0d98289',
 'all':'1a6a74a7e239a234c4ac34eced1e0318c8f7c72bb2553245b1b070f30697d41c'
}

def ranges(entries,providers,pins):
    result=[]
    claimed=set()
    for u,start,stop in entries:
        lines=diag.provider(u,providers,pins).splitlines(True)
        coverage={(u,i) for i in range(start,stop+1)}
        src.require(0<start<=stop<=len(lines) and claimed.isdisjoint(coverage),'bad range '+u)
        section=''.join(lines[start-1:stop])
        src.require(section.startswith('let ') and section.rstrip().endswith(';;'),'incomplete range '+str((u,start,stop)))
        result.append((u,start,section))
        claimed.update(coverage)
    return result
ROOTS=[('Con_leche',211,214),('Con_leche',244,249),('Con_leche',453,467)]
PARAMS=[('Source_parameters',8,24)]
RESOLVE=[
    ('Con_leche',219,219),('Con_leche',224,225),('Con_leche',234,239),
    ('Con_leche',566,577),('Con_leche',585,588),('Con_leche',614,615),
    ('Con_leche',640,646),('Con_leche',658,664),('Con_leche',667,667),
    ('Con_leche',691,692),('Con_leche',702,706),('Con_leche',711,714),('Con_leche',716,717),
    ('Source_literals',4,4),('Source_table_records',7,8),('Source_table_records',33,34),
    ('Source_indexed_env',9,16),('Source_indexed_env',28,29),('Source_indexed_env',32,39),('Source_indexed_env',56,62),
    ('Source_declaration_checks',15,30)]
SPLIT=[
    ('Source_defeq_body',13,13),('Source_quick',31,33),('Source_declaration_checks',12,75),
    ('Source_declaration_checks',89,99),('Source_declaration_checks',103,107),
    ('Source_indexed_literal_guards',20,23),('Source_indexed_literal_guards',32,35),
    ('Source_cached_control',33,36),('Source_cached_control',52,69),
    ('Source_cached_invariant',50,52),('Source_cached_invariant',60,68)]

ROOT_SPLIT=[('Con_leche',211,214),('Con_leche',244,249),('Con_leche',453,467),('Con_leche',566,577),
 ('Con_leche',585,588),('Con_leche',614,615),('Con_leche',640,646),('Con_leche',658,664),
 ('Con_leche',667,667),('Con_leche',711,714),('Level_compare',5,16),('Source_inference',15,28),
 ('Source_inference',31,31),('Con_leche',216,226),('Con_leche',229,239),('Con_leche',691,692),
 ('Con_leche',702,706),('Con_leche',716,717),('Level_compare',17,81),('Source_syntax',38,59),
 ('Source_literals',4,61),('Source_inference',29,30),('Source_inference',32,41),
 ('Source_inference',44,49),('Source_inference',57,59),('Source_inference',61,61),
 ('Source_quick',9,11),('Source_major',13,16),('Source_lambda',123,126),('Source_parameters',8,24),
 ('Source_defeq_body',13,13),('Source_quick',31,33),('Source_declaration_checks',12,75),
 ('Source_declaration_checks',89,99),('Source_declaration_checks',103,107)]
CASES={'memo':(138,), 'params':(138,140,141), 'resolve':(138,139),
       'walk':(138,139,140,141), 'split':(142,), 'sweep':(138,139,140,141,142),
       'all':(138,139,140,141,142,143,144)}
WIDE_EXT=[('Source_table_records',7,8),('Source_table_records',33,34),
          ('Source_indexed_env',9,16),('Source_indexed_env',28,29),('Source_indexed_env',32,39),
          ('Source_indexed_env',56,62)]
def prerequisites(providers,files,pins,idx):
    if 143 in idx:
        return eq.prerequisites(providers,files,pins,[])+ranges(SPLIT,providers,pins)
    if 142 in idx:
        return ranges(ROOT_SPLIT+(WIDE_EXT if 139 in idx else []),providers,pins)
    return ranges(ROOTS+(RESOLVE if 139 in idx else [])+(PARAMS if 140 in idx else []),providers,pins)

def prepare_common():
    pins,helper,_=arithmetic.prepare(diag.ROOT,False)
    for path in [Path(__file__),CORE,EQUALITY,*(Path(m.__file__) for m in
                 (fast,diag,src,diag.chain,diag.reads,diag.s2,lanes,ext,ext.knot))]:
        pins[str(path.resolve())]=sha(path)
    core=src.read(diag.ROOT/'hol-linux-core-build-v3/hol_fast_inlined.ml',diag.CORE_SHA,pins).decode()
    rows,_,providers=diag.source_plan(pins)
    external={u for row in rows[110:144] for u in row['dependency_units']}-{r['unit'] for r in rows}
    prior=sorted({r['unit'] for r in rows[:110]}|external)
    plan,files,_,opens=ext.extension(prior+[ext.knot.ARITH_UNIT,ext.knot.TERMINAL],pins,144)
    for i,u in UNITS.items():
        row=plan['ordered_sources'][i-111]
        meta=row['source']
        src.require(row['unit']==u and row['order']==i and len(row['expected_exports'])==len(EDGES[i])
                    and len(row['type_bindings'])==2*int(i==142) and digest(files[u.lower()+'.ml'])==meta.get('staged_sha256',meta['sha256']),
                    'changed active source '+u)
        src.require(opens[u]==[],'changed opens '+u)
        filename=u.lower()+'.ml'
        src.require(files[filename]==src.read(FROZEN/filename,STAGED[i],pins),'wrong frozen source '+u)
    return rows,providers,plan,files,pins,helper,core


def select(case,source,pins,candidates=None):
    rows,providers,plan,files=source[:4]
    indices=CASES[case]
    wanted={i:tuple(range(1,len(EDGES[i])+1)) for i in indices}
    src.require(set(STAGED)==set(EDGES)==set(UNITS),'incomplete source map')
    chosen={}
    for directory in candidates or ():
        changed=set()
        for i in wanted:
            path=directory/(UNITS[i].lower()+'.ml')
            if not path.is_file():continue
            src.require(i not in chosen,'conflicting candidates '+UNITS[i])
            chosen[i]=path
            changed.add(i)
        src.require(changed,'unused candidate folder '+str(directory))
    defaults,actual,targets,changed,proofs={},{},[],[],[]
    for i in indices:
        u=UNITS[i]
        filename=u.lower()+'.ml'
        original=text=files[filename].decode()
        src.require(digest(files[filename])==STAGED[i],'wrong staged source '+u)
        if i in chosen:
            path=chosen[i]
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
    retained={actual[k][0] for k in changed if k in keys and is_proof(actual[k][2])}
    src.require(retained=={UNITS[i] for i in chosen},'no changed candidate proof retained')
    pre=fast.trim(prerequisites(providers,files,pins,indices),required)
    post=[actual[k] for k in keys]
    src.require(set(keys)==set(defaults) and targets==proofs,'incomplete selected unit')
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
               candidate_inputs={UNITS[i]:pins[str(p)] for i,p in chosen.items()},
               proof_acceptance=False,full_port_complete=False)
    return pre,post,trial,opens


def assemble(case,source,trace=True,candidates=None,independent=True):
    src.require(independent and trace,'guarded trace required')
    rows,providers,plan,files,pins,helper,core=source
    pins=pins.copy()
    pre,post,trial,opens=select(case,source,pins,candidates)
    diag.check_names([(u,n,t,{*opens.get(u,[]),u}) for u,n,t in pre+post],core,helper.decode(),'')
    return render_units(plan,pre,post,trial,opens,helper,pins)


def render_units(plan,pre,post,trial,opens,helper,pins):
    independent=trace=True
    events=[]
    before=[diag.OBSERVE,lanes.TRACE]
    before.extend(diag.instrument(u,n,t,events,trace) for u,n,t in pre)
    # These units need no set support. Keep the observer's arithmetic dependency.
    units={'hol_knot_arithmetic':helper,'core_prerequisites':'\n'.join(before).encode()}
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
                src.require(slots and [owner+'.'+k for k,(owner,_) in active.items()]==trial['targets'],
                            'incomplete independent case')
                header.append('let () = if not (List.for_all (function Some _ -> true | None -> false) ['+
                              ';'.join(slots)+']) then failwith "incomplete core diagnosis";;')
            header.append(diag.ENDS)
        units[u.lower()]=('\n'.join(header)+'\n').encode()
        emitted.add(u)
    src.require(len(events)==len(set(events)) and len(active)==len(trial['targets']),
                'unexpected duplicate or missing event')
    trial.update(independent=independent,diagnostic_slots=active,events=events,trace=trace,prerequisite_proofs=units['core_prerequisites'].count(
        b'chained_check "')+len(trial['prerequisite_exports']))
    return pins,units,trial


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--case',choices=CASES,default='sweep')
    ap.add_argument('--candidates',type=Path,action='append',default=[],help='disjoint staged candidate directories')
    ap.add_argument('--trace',action='store_true',default=True,help='always required in this driver')
    ap.add_argument('--independent',action='store_true',default=True,help='always required in this driver')
    ap.add_argument('--execute',action='store_true')
    args=ap.parse_args()
    candidate=tuple(p.resolve(strict=True) for p in args.candidates)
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
