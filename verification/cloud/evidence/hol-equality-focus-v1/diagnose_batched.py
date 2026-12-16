#!/usr/bin/env python3
"""Batch the exact guarded equality proofs at rows 134, 135, 136.1–4 and 137.1.
The memo wrapper (136.5) needs a separate structural-knot replay.
No placeholder declarations, assumptions or admissions are inserted.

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
UNITS={i:base.UNITS[i] for i in (111,115,116,118,119,121,124)}
UNITS.update({113:diag.TARGETS[2],114:fast.ROWS[114],
              128:'Source_cached_lambda_equality',129:'Source_cached_quick_equality',
              130:'Source_cached_delta_step',131:'Source_cached_delta_loops',
              132:'Source_cached_eta_equality',133:'Source_cached_structural_equality'})
SHAPES={**base.SHAPES,113:8,114:10,128:8,129:6,130:8,131:6,132:3,133:9}
UNITS.update({134:'Source_indexed_fast_prop',135:'Source_cached_proposition_equality',
              136:'Source_cached_equality_body',137:'Source_actual_cached_knot'})
SHAPES.update({134:10,135:2,136:5,137:6})
PRIOR_EDGES={
 128:((),(),(),(),('128_2',),('128_5',),(),('128_1','128_3','128_4','128_6','128_7')),
 129:((),('128_1',),('128_8','129_2'),(),(),()),
 130:((),(),('129_3',),('130_2','130_3'),('130_2','130_3'),(),('130_2','130_3','130_6'),
      ('129_6','130_1','130_2','130_3','130_4','130_5','130_7')),
 131:((),(),('129_5','130_2','130_8','131_1','131_2'),(),
      ('130_2','130_8','131_1','131_4'),('131_5',)),
 132:((),(),('128_2','132_2')),
 133:((),(),(),(),('133_4',),(),('133_1','133_2','133_3','133_5','133_6'),
      ('133_2','133_3','133_6'),('133_2','133_7','133_8'))
}
EDGES={
 134:((),('134_1',),('134_2',),('134_3',),('134_4',),('134_5',),('134_5','134_6'),('134_7',),('134_8',),()),
 135:((),('134_9',)),
 136:((),(),('136_2',),('135_1','135_2','136_1','136_3'),('136_4',)),
 137:((),('136_5','137_1'),('136_5','137_2'),('137_3',),('137_3',),('137_3',))
}
def closure(*roots):
    all_nodes=set()
    def visit(row,n):
        if (row,n) in all_nodes:return
        for parent in EDGES[row][n-1]:visit(*map(int,parent.split('_')))
        all_nodes.add((row,n))
    for root in roots:
        if isinstance(root,int):
            for n in range(1,len(EDGES[root])+1): visit(root,n)
        else:visit(*root)
    return {row:tuple(n for u,n in sorted(all_nodes) if u==row) for row in sorted({i for i,_ in all_nodes})}

CASES={
 'fast':closure(134),
 'prop':closure(134,135),
 'eager':closure((137,1)),
 'early':closure((135,1),(136,1),(136,2),(137,1)),
 'sweep':closure(134,135,(136,1),(136,2),(137,1)),
 'stuck':closure((136,3)),
 'body':closure((136,4)),
 'all':closure(134,135,(136,4),(137,1))
}
PINS={
 "fast":"6ef73793afb4caaa9f8340bf166e85013e3a581e15c999d13929dd48521f22bf",
 "prop":"e5444f1e050d6be1e3f6d9f3901255bb58fce7d83eececd83220be0ec0621f3f",
 "eager":"bae02919f76acbcf274da44e347f4912f9c37b0cca83d47ee6b76ecb29ec54aa",
 "early":"fa44ca2facc55ccb34b38c66d4a5536257a66c2834badfffd3aaec5dc7ded4c9",
 "sweep":"edb180afc958ce4d097b6ab8823ca0d64d79d44cf94b9031927a3d0e9fca2d9f",
 "stuck":"33b826a3677ef332738b1de5a8bc6255b3d1dbc07d98f17f6ac681d9807bcd76",
 "body":"df67a7cfae2c459b0eab0fa07d8b6eb469526bf4db4e55eb432eb8ca39c31eb9",
 "all":"cea253a4b3213fca8a4d944e4831384bb410c7a27d7b85e161d4e42f3a041d72"
}

STAGED={
 111:'1a97f0b6a95d6621c6495e6f9e5ce07391fb794e08ac11a983725092d3161557',
 113:'28fe553263efe38b3aec50b30e01e829b1cf74c4360064a4ecef3e28eb2e6409',
 114:'fe127076a0dc8aa3831c881ead8cefe0eb2fca0e9e07f04926e21948d37c58e3',
 115:'19855122138aa4ed7d3ed26a7e330186acd9a8d811624a81e864a91096e8bd16',
 116:'054cc585309f994fc05b5ac81b1225787c556552f91fccb91ca7c839e3ebc71c',
 118:'d9089d5733a40ed7c96f5b3c57a8ead8175bd7b05db6a50e67fc1ee5f3644138',
 119:'1f17f62c2f6fbb1094f07a6c9cdb9b64746938554a279edb8a9f9482dba542c6',
 128:'15271bb26ced76449dbfee4b3c308a342ca257b2da4df9a67e05d3b6023da39c',
 129:'08b7fbbc977a73ebc3b301615a9ff0d30f24f10a61a1eff83cb378598f02285b',
 130:'6543cfee433bfa02f062db2b1a0b2050f4bc401dfbfee74c17a7e3540f6ed998',
 131:'c7371555cb787dfd854f10e5595c052cd356753c335c0dc983c576730f97407c',
 132:'fd41c6ef1fc055bfecd60dcf85ba2e6b7a8eadda3f26836bd019545a5c043b16',
 133:'c6e5f4a4f4bb6fa0b6551db48c809769789a5c87f486d4ddb27393bd056591ef',
 134:'b24ee755b2fd152394aeedae53bcc99e8ff08374d2838e97c0e3d1193fe0da1f',
 135:'df87bfd217f17e0507f5334a3ca5961355b24adf8b3c0c28110322194dcf6a64',
 136:'7d818aa5a2ce278974ce89890cf8944b3833173ce0f2a5a1c47d511c46928e38',
 137:'74c5a4a55d62fb7c0f562c61e50770736fca5de4ffa9e83b3d9767e25e9e1941',

}

def prerequisites(providers,files,pins,indices):
    pieces=base.prerequisites(providers,files,pins,[111,115,116,119,122,124])
    used={(u,n+j) for u,n,t in pieces for j in range(len(t.splitlines()))}
    extra=[('Source_syntax',120,123),('Source_frame',5,13),('Source_io',15,19),
           ('Source_cached_inference_operations',16,17),('Source_offset_sound',27,36),
           ('Source_shift_equality_guards',45,50),('Source_projection',11,13),('Source_binder',8,15),
           ('Source_cached_constant_reads',16,19),('Source_cached_constant_reads',33,41),
           ('Source_cached_constant_reads',68,86),('Source_cached_constant_backing',29,36),
           ('Source_cached_constant_backing',68,75),('Source_cached_constant_effects',19,29),
           ('Source_cached_constant_effects',57,64),('Source_cached_leaf_refinement',17,26),
           ('Source_cached_leaf_refinement',104,132),('Source_delta',40,62),('Source_value_scope',47,51),
           ('Source_normal_frames',21,31)]
    for u,a,b in extra:
        lines=diag.provider(u,providers,pins).splitlines(True)
        code=''.join(lines[a-1:b])
        covered={(u,i) for i in range(a,b+1)}
        src.require(code.startswith('let ') and code.rstrip().endswith(';;') and used.isdisjoint(covered),'invalid extra range '+u)
        pieces.append((u,a,code))
        used.update(covered)
    return pieces

def checked_bindings(row,text,plan,original):
    """The only nonquoted internal binding is from the unmodified row 113 prerequisite."""
    if row['unit']!=UNITS[113]:
        return bindings(row,text,plan,original)
    u=row['unit']
    src.require(text==original,'candidate changed native prerequisite')
    diag.target_source(row,original,text)
    for flag,field in ((True,'expected_exact_exports'),(False,'expected_exact_declaration_bindings')):
        expected=[(b['local_name'],b['quotation']) for b in plan[field] if b['unit']==u]
        got=[(m[1],m[3]) for m in src.QUOTED.finditer(text) if m[2].startswith('prove')==flag]
        src.require(got==expected,'changed statement '+u)
    src.require(not src.DATATYPE.findall(text),'unexpected native datatype')
    start=text.index('let ')
    span=text[start:text.index('let '+u.lower()+'_theorems')]
    entries=list(diag.split(span))
    aux='source_cached_nat_pair_simulation_cases'
    src.require([key for key,a,b,line in entries if key!=aux]==[m[1] for m in src.QUOTED.finditer(text)] and
                [key for key,a,b,line in entries if key==aux]==[aux], 'native prerequisite layout changed')
    # This list of instantiated lemmas is unused by all the staged proofs.
    kept={key:(u,line+text.count(chr(10),0,start),span[a:b]) for key,a,b,line in entries if key!=aux}
    src.require(all(aux not in data[2] for data in kept.values()),'unexpected native helper reference')
    return kept

def prepare_common():
    pins,helper,_=arithmetic.prepare(diag.ROOT,False)
    for path in [Path(__file__),CORE,*(Path(m.__file__) for m in
                 (fast,diag,src,diag.chain,diag.reads,diag.s2,lanes,ext,ext.knot))]:
        pins[str(path.resolve())]=sha(path)
    core=src.read(diag.ROOT/'hol-linux-core-build-v3/hol_fast_inlined.ml',diag.CORE_SHA,pins).decode()
    rows,_,providers=diag.source_plan(pins)
    external={u for row in rows[110:137] for u in row['dependency_units']}-{r['unit'] for r in rows}
    prior=sorted({r['unit'] for r in rows[:110]}|external)
    plan,files,_,opens=ext.extension(prior+[ext.knot.ARITH_UNIT,ext.knot.TERMINAL],pins,137)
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
    indices=[111,113,114,115,116,118,119,*PRIOR_EDGES,*EDGES]
    src.require(set(STAGED)==set(indices),'incomplete source map')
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
        baseline=checked_bindings(rows[i-1],original,plan,original)
        variant=checked_bindings(rows[i-1],text,plan,original)
        src.require(list(baseline)==list(variant) and defaults.keys().isdisjoint(baseline),
                    'renamed or ambiguous binding '+u)
        if i==114:
            local=['SOURCE_CACHED_CORE_RUN_LOCAL','SOURCE_KNOT_NATIVE_MONOTONE']
            baseline=variant={k:baseline[k] for k in local}
        if i==119:
            local=['SOURCE_INDEXED_IS_CTOR_APP','SOURCE_INDEXED_TOWER_SLOTS','SOURCE_INDEXED_AND_SLOTS',
                   'SOURCE_CACHED_PROJ_NODES','SOURCE_CACHED_PROJ_NODES_EXACT','SOURCE_INDEXED_MAJOR_GUARDS_EQ']
            baseline=variant={k:baseline[k] for k in local}
        if i==137:
            # The first independent proof uses no actual-knot declarations.
            # All later exports require the structural-knot wrapper chain.
            key='SOURCE_KNOT_EAGER_DEFEQ_IDENTITY'
            src.require(wanted.get(i,(1,))==(1,), 'structural wrapper in isolated case')
            proofs.extend(k for k in baseline if k!=key and is_proof(baseline[k][2]))
            baseline={key:baseline[key]}
            variant={key:variant[key]}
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
    src.require(set(keys).isdisjoint({'SOURCE_CACHED_MEMO_CORE','SOURCE_CACHED_DEFEQ_MEMO_SIMULATION'}),
                'structural wrapper in isolated case')
    prior_slots={key:f'{i}_{j}' for i in PRIOR_EDGES for j,key in enumerate(
        (e['local_name'] for e in plan['expected_exact_exports'] if e['unit']==UNITS[i]),1)}
    for key,slot in prior_slots.items():
        refs=set(re.findall(src.IDENT,src.LITERAL.sub(' ',defaults[key][2])))
        row,index=map(int,slot.split('_'))
        src.require(tuple(prior_slots[k] for k in prior_slots if k!=key and k in refs)==PRIOR_EDGES[row][index-1],
                    'changed prior dependency list '+key)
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
    support=files['hol_knot_sets.ml']
    cache=files['hol_knot_cache_arithmetic.ml']
    diag.check_names([(u,n,t,{*opens.get(u,[]),u}) for u,n,t in pre+post],
                     core,helper.decode(),(support+cache).decode())
    return render_units(plan,pre,post,trial,opens,helper,support,cache,pins)


def render_units(plan,pre,post,trial,opens,helper,support,cache,pins):
    independent=trace=True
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
                src.require(slots and [owner+'.'+k for k,(owner,_) in active.items()]==trial['targets'],
                            'incomplete independent case')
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
    ap.add_argument('--case',choices=CASES,default='all')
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
