#!/usr/bin/env python3
"""Exercise the staged cache proofs in one diagnostic. No registration credit.

By default all preparation is in memory. The opt-in execution uses the standard
bounded and receipted runner in a new subdirectory next to this file.
"""
import argparse
import json
from pathlib import Path
import re
import sys
import tempfile

DIR = Path(__file__).resolve().parent
H = DIR.parent/'hol-beyond-110'
sys.path.extend(map(str, (H/'future',H/'after116',H/'after116'/'major119')))
import diagnose_major as major
import diagnose_whnf_body as whnf
from diagnose_major import (arithmetic,base,diag,digest,exclusive_json,ext,fast,
                            lanes,sha,src)
ALL = tuple(range(111,120))
SHAPES = (12,3,8,10,6,11,4,6,9)
EXCLUDE = 'SOURCE_CACHED_MEMO_WHNF'
PIN = '6e777897ddd30909c714396cb4f7ce371c2d71156ccfb610ba8c5f2ff9183e14'


def selection(source, candidates, pins):
    rows,providers,plan,files=source
    units=[r['unit'] for r in plan['ordered_sources']]
    src.require(units==list(diag.TARGETS)+[fast.ROWS[114]]+list(base.ROWS.values()),
                'changed source order')
    defaults,targets,selected,changed=[],[],[],[]
    for i,u,count in zip(ALL,units,SHAPES,strict=True):
        path=u.lower()+'.ml'
        original=files[path].decode()
        meta=plan['ordered_sources'][i-111]['source']
        src.require(digest(files[path])==meta.get('staged_sha256',meta['sha256']),
                    'changed staged digest '+u)
        text=original
        if candidates and (candidates/path).is_file():
            replacement=candidates/path
            text=src.read(replacement,sha(replacement),pins).decode()
        diag.target_source(rows[i-1],original,text)
        for op,field in ((True,'expected_exact_exports'),(False,'expected_exact_declaration_bindings')):
            expected=[(r['local_name'],r['quotation']) for r in plan[field] if r['unit']==u]
            actual=[(m[1],m[3]) for m in src.QUOTED.finditer(text) if m[2].startswith('prove')==op]
            src.require(actual==expected,'changed exact statement '+u)
            if op:
                src.require(len(expected)==count and (i!=114 or expected[-1][0]==EXCLUDE),
                            'changed export shape '+u)
                selected.extend(u+'.'+n for n,_ in expected if n!=EXCLUDE)
        types=[r['quotation'] for r in plan['expected_type_bindings'] if r['unit']==u]
        src.require([r[2] for r in src.DATATYPE.findall(text)]==types,'wrong type '+u)
        for data,output in ((original,defaults),(text,targets)):
            start=data.index('let ')
            end=data.index('let '+EXCLUDE) if i==114 else data.index('let '+u.lower()+'_theorems')
            body=data[start:end]
            src.require(body.rstrip().endswith(';;') and
                        len(list(diag.split(body)))==len(expected)+count+len(types)+(i==113)-(i==114),
                        'unrecognized extra bindings '+u)
            output.append((u,data.count('\n',0,start)+1,body))
        if defaults[-1]!=targets[-1]:
            changed.append(u)
    src.require(not candidates or changed,'no changed selected proof in candidates')
    src.require(len(selected)==68,'wrong selected count')
    return defaults,targets,selected,changed


def prerequisites(source, pins, defaults):
    _,providers,_,files=source
    pieces=base.prerequisites(set(base.ROWS),providers,files,pins)
    received = {(u,n+j) for u,n,t in pieces for j in range(len(t.splitlines()))}
    for more in (fast.WHNF, whnf.BODY):
        for u,spans in more.items():
            if u==fast.NATIVE:  # selected as a full target module
                continue
            lines=diag.provider(u,providers,pins).splitlines(True)
            for a,b in spans:
                new={(u,line) for line in range(a,b+1)}
                if new<=received:
                    continue
                code=''.join(lines[a-1:b])
                src.require(0<a<=b<=len(lines) and new.isdisjoint(received) and
                            code.startswith('let ') and code.rstrip().endswith(';;'),
                            'overlapping or truncated '+u)
                received.update(new)
                pieces.append((u,a,code))
    return fast.trim(pieces,defaults)


def assemble(source, pins, core, helper, trace=False, candidates=None):
    rows,providers,plan,files=source
    defaults,targets,selected,changed=selection(source,candidates,pins)
    pre=prerequisites(source,pins,defaults)
    signature=base.signature(pre)
    src.require(signature==PIN,'changed prerequisite selection '+signature)
    opens={r['unit']:r['dependencies']['current_source_open_order'] for r in rows[110:119]}
    ownership={k:u for u,_,t in pre+targets for k in src.ml_names(src.LITERAL.sub(" ",t))}
    for u,n,t in targets:
        refs=set(re.findall(src.IDENT,src.LITERAL.sub(" ",t)))
        bad=[k for k in refs & ownership.keys() if ownership[k] not in {*opens[u],u}]
        src.require(not bad,f"{u}:{n} missing original opens {bad}")
    support=files['hol_knot_sets.ml']
    cache=files['hol_knot_cache_arithmetic.ml']
    diag.check_names([(u,n,t,set(opens.get(u,()))) for u,n,t in pre+targets],
                     core,helper.decode(),(support+cache).decode())
    events=[]
    before=[diag.OBSERVE]
    if trace:
        before.append(lanes.TRACE)
    before.extend(diag.instrument(u,n,t,events,trace) for u,n,t in pre)
    before.append(diag.MARKER % ('TRY','SET_SUPPORT'))
    events.append('SET_SUPPORT')
    units={'hol_knot_arithmetic':helper,'batch_prerequisites':'\n'.join(before).encode(),
           'hol_knot_sets':support,'hol_knot_cache_arithmetic':cache}
    emitted=set()
    for i,(u,n,t) in zip(ALL,targets,strict=True):
        header=['open Hol_fast;;','open Batch_prerequisites;;']
        if i==111:
            header+=['open Hol_knot_sets;;','open Hol_knot_cache_arithmetic;;',
                     diag.MARKER % ('OK','SET_SUPPORT')]
        header+=['open '+v+';;' for v in opens[u] if v in emitted]
        header.append(diag.instrument(u,n,t,events,trace))
        if i==119:
            header.append(diag.ENDS)
        units[u.lower()]=('\n'.join(header)+'\n').encode()
        emitted.add(u)
    trial=dict(case='111-119',targets=selected,omitted=[fast.ROWS[114]+'.'+EXCLUDE],
               prerequisite_sha256=signature,prerequisite_proofs=units['batch_prerequisites'].count(b'chained_check "'),
               events=events,trace=trace,replacements=changed,
               inputs={u:digest(files[u.lower()+'.ml']) for u,n,t in targets},
               full_port_complete=False,proof_acceptance=False)
    return units,trial


def prepare(trace=False,candidates=None,focus=False):
    root=diag.ROOT
    pins,helper,_=arithmetic.prepare(root,False)
    for m in (major,whnf,base,fast,diag,src,diag.chain,diag.reads,diag.s2,lanes,ext,ext.knot):
        path=Path(m.__file__).resolve()
        pins[str(path)]=sha(path)
    pins[str(Path(__file__).resolve())]=sha(Path(__file__).resolve())
    core=src.read(root/'hol-linux-core-build-v3/hol_fast_inlined.ml',diag.CORE_SHA,pins).decode()
    source=base.inputs(pins)
    if focus:
        modules,trial=major.assemble('119',source,pins,core,helper,trace,candidates)
    else:
        modules,trial=assemble(source,pins,core,helper,trace,candidates)
    return pins,modules,trial

# Each entry lists the earlier *proved* exports needed by the tactic.
# The statement quotations and declarations are untouched. Failures do
# not bind a theorem. All transitively dependent probes are blocked.
EDGES=((),(),(1,),(),(4,),(3,5),(2,6),(),(2,7,8))


def independent(units,trial):
    src.require(trial['case']=='119','wrong independent case')
    name='after_targets'
    text=units[name].decode()
    keys=trial['events'][-9:]
    proofs=[key.split(':')[2] for key in keys]
    src.require([major.ROWS[119]+'.'+proof for proof in proofs]==trial['targets'],
                'unexpected final nine targets')
    prefix=text.index(diag.MARKER % ('TRY',keys[0]))
    blocks=[]
    slots=[]
    edges=[]
    for j,(key,proof,prior) in enumerate(zip(keys,proofs,EDGES,strict=True),1):
        marker=diag.MARKER % ('TRY',key)
        begin=text.index(marker)+len(marker)
        end=text.index(diag.MARKER % ('TRY',keys[j])) if j<len(keys) else text.index(diag.ENDS)
        block=text[begin:end].strip()
        m=src.QUOTED.match(block)
        src.require(m and m[1]==proof and m[2].startswith('prove'),'unrecognized proof '+key)
        proof_body,check,tail=block.split(';;')
        src.require(not tail.strip(),'unexpected marker trailer')
        # The second occurrence is the independently parsed conclusion.
        src.require(check.strip()==f'let () = chained_check "{key}" `{m[3]}` {proof}',
                    'missing independent statement check '+key)
        references=set(re.findall(src.IDENT,src.LITERAL.sub(' ',proof_body)))
        refs=tuple(idx for idx,k in enumerate(proofs,1) if k in references and k!=proof)
        src.require(refs==prior,'review changed direct dependencies '+key+' '+str(refs))
        edges.append(refs)
        slot='observed_'+str(j)
        slots.append(slot)
        # Produce an option, never a stand-in or a term made from a premise.
        prefix_ml='let '+slot+' =\n'
        if refs:
            prefix_ml+='  match ('+', '.join(slots[i-1] for i in refs)+') with\n'
            prefix_ml+='  | ('+', '.join('Some '+proofs[i-1] for i in refs)+') ->\n'
        block_ml=prefix_ml+'    (Printf.printf "\\nB113_TRY '+key+'\\n%!";\n'
        block_ml+='     try\n       '+proof_body+' in\n       '+check.strip()+' in\n'
        block_ml+='       Some '+proof+'\n'
        block_ml+='     with Failure message ->\n'
        block_ml+='       Printf.printf "\\nB113_FAIL '+key+' %S\\n%!" message; None)'
        if refs:
            block_ml+='\n  | _ -> Printf.printf "\\nB113_BLOCKED '+key+'\\n%!"; None'
        blocks.append(block_ml+';;')
    all_results=';'.join(slots)
    blocks.append('let () = if not (List.for_all (function Some _ -> true | None -> false) ['+
                  all_results+']) then failwith "incomplete row 119 diagnosis";;')
    new=text[:prefix]+'\n'.join(blocks)+'\n'+diag.ENDS+'\n'
    src.require(
                re.findall(r'\x60[^\x60]+\x60',new)==re.findall(r'\x60[^\x60]+\x60',text),
                'changed HOL term in diagnostic enclosures')
    trial['direct_dependencies']=edges
    trial['case']='119-independent'
    units[name]=new.encode()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case',choices=['111-119','119','119-independent'],default='111-119')
    parser.add_argument('--trace',action='store_true')
    parser.add_argument('--candidates',type=Path)
    parser.add_argument('--execute',action='store_true')
    args=parser.parse_args()
    pins,units,trial=prepare(args.trace,args.candidates.resolve(strict=True) if args.candidates else None,
                             args.case!='111-119')
    if args.case=='119-independent':
        independent(units,trial)
    print(json.dumps({field:len(trial[field]) for field in ('events','targets','omitted')}|
                     dict(case=trial['case'],modules=len(units),inputs=len(pins),
                          prerequisite_proofs=trial['prerequisite_proofs'],
                          replacements=trial['replacements'],proof_acceptance=False,
                          full_port_complete=False)),flush=True)
    if not args.execute:
        return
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
    print('Selected diagnostics passed. Full replay and audit still required.')


if __name__=='__main__':
    main()
