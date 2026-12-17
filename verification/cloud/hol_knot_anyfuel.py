#!/usr/bin/env python3
"""Three proof-only additions to the reviewed history replay. Catalogue remains at 1128.

Use the monitored command for execution. Source-only preview needs no live proof trees.
There is no acceptance, registry credit or extension of the split/combined branch.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

import hol_anyfuel_exit as monitor
import hol_knot_split_long as prior
from hol_knot_split_long import (CLOUD, ROWS, common, current, decoder, ext, history, irun,
                                 knot, previous, require, semantic, sha)
from replay_hol_stage2 import checked_bytes, prefix_digest

FIRST = LAST = 1128
TAG = 'ANYFUEL_'
AUDITOR, TERMINAL = 'Native_anyfuel_export_audit', 'Native_anyfuel_end'
STAGES = (*previous.STAGES, 'ANYFUEL')
PROTOCOL = (*previous.PROTOCOL, TAG)
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
HISTORY = CLOUD/'evidence'/monitor.OLD.name
PINS = {
    **monitor.PINS,
    HERE/'hol_anyfuel_exit.py': '0e68848b3ff2a30bd3f84a613744d4169cea95741461d764bd855e7f9ae85ca7',
    CLOUD/'hol_knot_split_long.py': '6e78772ec61637a1c0a062494971a5eeed6141c466d69c28814865e00ddf0ef0',
    CLOUD/'hol_knot_history_retry.py': 'a288b1645711ff7c4621c7b92218001d46e237a889fc40460c150399e5cb9772',
    CLOUD/'hol_knot_abbrevs.py': '6205173c406787020c6f4ca5cef18baf00e52d391717e093ccf46600b79de681',
    CLOUD/'hol_knot_split_segment.py': 'e023e56e6132a7da20a1230daa473a9de5af6312113372159dd9354ab89a3c16',
    CLOUD/'hol_split_tactics.py': 'f51d4e4cea4c578658a277419d823b9a4457fb7890ce37d35d36be2d04b022a5',
    HISTORY/'driver-exit.json': 'edacf3462a487b5713e7822007ff05088de309d124ae46018dc562181203e726',
    HISTORY/'terminal-tool-return.json': '490389e0aa2f3386ccefaa8facf09489d541dd4692aec1510a12e246db96d943',
    HISTORY/'launch-tool-return.json': 'e1e2be3d2b8a3f57d5699eabb6bee8929c41c0ba397065f9e0a181e0310cca10',
    HISTORY/'review.py': '9a3030962d1b3c5d20ea6e57c9871b6d99349fd5e07c4e20966b9cfbe4b95e66',
    CLOUD.parents[1]/'UPSTREAM.lock.json': '318c0291965398ab20f27dbb1886cd74955d95f683640cdda3c1badcf2922b0c',
    knot.sources.PLAN:knot.sources.PLAN_SHA256,
    **{p:d for p,d in knot.PINS.items() if p.name in ('hol_knot_sources.py','hol_knot_audit.ml.in')},
}
SOURCES = {
    'Source_fitted_graph_kit_clauses': ('379ee0fe4be5927bdd04a33f6e9c92114fc5f7a1b0b42d7fc71281604ac81dc6',
         ['SOURCE_FITTED_GRAPH_KIT_CLAUSES']),
    'Source_anyfuel_installed_row': ('11cb8049508cf5890550531b5dd3bbba206b0c76a829515f2cdedc5d0b9f3404',
         ['SOURCE_ANYFUEL_INSTALLED_ROW_READING']),
    'Source_anyfuel_fitted_graph_realized': ('8dd4b70e076e6c738014052148b978f89832bf5962afd9127d42c24717f4d25a',
         ['SOURCE_ANYFUEL_GRAPH_KIT_DECODED','SOURCE_ANYFUEL_FITTED_GRAPH_TAG_RESULT']),
}
# Independently typed closed de Bruijn forms, including unreduced LET and LET_END.
ALPHA = {
    'SOURCE_FITTED_GRAPH_KIT_CLAUSES':'0620247e76fbec851ea6cdb720c23e9044e84308bbfb063e8b2bcc90fdd54c90',
    'SOURCE_ANYFUEL_INSTALLED_ROW_READING':'b6137743bb08b744b35bd561edc0be66ccdd2bfa5b35bb8fb5b3bf72031ec040',
    'SOURCE_ANYFUEL_GRAPH_KIT_DECODED':'b62a0e7e8b502047b674b1bd98fc22c8569ef3e2db8c3b36d983f457b9905d5a',
    'SOURCE_ANYFUEL_FITTED_GRAPH_TAG_RESULT':'f65c3da1c1ad7f8a26702ac4e54f784b8b1b8dd76163eaae219d6a9edd62eefa',
}
PLAN = 'e077236ba543eeb19655e24d5c0bd69988ec88f073a991c2a6af3f631b9f7bf5'
OBSERVER = 'f063d9ddbdfcb2637f3434e51a9df30218925e6d81001116f1587de560d6cc5f'
CONTINUATION = '529712b2bcf01a383402fa15cadd66abbeba40645b75bc615cb0dd44a001857e'
UNITS = [*SOURCES,AUDITOR,TERMINAL]


def summary():
    return dict(additive_branch=monitor.BUILD.name, catalogue_rows_added=0, contiguous_through=1128,
                source_changes=0, statements_changed=0, deferred_orders=[], inductive_relations=[],
                relation_witnesses=0, additive_exports=list(ALPHA))


def controls(inputs):
    previous.controls(inputs)
    require(all(p.resolve(strict=True)==p for p in PINS),'aliased branch control')
    ext.bind(inputs,{**PINS,Path(__file__).resolve():sha(__file__)})
    require(monitor.RESULT1128==prior.RESULT1128 and monitor.REV1128==prior.REV1128,
            'changed accepted predecessor')


def lineage(origins,review_sha256):
    argv=monitor.expected()
    require(origins==[(Path(argv[i]),argv[i+1]) for i in range(7,33,3)] and review_sha256==monitor.REV1128,
            'wrong pinned history chain')
    return dict(prior.lineage(origins,review_sha256),anyfuel_plan_sha256=PLAN,
                additive_branch=monitor.BUILD.name,catalogue_rows_added=0,contiguous_through=1128)


def load(inputs,staged=None):
    sources,proofs,files=[],[],{}
    for i,(unit,(pin,names)) in enumerate(SOURCES.items(),1):
        filename=unit.lower()+'.ml'
        root=CLOUD.parents[1] if i==1 else ROOT
        path=root/'hol-light'/filename
        require(path.resolve(strict=True)==path,'aliased additive source')
        data=knot.sources.read(path,pin,inputs)
        if staged is not None:
            p=staged/filename
            require(p.resolve(strict=True)==p,'aliased staged file')
            observed=checked_bytes(p,pin)
            require(observed==data,'wrong staged file')
            data=observed
        arrays=[dict(array=unit.lower()+'_theorems',named_exports=names,textual_name_value_identity=True)]
        source,plain=knot.sources.source_text(data,unit)
        row=dict(unit=unit,export_arrays=arrays,standard_export_array_found=True)
        exports,decls,types=knot.sources.bindings(row,source,plain)
        require(not decls and not types and not re.search(r'\b(?:ASSUME|CHEAT_TAC|mk_thm|define_type|new_\w+'
            r'|remove_type_abbrev|extend_basic_rewrites|set_basic_rewrites|the_inductive_definitions)\b',plain)
            and list(knot.sources.ml_names(plain))==[*names,arrays[0]['array']],
            'additional registration or proof binding')
        sources.append(dict(source_order=i,unit=unit,original_export_arrays=arrays,
            source=dict(path='hol-light/'+filename,sha256=pin),
            dependency_units=re.findall(r'^open (\w+);;',plain,re.M),
            expected_exports=[r['name'] for r in exports]))
        proofs.extend(exports)
        files[filename]=data
    require([p['local_name'] for p in proofs]==list(ALPHA),'wrong export order')
    return dict(first=FIRST,last=LAST,ordered_sources=sources,expected_exact_exports=proofs,
                expected_exact_declaration_bindings=[],expected_abbreviations=[],expected_type_bindings=[],
                expected_type_witnesses=[],expected_inductive_bindings=[],alpha_sha256=ALPHA,
                **summary(),full_port_complete=False,proof_acceptance=False),files


def registry(before,plan,units):
    rows=previous.previous.catalogue()
    ids={r['unit']:r['order'] for r in rows}
    before_set=set(before)
    require(history.digest(plan)==PLAN and units==UNITS and len(before)==1586
            and len({k.lower() for k in before+units})==1591
            and not {x.lower() for x in ids}&{x.lower() for x in units}
            and before[-2:]==[history.AUDITOR,history.TERMINAL]
            and [ids[u] for u in before if u in ids]==semantic.schedule(1,1128)
            and all(set(r['dependency_units'])<=before_set for r in plan['ordered_sources']),
            'different historical order, duplicate or missing source')
    prior.check_prior(before)


def render(plan):
    data=knot.render(plan)
    require(data.count(b'KNOT_')==5,'unexpected observer tag sites')
    return data.replace(b'KNOT_',b'ANYFUEL_')


def continuation(plan,units):
    text=irun.continuation(plan,units)
    require(text.count(b'Printf.printf "IRUN_')==4 and text.count(b'emit_state "IRUN"')==1
            and text.count(b'if List.mem name [] then')==1,'unexpected relation observer')
    # HOL's registry accessors return the actual immutable list heads. For
    # this branch each must survive every initializer, even before HABS.
    guard=b"""
let anyfuel_unchanged =
  let axs = axioms () and defs = definitions () and rws = basic_rewrites ()
  and tys = types () and consts = constants () in
  fun name ->
    if axioms () != axs || definitions () != defs || basic_rewrites () != rws ||
       types () != tys || constants () != consts then failwith ("changed registry " ^ name)
"""
    anchor=b'    observe_relations name;'
    require(text.count(anchor)==1,'missing relation guard')
    text=guard+text.replace(anchor,anchor+b'\n    anyfuel_unchanged name;')
    return text.replace(b'Printf.printf "IRUN_',b'Printf.printf "ANYFUEL_').replace(
        b'emit_state "IRUN"',b'emit_state "ANYFUEL"')


def selection(inputs):
    controls(inputs)
    plan,files=load(inputs)
    observer,control=render(plan),continuation(plan,UNITS)
    require((history.digest(plan),sha256(observer).hexdigest(),sha256(control).hexdigest())==
            (PLAN,OBSERVER,CONTINUATION),'changed additive schedule')
    files[AUDITOR.lower()+'.ml']=observer
    files[TERMINAL.lower()+'.ml']=b'let () = print_endline "ANYFUEL_END"\n'
    return plan,files,control


def schedule(build,earlier):
    jobs=common.schedule(build,earlier,UNITS,{u:[] for u in SOURCES},history,sys.modules[__name__])
    require([x['seconds'] for x in jobs]==[90]*5+[30,2400]
            and [j['label'] for j in jobs[2:]]==['compile_'+AUDITOR,'compile_'+TERMINAL,
                                                  'link','ocamlobjinfo','ocamlrun']
            and jobs[1]['command'][-4:]==['-c',*(u.lower()+'.ml' for u in SOURCES)],
            'changed Linux controls')
    return jobs


def prepare(build,last,origins,review_sha256):
    require(type(last) is int and last==LAST and build==monitor.BUILD and HERE==CLOUD
            and sys.executable==monitor.expected()[0]
            and Path(__file__).resolve()==CLOUD/'hol_knot_anyfuel.py'
            and all(Path(m.__file__).resolve()==CLOUD/Path(m.__file__).name for m in
                    (monitor,prior,prior.split,prior.tactics,previous,history,common,current,decoder,ext,irun,knot,
                     irun.abbrevs,prior.hol_history_retry_exit)),'wrong installation, version or boundary')
    lineage(origins,review_sha256)
    pins={}
    plan,extra,control=selection(pins)
    jobs,files,inputs,aliases,search,linked,loaded,log,prefix=common.reviewed_recipe(
        build,origins,previous,1128,prior.REV1128,previous.REV1001,prior.hol_history_retry_exit,
        prior.check_review,history,1453,1586)
    ext.bind(inputs,pins)
    registry(linked+loaded,plan,UNITS)
    require(not files.keys()&extra.keys(),'source collision')
    files.update(extra)
    files[ext.BOOT]+=control
    return (plan,schedule(build,jobs),files,inputs,aliases,search,linked,loaded,UNITS,log,prefix)


def check_exports(exports,state):
    require([r['name'] for r in exports]==[u+'.'+k for u,(_,names) in SOURCES.items() for k in names],
            'wrong additive exports')
    for row in exports:
        for side in ('expected','actual'):
            term=knot.terms._term(row[side]['hex'],state['types'],state['constants'],0)
            raw=json.dumps(term['alpha'],separators=(',',':')).encode()
            require(sha256(raw).hexdigest()==ALPHA[row['name'].split('.')[1]],
                    'unexpected typed conclusion '+row['name'])


def audit_records(old,new,plan,rows,before,units):
    registry(before,plan,units)
    require(old==new and [len(new['terms'][k]) for k in ('AXIOM','DEFINITION','REWRITE')]==[3,2715,34]
            and len(new['types'])==83 and len(new['constants'])==2875
            and semantic.FUTURE.keys()<=new['constants'].keys()
            and set(prior.HISTORY_HEADS)<=new['constants'].keys(),'changed kernel state')
    decoder._inherited(old)
    rows,snapshots=irun.abbrevs.audit(rows,old,new,units,plan,TAG)
    report=knot.audit_records(old,new,plan,rows,before,units,AUDITOR,TERMINAL,TAG)
    require(snapshots==dict(snapshots=6,added=[],final_names=['nat_pin_set','source_promise_payload','string'],
                            full_port_complete=False)
            and report['registrations']==dict(new_types={},constructor_links={},bijections=[],witnesses=[],
                 new_definitions=0,new_constants=0,declaration_bodies={},full_port_complete=False)
            and not any(report[k] for k in ('renamings','declarations','witnesses')),
            'unaccounted change in proof-only branch')
    check_exports(report['exports'],new)
    return dict(report,abbreviations=snapshots,alpha_sha256=ALPHA,**summary())


def audit_run(log,prior_log,linked,loaded,units,prefix,plan):
    build=log.parents[2]
    require(prior_log is not None and build==monitor.BUILD and len(linked)==428 and len(loaded)==1158,
            'missing exact history or wrong audit build')
    require(load({},build)[0]==plan,'different staged declarations or source')
    current.source_bindings(build,plan)
    with prior_log.open('rb') as before,log.open('rb') as after:
        require(prefix_digest(before)==prefix_digest(after)==prefix,'changed foundation prefix')
        old,new,rows=common.snapshots(before,after,STAGES,PROTOCOL)
    return audit_records(old,new,plan,rows,linked+loaded,units)


def reconstruct(build,last,prepare_segment,source):
    require(type(last) is int and last==LAST and build==monitor.BUILD,'wrong audit target')
    result=current.reconstruct(build,FIRST,last,prepare_segment,audit_run,source)
    end=monitor.verify(monitor.expected())
    require(end['exit_code']==end['wait_status']==0 and end['signal'] is None
            and end['result_sha256']==result['result_sha256'],'wrong branch driver exit')
    return dict(result,**summary())


def static_preview(last=LAST):
    require(type(last) is int and last==LAST,'wrong additive endpoint')
    plan,_,_=selection({})
    return dict(first=FIRST,last=LAST,sources=len(SOURCES),units=len(UNITS),commands=7,
                exports=len(plan['expected_exact_exports']),declarations=0,type_witnesses=0,
                plan_sha256=PLAN,observer_sha256=OBSERVER,continuation_sha256=CONTINUATION,
                preview_only=True,source_only=True,predecessor_checked=False,proof_acceptance=False,
                full_port_complete=False,**summary())


if __name__=='__main__':
    if '--execute' in sys.argv:
        require(sys.orig_argv==monitor.expected(),'execution requires the exact monitored argv')
    common.main(sys.modules[__name__])
