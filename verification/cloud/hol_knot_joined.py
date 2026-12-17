#!/usr/bin/env python3
"""Replay all four frontend segments after the independently reviewed 1350.

One execution, four complete observers and five successive kernel snapshots.
This extends a fresh single-process replay and never imports a saved kernel.
Use no arguments for the source-only preflight. There is no partial result.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

import hol_knot_split_long as previous
import hol_split_long_exit
import hol_knot_scan_retry as frontend
import hol_knot_bytes_retry as byte_driver
import hol_knot_committed_retry as normalized
import hol_knot_final_schedule as target
from hol_knot_split_long import common, current, decoder, ext, history, irun, knot, semantic, split
from hol_stage2_linux_audit_v1 import _term
from linux_job import sha
from replay_hol_stage2 import CLOUD, checked_bytes, prefix_digest, require

RESULT1350 = None
REV1350 = None
FIRST, LAST = 1351, 1417
ROWS = (*previous.ROWS,1350)
ROOT = Path('/workspace/.proof-native/hol-rows-1351-1417-v1')
PRIOR = ROOT.with_name('hol-rows-1129-1350-v3')
HERE = Path(__file__).resolve().parent
PREV = Path(previous.__file__).resolve().parent
SPLIT_TEMPLATE = 'fb27cfdd6a980ba889309942bd9460494f84d64816709cbfefdc9ff1b27d5228'
CHECKERS = {
    **previous.CHECKERS,
    **target.CHECKERS,
    PREV/'hol_split_long_exit.py': '08b6ae49821f1042ddf447c8ebd52fa2ed035f1227ad8c5a742acf0e842da770',
    CLOUD/'hol_knot_scan_retry.py': '2b9f62e361f430eaf79bad538ff7fb97033d805e09abae25029f8656b21a993d',
    CLOUD/'hol_knot_bytes_retry.py': 'd2f1311c57b8bcbb073962af732af0f3dc5ab91ca788b60ac88d4c791138a9cd',
    CLOUD/'hol_knot_committed_retry.py': '290554255d15c5336a0a0f7a95f488039bafae1af19eb2da40efa0c799502b65',
    CLOUD/'hol_knot_final_schedule.py': '85a76e4369abbf3452fa0290f5bb049cc817e3f1776f6e2a7b593f3fcf4ca18a',
    HERE/'hol_joined_exit.py': '1fd7c8dc8c2a1564694c5ce57e0bb90f9a6fc4b941c4885f21814eaaa9de34d8',
}
DRIVERS = (frontend,byte_driver,normalized,target)
SEGMENTS = scan,byte,committed,final = (frontend.scan,byte_driver.segment,normalized.segment,target.segment)
STAGES, PROTOCOL = target.STAGES, target.PROTOCOL
PLAN = '17ee28463d914eae35e0522aadd916c39353b048a6e50d1b7481d159ccf4e0dd'
COUNTS = (15,32,14,15)
REGISTRIES = (1811,1826,1858,1872,1887)
STATES = dict(SPLIT=(3,2907,34,84,3069),SCAN=(3,3169,34,93,3349),
              BYTES=(3,3247,34,96,3433),COMMITTED=(3,3362,34,99,3554),FINAL=(3,3431,34,100,3625))


def split_pin():
    """Reverse only the two observed predecessor pins in the frozen long runner."""
    path = PREV/'hol_knot_split_long.py'
    require(Path(previous.__file__).resolve() == path == path.resolve(strict=True), 'wrong split location')
    data = template = path.read_bytes()
    pair = previous.RESULT1128, previous.REV1128
    require(pair == (None,None) or all(isinstance(pin,str) and re.fullmatch('[0-9a-f]{64}',pin)
                                       for pin in pair), 'partial split pins')
    for key,value in zip(('RESULT1128','REV1128'),pair,strict=True):
        line = f'\n{key} = {value!r}\n'.encode()
        require(template.count(line) == 1,'changed split pin site')
        template = template.replace(line,f'\n{key} = None\n'.encode())
    require(hashlib.sha256(template).hexdigest() == SPLIT_TEMPLATE,'changed long split driver')
    return {path:hashlib.sha256(data).hexdigest()}


def controls(inputs):
    require(all(p.resolve(strict=True) == p for p in CHECKERS)
            and STAGES == previous.STAGES + ('SCAN','BYTES','COMMITTED','FINAL')
            and PROTOCOL == previous.PROTOCOL + sum((s.PROTOCOL for s in SEGMENTS),())
            and tuple(STATES) == STAGES[-5:] and tuple(s.TAG for s in SEGMENTS) ==
                tuple(phase+'_' for phase in STAGES[-4:])
            and previous.split is frontend.split and byte_driver.scan is scan
            and normalized.byte is byte and target.committed is committed
            and final.previous is normalized and final.final is target.final,
            'aliased or mismatched tail controls')
    ext.bind(inputs,CHECKERS)
    ext.bind(inputs,split_pin())
    previous.controls(inputs)
    target.controls(inputs)
    ext.bind(inputs,{Path(__file__).resolve():sha(__file__)})


def parts(units):
    require(len(units) == len(set(units)) == sum(COUNTS),'wrong joined unit inventory')
    i = 0
    for n in COUNTS:
        yield units[i:i+n]
        i += n


def check_plan(plan):
    require(history.digest(plan) == PLAN,'different joined plan')
    for segment,part in zip(SEGMENTS,plan['segments'],strict=True):
        segment.check_plan(part)
        require(part['proof_acceptance'] is part['full_port_complete'] is False,'unexpected plan credit')


def selection(prior,inputs,last=LAST):
    require(type(last) is int and last == LAST,'wrong joined endpoint')
    controls(inputs)
    files,units,opens,plans = {},[],{},[]
    for driver,segment,n in zip(DRIVERS,SEGMENTS,COUNTS,strict=True):
        plan,extra,active,visible = driver.selection(prior+units,inputs)
        segment.registry(prior+units,plan,active)
        require(len(active) == n and active[-2:] == [segment.AUDITOR,segment.TERMINAL]
                and list(visible) == active[:-2] and not files.keys() & extra.keys()
                and set(extra) == {u.lower()+'.ml' for u in active}
                and hashlib.sha256(extra[segment.AUDITOR.lower()+'.ml']).hexdigest() == segment.OBSERVER
                and extra[segment.TERMINAL.lower()+'.ml'] ==
                    ('let () = print_endline "'+segment.TAG+'END"\n').encode(),
                'different staged unit set or controls')
        files.update(extra)
        opens.update(visible)
        units.extend(active)
        plans.append(plan)
    plan = dict(first=FIRST,last=LAST,segments=plans)
    check_plan(plan)
    continuation(plan,units)
    return plan,files,units,opens


def continuation(plan,units):
    blocks = []
    for segment,part,group in zip(SEGMENTS,plan['segments'],parts(units),strict=True):
        data = segment.continuation(part,group)
        require(hashlib.sha256(data).hexdigest() == segment.CONTINUATION,'wrong continuation')
        blocks.append(data)
    return b''.join(blocks)


def summary(plan):
    check_plan(plan)
    segments = []
    for driver,stage,part,n in zip(DRIVERS,SEGMENTS,plan['segments'],COUNTS,strict=True):
        segments.append(dict(first=stage.FIRST,last=stage.LAST,units=n,sources=len(part['ordered_sources']),
                             exports=len(part['expected_exact_exports']),
                             declarations=len(part['expected_exact_declaration_bindings']),
                             type_witnesses=len(part['expected_type_witnesses']),**driver.summary(),
                             plan_sha256=stage.PLAN,observer_sha256=stage.OBSERVER,
                             continuation_sha256=stage.CONTINUATION))
    totals = {key:sum(item[key] for item in segments) for key in
              ('units','sources','exports','declarations','type_witnesses','source_changes',
               'statements_changed','relation_witnesses')}
    require(list(totals.values()) == [76,67,471,419,26,4,0,7],'different tail coverage')
    return dict(first=FIRST,last=LAST,**totals,segments=segments,plan_sha256=PLAN,commands=24,
                inductive_relations=[committed.model.HEAD],deferred_orders=[],contiguous_through=LAST,
                generated_bindings=6,renamed_quotations=5,callback_projections=list(target.final.PROJECTIONS),
                full_port_complete=False,proof_acceptance=False)


def preview_prior():
    rows = semantic.root({})['ordered_units']
    names = {r['unit'] for r in rows}
    needed = {u for row in rows[FIRST-1:LAST] for u in row['dependency_units']}
    prior = [rows[i-1]['unit'] for i in semantic.schedule(1,FIRST-1)] + sorted(needed-names)
    return prior + [knot.ARITH_UNIT,irun.ARITH,split.AUDITOR,split.TERMINAL]


def static_preview(last=LAST):
    plan,_,_,_ = selection(preview_prior(),{},last)
    return dict(summary(plan),preview_only=True,source_only=True,predecessor_checked=False)


def lineage(origins, review_sha256):
    require(all(isinstance(pin,str) and re.fullmatch('[0-9a-f]{64}',pin)
                for pin in (RESULT1350, REV1350, previous.RESULT1128, previous.REV1128))
            and len(origins) == len(ROWS) == len({p for p,_ in origins})
            and review_sha256 == REV1350 and origins[-1][1] == RESULT1350,
            'wrong origins or row 1350 review')
    return dict(previous.lineage(origins[:-1],previous.REV1128),
                knot1350_result_sha256=RESULT1350,knot1350_review_sha256=REV1350)


def check_review(record,audit,origins):
    for item in (record,audit):
        require(item['full_port_complete'] is item['proof_acceptance'] is False
                and all(type(item[key]) is int for key in ('first','last','type_witnesses','commands',
                        'relation_witnesses','contiguous_through','source_changes','statements_changed'))
                and (item['first'],item['last']) == (1129,1350)
                and item['commands'] == 114 and item['type_witnesses'] == 2
                and all(item[k] == v for k,v in previous.summary().items()),
                'incorrect split coverage, tactics or witnesses')
    require(record['component_replay_accepted'] is True and audit['audit_reproduced'] is True
            and record['previous_review_sha256'] == previous.REV1128
            and record['mathematical_prefix_before'] == record['mathematical_sources_before'] == 1469
            and record['mathematical_prefix_after'] == record['mathematical_sources_after'] == 1691
            and record['mathematical_sources_added'] == audit['sources'] == 222
            and record['registered_units_before'] == 1586
            and record['registered_units_after'] == audit['registered_units'] == 1811
            and record['closed_exports'] == audit['exports'] == 780
            and record['declarations'] == audit['declarations'] == 187
            and record['bodies'] == dict(new_definition=133,new_recursive_definition=54)
            and type(record['new_type_operators']) is int and record['new_type_operators'] == 1
            and audit['new_types'] == {irun.sources.SPLIT:0}
            and record['new_basic_definitions'] == audit['new_definitions'] == 192
            and record['new_constants'] == audit['new_constants'] == 194
            and record['preserved_axioms'] == 3 and record['preserved_rewrites'] == 34
            and record['snapshots'] == dict(HISTORY=[3,2715,34,83,2875],SPLIT=[3,2907,34,84,3069])
            and len(record['generated_type_renamings']) == audit['renamings']
            and record['checked_union_heads'] == list(irun.sources.UNION)
            and record['checked_history_heads'] == sorted(previous.HISTORY_HEADS)
            and record['checked_history_dependencies'] == semantic.FUTURE
            and record['checked_constructor'] == irun.audit.CONSTRUCTOR
            and record['observer_sha256'] == previous.OBSERVER
            and record['abbreviations'] == dict(snapshots=226,added=[],
                final_names=['nat_pin_set','source_promise_payload','string'],full_port_complete=False),
            'incomplete split review')
    require(audit['result_sha256'] == RESULT1350 and audit['plan_sha256'] == split.PLAN
            and all(audit[k] == v for k,v in previous.lineage(origins[:-1],previous.REV1128).items())
            and all(record[k] == audit[k] for k in ('result_sha256','audit_sha256',
                                                      'plan_sha256','runtime_log_sha256')),
            'split evidence mismatch')
    replay = json.loads(checked_bytes(origins[-1][0]/'knot-audit.json',audit['audit_sha256']))
    previous.previous.check_maps(record,replay)
    previous.check_projection(replay['renamings'])
    names = replay['auxiliary_witnesses']
    alias, = [n for n in replay['combined_registrations']['auxiliaries'] if re.fullmatch('_[0-9]+',n)]
    require(len(names) == 11 and record['checked_constructor_alias'] == alias
            and record['generated_type_renamings'] == [r['name'] for r in replay['renamings']]
            and record['auxiliary_witness_sha256'] == {
                k:hashlib.sha256(bytes.fromhex(v)).hexdigest() for k,v in names.items()},
            'different reviewed split witnesses')


def schedule(build,earlier,units,opens):
    """Preserve all four local schedules with one bootstrap, link, inspection and runtime."""
    require(len(earlier) == 114 and all(type(job['seconds']) is int for job in earlier)
            and [job['seconds'] for job in earlier] == [90]*112+[30,3600]
            and [job['label'] for job in earlier[-3:]] == ['link','ocamlobjinfo','ocamlrun'],
            'wrong long split policy')
    groups = list(parts(units))
    require(list(opens) == [u for group in groups for u in group[:-2]], 'changed compiler inventory')
    # The frozen helper consumes a 2400s template. Keep the authentic 3600s
    # request unchanged and take only the compilation steps from each result.
    template = [*earlier[:-1],dict(earlier[-1],seconds=2400)]
    jobs = [earlier[0]]
    for stage,group,count in zip(SEGMENTS,groups,(10,12,7,7),strict=True):
        local = common.schedule(build,template,group,{u:opens[u] for u in group[:-2]},split,stage)
        require(len(local) == count and local[0] == template[0] and local[-3:] == template[-3:]
                and [j['label'] for j in local[-5:-3]] == ['compile_'+stage.AUDITOR,'compile_'+stage.TERMINAL],
                'changed segment schedule')
        jobs.extend(local[1:-3])
    jobs.extend(earlier[-3:])
    require(len(jobs) == 24 and [j['seconds'] for j in jobs] == [90]*22+[30,3600]
            and [out for j in jobs[1:-3] for out in j['outputs']] ==
                [str(build/(u.lower()+suffix)) for u in units for suffix in ('.cmo','.cmi')],
            'changed joined compiler outputs or runtime policy')
    return jobs


def installed():
    base,m = committed.base,target.final
    modules = (previous,hol_split_long_exit,*DRIVERS,*SEGMENTS,scan.types,scan.terms,scan.ordering,
               scan.tail,frontend.nested,byte.types,byte.prepared,byte.mapping,byte.prelude,byte.tail,
               normalized.normalized,normalized.original,committed.publication,base,base.model,base.norm,
               base.reg,base.tactics,base.tail,final.terms,m,m.types,m.abbrevs,m.audit,m.base,m.tail,m.s3,
               split,decoder,irun,history,common,semantic,current,knot,ext,irun.sources,irun.audit)
    require(Path(__file__).resolve() == CLOUD/'hol_knot_joined.py'
            and all(Path(mod.__file__).resolve() == CLOUD/Path(mod.__file__).name for mod in modules),
            'expected installed replay modules')


def prepare(build,last,origins,review_sha256):
    require(type(last) is int and last == LAST and build == ROOT,'wrong joined endpoint or root')
    lineage(origins,review_sha256)
    installed()
    require(origins[-1][0] == PRIOR,'wrong split version')
    pins = {}
    controls(pins)
    jobs,files,inputs,aliases,search,linked,loaded,prior_log,prefix = common.reviewed_recipe(
        build,origins,previous,1350,REV1350,previous.REV1128,hol_split_long_exit,
        check_review,split,1586,1811)
    ext.bind(inputs,pins)
    plan,extra,units,opens = selection(linked+loaded,inputs,last)
    require(not files.keys() & extra.keys(),'duplicate staged file')
    files.update(extra)
    files[ext.BOOT] += continuation(plan,units)
    jobs = schedule(build,jobs,units,opens)
    return plan,jobs,files,inputs,aliases,search,linked,loaded,units,prior_log,prefix


def closed_state(records,phase):
    expected = ['CLOUD_STAGE2_STATE_END',phase,*map(str,STATES[phase])]
    require(records and records[-1].split('\t') == expected,'wrong state counts for '+phase)
    return knot.final_state(records,phase)


def match_prefix(before,stream):
    """Compare every authenticated record, then use the exact final split state."""
    snapshot,starts = [],0
    for line in common.events(before,STAGES,PROTOCOL):
        require(not line.startswith(tuple(s.TAG for s in SEGMENTS)+('HBYTES_',))
                and next(stream,None) == line,'changed predecessor observation')
        if line == 'SPLIT_BEGIN':
            starts += 1
        if line.startswith('CLOUD_STAGE2_STATE_') and line.split('\t',2)[1:2] == ['SPLIT']:
            snapshot.append(line)
        else:
            require(not snapshot,'trailing predecessor event')
    require(starts == 1 and snapshot and next(stream,None) == 'SCAN_BEGIN','bad split boundary')
    return closed_state(snapshot,'SPLIT')


def read_block(stream,phase,following):
    """Consume through the complete adjacent state and the next exact start or EOF."""
    rows,snapshot = [],[]
    for line in stream:
        if line.startswith('CLOUD_STAGE2_STATE_'):
            snapshot.append(line)
            if line.startswith('CLOUD_STAGE2_STATE_END\t'):
                break
        else:
            require(not snapshot and line != phase+'_BEGIN','unexpected event in '+phase)
            rows.append(line.split('\t'))
    require(rows and snapshot and next(stream,None) == (following+'_BEGIN' if following else None),
            'unexpected boundary after '+phase)
    return closed_state(snapshot,phase),rows


def nested_fingerprint(state,proofs):
    """Bind the scan_value interval after the complete datatype audit.

    Only the internally generated helper names are normalized. The anchors,
    signatures, constructor bodies and both closed theorems remain exact.
    """
    types = state['type_rows'][:9][::-1]
    constants = state['constant_rows'][:280][::-1]
    prim = state['terms']['DEFINITION'][:262][::-1]
    i = types.index(('scan_value',0))
    j = [n for n,_ in constants].index('ScanNat')
    k = [row['alpha'][1][2][1] for row in prim].index('ScanNat')
    require(i >= 3 and j >= 22 and k >= 14,'incomplete nested scan registrations')
    replace = {}
    for pos,(name,arity) in enumerate(types[i-3:i]):
        require(arity == 0 and re.fullmatch('(list|prod)_[0-9]+',name),'wrong helper type')
        for prefix in ('','_mk_','_dest_'):
            replace[prefix+name] = prefix+name.partition('_')[0]+'@'+str(pos)
    for pos,(name,ty) in enumerate(constants[j-14:j]):
        require(re.fullmatch('_[0-9]+',name),'wrong helper constructor')
        replace[name] = 'constructor@'+str(pos)
    require(len(replace) == 23 and set(replace.values()).isdisjoint(
            state['types'].keys() | state['constants'].keys()),'ambiguous scan helper')
    def canon(x):
        return tuple(map(canon,x)) if isinstance(x,tuple) else replace.get(x,x)
    witnesses = {n:_term(proofs[n],state['types'],state['constants'],0)['alpha']
                 for n in frontend.nested.WITNESSES}
    return history.digest(dict(types=canon(tuple(types[i-3:i+1])),
                               constants=canon(tuple(constants[j-22:j+6])),
                               primitives=canon(tuple(row['alpha'] for row in prim[k-14:k+6])),
                               witnesses=witnesses))


def review_block(index,old,new,plan,rows,prior,units):
    stage = SEGMENTS[index]
    predecessor = (split,scan,byte,committed)[index]
    require(prior[-2:] == [predecessor.AUDITOR,predecessor.TERMINAL]
            and units[-2:] == [stage.AUDITOR,stage.TERMINAL] and len(units) == COUNTS[index],
            'shifted predecessor or terminal')
    stage.check_plan(plan)
    stage.registry(prior,plan,units)
    report = stage.audit_records(old,new,plan,rows,prior,units)
    delta = report['registrations']
    expected = ((9,280,262),(3,84,78),(3,121,115),(1,71,69))[index]
    names = ['nat_pin_set','source_promise_payload','string']
    packet = committed.reg.PACKET
    if index >= 2:
        names.append(packet)
    require(report['proof_acceptance'] is report['full_port_complete'] is False
            and list(report['witnesses']) == plan['expected_type_witnesses']
            and len(report['exports']) == len(plan['expected_exact_exports'])
            and len(report['declarations']) == len(plan['expected_exact_declaration_bindings'])
            and (len(delta['new_types']),delta['new_constants'],delta['new_definitions']) == expected
            and report['abbreviations'] == dict(snapshots=len(units)+1,added=[packet] if index == 2 else [],
                                             final_names=sorted(names),full_port_complete=False),
            'incorrect stage inventory or witnesses')
    if stage is scan:
        require(nested_fingerprint(new,report['witnesses']) ==
                '55874f89325ebe9ddaa6be3114a9319318b7b4b0658ce4df89cdb8b8a25d0561',
                'wrong scan datatype fingerprint')
    elif stage is byte:
        prelude = report['prelude']
        require(report['hoist']['old_head'] == byte.mapping.OLD
                and report['hoist']['new_head'] == byte.mapping.NEW
                and report['hoist']['declaration'] == byte.mapping.DECL
                and prelude['upstream_sha256'] == byte.tail.PRELUDE
                and prelude['lines'] == 253 and prelude['bytes'] == 15700
                and prelude['lines_equation_bytes'] == 5630365
                and prelude['lines_equation_sha256'] ==
                    '1af612ff27a40681a1e7fddaaf1b2fdd524d3235345a36fd0b4ca59f21535191'
                and prelude['proof_acceptance'] is prelude['full_port_complete'] is False,
                'wrong hoist mapping or prelude')
    elif stage is committed:
        require(plan['committed_normalization'] is True and history.digest(plan) == committed.PLAN,
                'wrong commitment plan')
        normalized.check_bridge(new,plan,report)
    else:
        require(stage is final and report['inherited_body_sha256'] == normalized.BODY_SHA
                and report['callback_projections'] == list(target.final.PROJECTIONS)
                and len(report['exports']) == 77 and len(report['declarations']) == 67
                and len(report['witnesses']) == 2 and delta['new_types'] == {target.final.NAME:0},
                'wrong final registrations')
    return report


def audit_run(log,prior_log,linked,loaded,units,prefix,plan):
    check_plan(plan)
    require(prior_log is not None and loaded[-2:] == [split.AUDITOR,split.TERMINAL]
            and len(linked) == 428 and len(linked+loaded) == 1811,'missing split replay')
    for stage,part in zip(SEGMENTS,plan['segments'],strict=True):
        stage.staged_bindings(log.parents[2],part)
    prior = linked+loaded
    reports = []
    phases = STAGES[-4:]
    with prior_log.open('rb') as before, log.open('rb') as after:
        require(prefix_digest(before) == prefix_digest(after) == prefix,'changed HOL prefix')
        stream = common.events(after,STAGES,PROTOCOL)
        old = match_prefix(before,stream)
        for i,(phase,part,group) in enumerate(zip(phases,plan['segments'],parts(units),strict=True)):
            require(len(prior) == REGISTRIES[i],'wrong inherited unit count')
            new,rows = read_block(stream,phase,phases[i+1] if i+1 < len(phases) else None)
            reports.append(review_block(i,old,new,part,rows,prior,group))
            prior.extend(group)
            old = new
            del rows
    require(len(reports) == 4 and len(prior) == len(set(prior)) == REGISTRIES[-1],
            'incomplete joined replay')
    return dict(proof_acceptance=False,full_port_complete=False,segments=reports)


def reconstruct(build,last,prepare_segment,source):
    """Apply the parallel receipt checks to four ordered plans and one nested audit."""
    require(type(last) is int and last == LAST and build == ROOT,'wrong joined reconstruction')
    result_path = build/'knot-result.json'
    require(result_path.is_file() and result_path.resolve(strict=True) == result_path,'missing joined result')
    result = json.loads(result_path.read_bytes())
    require(result['status'] == 'knot_mathematical_replay_passed_pending_review' and 'exception' not in result
            and (result['first'],result['last']) == (FIRST,LAST)
            and all(result[key] == value for key,value in source.items())
            and result['stage3_review_sha256'] == knot.PINS[knot.REVIEW]
            and result['proof_acceptance'] is result['full_port_complete'] is False,
            'incomplete or unexpected joined replay')
    (plan,jobs,files,inputs,aliases,search,linked,loaded,units,prior_log,prefix) = prepare_segment(build,last)
    check_plan(plan)
    files['knot-plan.json'] = (json.dumps(plan,indent=2,sort_keys=True)+'\n').encode()
    for name,data in files.items():
        path = build/name
        require(path.resolve(strict=True) == path and path.read_bytes() == data,'wrong staged file '+name)
        inputs[str(path)] = hashlib.sha256(data).hexdigest()
    require(inputs[str(build/'knot-plan.json')] == PLAN,'wrong logged plan')
    for part in plan['segments']:
        current.source_bindings(build,part)
    logs = current.check_commands(build,jobs,result['commands'],inputs)
    require(inputs == result['inputs'] and len(logs) == 24,'wrong final file map or commands')
    current.check_search(search,aliases,inputs)
    require(current.linked_units(logs[-2].read_text()) == linked == result['baseline_units']
            and loaded+units == result['loaded_units'],'wrong OCaml registry')
    audit = audit_run(logs[-1],prior_log,linked,loaded,units,prefix,plan)
    path = build/'knot-audit.json'
    require(path.resolve(strict=True) == path and history.digest(audit) == result['audit_sha256']
            and audit == json.loads(checked_bytes(path,result['audit_sha256'])),
            'raw replay log does not reproduce the recorded joined audit')
    new_types,renamings = {},[]
    constants = definitions = 0
    for stage in audit['segments']:
        delta = stage['registrations']
        require(not new_types.keys() & delta['new_types'].keys(),'repeated type name')
        new_types.update(delta['new_types'])
        constants += delta['new_constants']
        definitions += delta['new_definitions']
        renamings.append(len(stage['renamings']))
    require(len(linked+loaded+units) == 1887 and len(renamings) == 4
            and (len(new_types),constants,definitions) == (16,556,524),'wrong joined totals')
    return dict(summary(plan),**source,registered_units=len(linked+loaded+units),
                renamings=sum(renamings),segment_renamings=renamings,new_types=new_types,
                new_constants=constants,new_definitions=definitions,audit_reproduced=True,
                result_sha256=sha(result_path),runtime_log_sha256=sha(logs[-1]),
                audit_sha256=result['audit_sha256'])


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--build',type=Path)
    parser.add_argument('--last',type=int,default=LAST,choices=[LAST])
    for row in ROWS:
        parser.add_argument(f'--through{row}',nargs=2,metavar=('BUILD','SHA256'))
    parser.add_argument('--review-sha256',help='accepted split component review digest')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--execute',action='store_true')
    mode.add_argument('--check',action='store_true')
    args = parser.parse_args(argv)
    sys.setrecursionlimit(10000)
    origins = [(Path(pair[0]),pair[1]) for row in ROWS if (pair := getattr(args,f'through{row}'))]
    if not (origins or args.build is not None or args.review_sha256 is not None or args.check or args.execute):
        print(json.dumps(static_preview(args.last),indent=2))
        return
    source = lineage(origins,args.review_sha256)
    build = args.build
    require(build == ROOT and build == build.resolve() and build.exists() == args.check,'wrong build directory')
    if args.check:
        report = reconstruct(build,args.last,lambda p,n: prepare(p,n,origins,args.review_sha256),source)
        print(json.dumps(report,indent=2))
        return
    prepared = prepare(build,args.last,origins,args.review_sha256)
    plan,jobs,_,inputs,_,_,_,loaded,units,_,_ = prepared
    require(len(units) == 76 and len(jobs) == 24,'unexpected joined preview')
    print(json.dumps(dict(summary(plan),prior_units=len(loaded),inputs=len(inputs),
                          preview_only=not args.execute,source_only=False,predecessor_checked=True)),flush=True)
    if args.execute:
        current.execute(build,prepared,audit_run,source)


if __name__ == '__main__':
    main()
