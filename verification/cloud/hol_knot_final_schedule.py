#!/usr/bin/env python3
"""Replay HOL target rows 1405–1417 from the reviewed row 1404 retry.

A source preview requires no prior build. Execution and audit require the
full authenticated chain, including the committed trace equivalence. This
component has no authority to accept the project or its correspondences.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

import hol_committed_retry_exit
import hol_knot_committed_retry as previous
import hol_knot_final as final
import hol_knot_final_segment as segment
from hol_knot_committed_retry import byte, common, current, decoder, ext, history, irun, knot, semantic, segment as committed
from hol_knot_final_segment import FIRST, LAST
from linux_job import sha
from replay_hol_stage2 import CLOUD, checked_bytes, prefix_digest, require

RESULT1404 = None
REV1404 = None
ROWS = (*previous.ROWS,1404)
PROTOCOL = previous.PROTOCOL + segment.PROTOCOL
STAGES = previous.STAGES + ('FINAL',)
COMMITTED_TEMPLATE = '290554255d15c5336a0a0f7a95f488039bafae1af19eb2da40efa0c799502b65'
HERE = Path(__file__).resolve().parent
SOURCE = Path(segment.__file__).resolve().parent
CHECKERS = {
    **previous.CHECKERS,
    CLOUD / 'hol_knot_final.py': 'bdadcbee410faa939327e81c3a6cd3b8deeb44a8050ac570857ba21fad2ea9a9',
    SOURCE / 'hol_knot_final_segment.py': '56697df3d7c9288685f6eebc1a379ef334cc2ac8536bdbec0dd684a70f31ee42',
    HERE / 'hol_final_schedule_exit.py': '00cae4593ffe66bc149fa50fa71b5f3a8adfa9f70189cfb041e9cf86a4acc960',
}


def summary():
    result = segment.summary()
    require(result == dict(inductive_relations=[],relation_witnesses=0,deferred_orders=[],contiguous_through=1417,
                           source_changes=0,statements_changed=0,generated_bindings=0,renamed_quotations=0,
                           callback_projections=list(final.PROJECTIONS)), 'wrong target coverage')
    return result


def committed_pin():
    """Check the frozen driver, allowing just the two accepted byte-chain hashes."""
    path = CLOUD / 'hol_knot_committed_retry.py'
    require(Path(previous.__file__).resolve() == path == path.resolve(strict=True),'wrong committed driver')
    data = template = path.read_bytes()
    pair = (previous.RESULT1392, previous.REV1392)
    require(pair == (None,None) or all(isinstance(pin,str) and re.fullmatch('[0-9a-f]{64}',pin)
                                       for pin in pair), 'partial committed pins')
    for key,value in zip(('RESULT1392','REV1392'),pair,strict=True):
        line = f'\n{key} = {value!r}\n'.encode()
        require(template.count(line) == 1, 'changed committed pin site')
        template = template.replace(line,f'\n{key} = None\n'.encode())
    require(hashlib.sha256(template).hexdigest() == COMMITTED_TEMPLATE, 'changed committed driver')
    return {path:hashlib.sha256(data).hexdigest()}


def controls(inputs):
    require(all(p.resolve(strict=True) == p for p in CHECKERS)
            and segment.previous is previous and segment.final is final
            and (FIRST,LAST) == (1405,1417) and (segment.AUDITOR,segment.TERMINAL) == (final.AUDITOR,final.TERMINAL)
            and segment.PROTOCOL == final.PROTOCOL and segment.TAG == final.TAG, 'different target controls')
    ext.bind(inputs,CHECKERS)
    ext.bind(inputs,committed_pin())
    previous.controls(inputs)
    ext.bind(inputs,{Path(__file__).resolve():sha(__file__)})


def selection(prior,inputs,last=LAST):
    require(type(last) is int and last == LAST,'wrong target endpoint')
    controls(inputs)
    plan,files,units,opens = segment.extension(prior,inputs)
    require(plan == final.select(prior,inputs) and units == final.units(plan)
            and opens == {u:[] for u in units[:-2]} and len(units) == 15,
            'different target selection or compiler visibility')
    return plan,files,units,opens


def static_preview(last=LAST):
    require(type(last) is int and last == LAST,'wrong target endpoint')
    rows = semantic.root({})['ordered_units']
    names = {r['unit'] for r in rows}
    needed = {u for row in rows[FIRST-1:LAST] for u in row['dependency_units']}
    prior = [rows[i-1]['unit'] for i in semantic.schedule(1,FIRST-1)] + sorted(needed-names)
    prior += [knot.ARITH_UNIT,irun.ARITH,byte.ARITH,committed.AUDITOR,committed.TERMINAL]
    plan,files,units,opens = selection(prior,{},last)
    control = segment.continuation(plan,units)
    return dict(first=FIRST,last=LAST,sources=len(plan['ordered_sources']),units=len(units),
                exports=len(plan['expected_exact_exports']),
                declarations=len(plan['expected_exact_declaration_bindings']),
                type_witnesses=len(plan['expected_type_witnesses']),**summary(),
                plan_sha256=history.digest(plan),
                observer_sha256=hashlib.sha256(files[segment.AUDITOR.lower()+'.ml']).hexdigest(),
                continuation_sha256=hashlib.sha256(control).hexdigest(),
                preview_only=True,source_only=True,predecessor_checked=False,
                proof_acceptance=False,full_port_complete=False)


def lineage(origins,review_sha256):
    require(all(isinstance(pin,str) and re.fullmatch('[0-9a-f]{64}',pin)
                for pin in (RESULT1404,REV1404,previous.RESULT1392,previous.REV1392))
            and len(origins) == len(ROWS) == len({p for p,_ in origins})
            and review_sha256 == REV1404 and origins[-1][1] == RESULT1404, 'wrong origins or row 1404 review')
    return dict(previous.lineage(origins[:-1],previous.REV1392),
                knot1404_result_sha256=RESULT1404,knot1404_review_sha256=REV1404)


def check_review(record,audit,origins):
    """Bind the accepted component to its exact reconstructed replay and witness map."""
    for item in (record,audit):
        require(item['full_port_complete'] is item['proof_acceptance'] is False
                and item['diagnostic_normalization'] is True
                and all(type(item[key]) is int for key in ('first','last','type_witnesses','commands',
                        'relation_witnesses','contiguous_through','source_changes','statements_changed',
                        'generated_bindings','renamed_quotations'))
                and (item['first'],item['last']) == (1393,1404)
                and item['commands'] == 7 and item['type_witnesses'] == 6
                and all(item[k] == v for k,v in previous.summary().items()),
                'incorrect committed coverage or normalized witnesses')
    reg = committed.reg
    require(record['component_replay_accepted'] is True and audit['audit_reproduced'] is True
            and record['previous_review_sha256'] == previous.REV1392
            and record['mathematical_prefix_before'] == record['mathematical_sources_before'] == 1733
            and record['mathematical_prefix_after'] == record['mathematical_sources_after'] == 1745
            and record['mathematical_sources_added'] == audit['sources'] == 12
            and record['registered_units_before'] == 1858
            and record['registered_units_after'] == audit['registered_units'] == 1872
            and record['closed_exports'] == audit['exports'] == 99
            and record['declarations'] == audit['declarations'] == 82
            and record['bodies'] == dict(new_definition=66,new_recursive_definition=16)
            and type(record['new_type_operators']) is int and record['new_type_operators'] == 3
            and record['checked_types'] == audit['new_types'] == dict.fromkeys(reg.SPECS,0)
            and record['new_basic_definitions'] == audit['new_definitions'] == 115
            and record['new_constants'] == audit['new_constants'] == 121
            and record['preserved_axioms'] == 3 and record['preserved_rewrites'] == 34
            and record['snapshots'] == dict(BYTES=[3,3247,34,96,3433],COMMITTED=[3,3362,34,99,3554])
            and len(record['generated_type_renamings']) == audit['renamings']
            and record['checked_union_heads'] == list(irun.sources.UNION)
            and record['checked_history_heads'] == sorted(previous.previous.previous.previous.HISTORY_HEADS)
            and record['checked_history_dependencies'] == semantic.FUTURE
            and record['observer_sha256'] == committed.OBSERVER
            and record['abbreviations'] == dict(snapshots=15,added=[reg.PACKET],
                final_names=['nat_pin_set','source_promise_payload',reg.PACKET,'string'],full_port_complete=False),
            'incomplete committed review')
    require(audit['result_sha256'] == RESULT1404 and audit['plan_sha256'] == committed.PLAN
            and all(audit[k] == v for k,v in previous.lineage(origins[:-1],previous.REV1392).items())
            and all(record[k] == audit[k] for k in ('result_sha256','audit_sha256',
                                                      'plan_sha256','runtime_log_sha256')),
            'committed evidence mismatch')
    replay = json.loads(checked_bytes(origins[-1][0]/'knot-audit.json',audit['audit_sha256']))
    delta = replay['registrations']
    witnesses = replay['auxiliary_witnesses']
    types = [reg.OWNER+'.'+name+suffix for name in reg.SPECS for suffix in ('_INDUCT','_RECURSION')]
    names = reg.ORIGINAL + reg.EXPANDED + [reg.EQUIV] + types
    require(replay['diagnostic_normalization'] is True
            and replay['proof_acceptance'] is replay['full_port_complete'] is delta['full_port_complete'] is False
            and replay['abbreviations'] == record['abbreviations']
            and record['constructor_links'] == delta['constructor_links'] and len(delta['constructor_links']) == 16
            and record['checked_types'] == delta['new_types']
            and record['new_constants'] == delta['new_constants'] and delta['new_definitions'] == 115
            and record['bodies'] == Counter(delta['declaration_bodies'].values())
            and record['registered_body_sha256'] == replay['registered_body_sha256'] ==
                delta['registered_body_sha256'] == previous.BODY_SHA
            and record['registered_witnesses'] == delta['registered_witnesses'] == reg.EXPANDED
            and delta['relations'] == [committed.model.HEAD] and delta['witnesses'] == names
            and len(names) == len(set(names)) == 13 and set(names) == set(witnesses)
            and replay['witnesses'] == {k:witnesses[k] for k in types}
            and record['relation_sha256'] == history.digest(replay['relation'])
            and replay['relation']['name'] == reg.ORIGINAL[0]
            and replay['relation']['quotation_sha256'] == committed.tail.COMMITTED
            and replay['relation']['actual']['hex'] == witnesses[reg.ORIGINAL[0]]
            and record['generated_type_renamings'] == [r['name'] for r in replay['renamings']]
            and record['generated_type_renamings'][-1:] == [reg.ORIGINAL[0]]
            and len(replay['renamings'][-1]['mapping']) == 1
            and record['auxiliary_witness_sha256'] == {
                k:hashlib.sha256(bytes.fromhex(v)).hexdigest() for k,v in witnesses.items()},
            'different committed equivalence or witnesses')
    for group in ('exports','declarations'):
        changes = [row['name'] for row in replay[group] if row['actual']['hex'] != row['expected']['hex']]
        require(len(replay[group]) == audit[group] and record['binder_changes'][group] == changes
                and record['alpha_renamed_'+group] == len(changes),'different committed binder changes')


def prepare(build,last,origins,review_sha256):
    require(type(last) is int and last == LAST,'wrong target endpoint')
    lineage(origins,review_sha256)
    require(Path(__file__).resolve() == CLOUD / 'hol_knot_final_schedule.py'
            and all(Path(m.__file__).resolve() == CLOUD / Path(m.__file__).name
                    for m in (previous,committed,segment,segment.terms,final,final.types,final.abbrevs,
                              final.audit,final.base,final.tail,final.s3,byte,decoder,irun,history,common,semantic,current,knot,
                              hol_committed_retry_exit,ext,irun.sources,irun.audit)),
            'expected installed replay modules')
    require(origins[-1][0] == Path('/workspace/.proof-native/hol-rows-1393-1404-v3'),
            'wrong committed version')
    pins = {}
    controls(pins)
    jobs,files,inputs,aliases,search,linked,loaded,prior_log,prefix = common.reviewed_recipe(
        build,origins,previous,1404,REV1404,previous.REV1392,hol_committed_retry_exit,
        check_review,committed,1858,1872)
    ext.bind(inputs,pins)
    plan,extra,units,opens = selection(linked+loaded,inputs,last)
    require(not files.keys() & extra.keys(), 'duplicate staged file')
    files.update(extra)
    files[ext.BOOT] += segment.continuation(plan,units)
    jobs = common.schedule(build,jobs,units,opens,committed,segment)
    require(len(jobs) == 7, 'wrong target schedule length')
    return plan,jobs,files,inputs,aliases,search,linked,loaded,units,prior_log,prefix


def audit_run(log,prior_log,linked,loaded,units,prefix,plan):
    require(prior_log is not None and loaded[-2:] == [committed.AUDITOR,committed.TERMINAL]
            and len(linked) == 428 and len(linked+loaded) == 1872, 'missing committed replay')
    segment.staged_bindings(log.parents[2],plan)
    with prior_log.open('rb') as before, log.open('rb') as after:
        require(prefix_digest(before) == prefix_digest(after) == prefix,'changed HOL prefix')
        old,new,rows = common.snapshots(before,after,STAGES,PROTOCOL)
    report = segment.audit_records(old,new,plan,rows,linked+loaded,units)
    delta = report['registrations']
    require(report['proof_acceptance'] is report['full_port_complete'] is False
            and report['inherited_body_sha256'] == previous.BODY_SHA
            and report['callback_projections'] == list(final.PROJECTIONS)
            and len(report['exports']) == 77 and len(report['declarations']) == 67
            and list(report['witnesses']) == plan['expected_type_witnesses'] and len(report['witnesses']) == 2
            and delta['new_types'] == {final.NAME:0} and delta['new_constants'] == 71
            and delta['new_definitions'] == 69,'wrong final registrations')
    return report


def reconstruct(build,last,prepare_segment,source):
    require(type(last) is int and last == LAST,'wrong target endpoint')
    return dict(current.reconstruct(build,FIRST,last,prepare_segment,audit_run,source),**summary())


def main(argv=None):
    return common.main(sys.modules[__name__],argv)


if __name__ == '__main__':
    main()
