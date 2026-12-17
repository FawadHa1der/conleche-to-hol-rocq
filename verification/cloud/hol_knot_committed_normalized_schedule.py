#!/usr/bin/env python3
"""Replay rows 1393–1404 via a universally proved commitment equivalence.

This separate driver requires both triples and their equivalence. The original
driver continues to reject normalized plans. The isolated row 1393 diagnostic
has no proof or registry credit. Its canonical term fingerprint is compared
to the fresh primitive definition after exact typed checks.
"""
import hashlib
import json
from pathlib import Path
import re
import sys

import hol_bytes_schedule_exit
import hol_knot_bytes_schedule as previous
import hol_knot_committed_schedule as original
import hol_knot_committed_normalized as segment
from hol_knot_committed_schedule import (FIRST, LAST, ROWS, STAGES, PROTOCOL, byte,
    common, current, decoder, ext, history, irun, knot, semantic, segment as base)
from linux_job import sha
from replay_hol_stage2 import CLOUD, checked_bytes, prefix_digest, require

RESULT1392 = None
REV1392 = None
# See evidence/hol-rows-1393-focus-v1, for context only. The fingerprint
# applies to the canonical closed body; no isolated signature is imported.
BODY_SHA = 'a7209244da787decf9e41cf6bc56ba9fcc724173e065818ee512c954451f2d8f'
HERE = Path(__file__).resolve().parent
ORIGINAL = Path(original.__file__).resolve().parent
SOURCE = Path(segment.__file__).resolve().parent
CHECKERS = {
    **original.CHECKERS,
    ORIGINAL / 'hol_knot_committed_schedule.py': '638d325d25c20ad630592ddb62928704b969b7adc528b795f9e2deaff0c009b3',
    SOURCE / 'hol_knot_committed_normalized.py': '934aa26180aadbfc216f65a15452215bf82fef3b6135ab19b30609a3366f5d1c',
    SOURCE / 'hol_committed_publication.py': 'e8ee58787e678f814214da0e872d36cafd741d017ac4587e2f6a80bc6468feda',
    HERE / 'hol_committed_normalized_schedule_exit.py': 'd3c9d46f39f0d870f08eaeb6bc385ba89b2189ce2650b66a11ccb98d45ff3b0f',
}


def summary():
    result = segment.summary()
    require(result['inductive_relations'] == [base.model.HEAD]
            and result['relation_witnesses'] == 7 and result['generated_bindings'] == 4
            and result['registered_body_sha256'] == BODY_SHA and result['diagnostic_normalization'] is True
            and result['source_changes'] == 2 and result['statements_changed'] == 0
            and result['renamed_quotations'] == 0 and result['contiguous_through'] == LAST
            and result['deferred_orders'] == [], 'unexpected normalized coverage')
    return result


def controls(inputs):
    ext.bind(inputs,CHECKERS)
    original.controls(inputs)
    ext.bind(inputs,{Path(__file__).resolve():sha(__file__)})


def selection(prior,inputs,last=LAST):
    require(type(last) is int and last == LAST,'wrong normalized commitment endpoint')
    controls(inputs)
    plan,files,units,opens = segment.extension(prior,inputs)
    require(plan['committed_normalization'] is True and history.digest(plan) == segment.PLAN
            and segment.base is base and segment.PROTOCOL == base.PROTOCOL
            and (segment.FIRST,segment.LAST) == (FIRST,LAST)
            and segment.AUDITOR == base.AUDITOR and segment.TERMINAL == base.TERMINAL,
            'wrong normalized extension')
    return plan,files,units,opens


def static_preview(last=LAST):
    require(type(last) is int and last == LAST, 'wrong commitment endpoint')
    rows = semantic.root({})['ordered_units']
    names = {r['unit'] for r in rows}
    needed = {u for row in rows[FIRST-1:LAST] for u in row['dependency_units']}
    prior = [rows[i-1]['unit'] for i in semantic.schedule(1,FIRST-1)] + sorted(needed-names)
    prior += [knot.ARITH_UNIT, irun.ARITH, byte.ARITH, byte.AUDITOR, byte.TERMINAL]
    plan, files, units, opens = selection(prior,{},last)
    control = segment.continuation(plan,units)
    return dict(first=FIRST, last=LAST, sources=len(plan['ordered_sources']), units=len(units),
                exports=len(plan['expected_exact_exports']),
                declarations=len(plan['expected_exact_declaration_bindings']),
                type_witnesses=len(plan['expected_type_witnesses']), **summary(),
                plan_sha256=history.digest(plan),
                observer_sha256=hashlib.sha256(files[segment.AUDITOR.lower()+'.ml']).hexdigest(),
                continuation_sha256=hashlib.sha256(control).hexdigest(),
                preview_only=True, source_only=True, predecessor_checked=False,
                proof_acceptance=False, full_port_complete=False)


def lineage(origins, review_sha256):
    require(all(isinstance(pin,str) and re.fullmatch('[0-9a-f]{64}',pin)
                for pin in (RESULT1392, REV1392, previous.RESULT1363, previous.REV1363))
            and len(origins) == len(ROWS) == len({p for p,_ in origins})
            and review_sha256 == REV1392 and origins[-1][1] == RESULT1392,
            'wrong origins or row 1392 review')
    return dict(previous.lineage(origins[:-1],previous.REV1363),
                knot1392_result_sha256=RESULT1392,knot1392_review_sha256=REV1392)


def check_review(record,audit,origins):
    for item in (record,audit):
        require(item['full_port_complete'] is item['proof_acceptance'] is False
                and all(type(item[key]) is int for key in ('first','last','type_witnesses','commands',
                        'relation_witnesses','contiguous_through','source_changes','statements_changed',
                        'generated_bindings','renamed_quotations'))
                and (item['first'],item['last']) == (1364,1392)
                and item['commands'] == 12 and item['type_witnesses'] == 6
                and all(item[k] == v for k,v in previous.summary().items()),
                'incorrect byte coverage or witnesses')
    require(record['component_replay_accepted'] is True and audit['audit_reproduced'] is True
            and record['previous_review_sha256'] == previous.REV1363
            and record['mathematical_prefix_before'] == record['mathematical_sources_before'] == 1704
            and record['mathematical_prefix_after'] == record['mathematical_sources_after'] == 1733
            and record['mathematical_sources_added'] == audit['sources'] == 29
            and record['registered_units_before'] == 1826
            and record['registered_units_after'] == audit['registered_units'] == 1858
            and record['closed_exports'] == audit['exports'] == 213
            and record['declarations'] == audit['declarations'] == 62
            and record['bodies'] == dict(new_definition=47,new_recursive_definition=17)
            and type(record['new_type_operators']) is int and record['new_type_operators'] == 3
            and record['checked_types'] == audit['new_types'] == dict.fromkeys(byte.types.SPECS,0)
            and record['new_basic_definitions'] == audit['new_definitions'] == 78
            and record['new_constants'] == audit['new_constants'] == 84
            and record['preserved_axioms'] == 3 and record['preserved_rewrites'] == 34
            and record['snapshots'] == dict(SCAN=[3,3169,34,93,3349],BYTES=[3,3247,34,96,3433])
            and len(record['generated_type_renamings']) == audit['renamings']
            and record['checked_union_heads'] == list(irun.sources.UNION)
            and record['checked_history_heads'] == sorted(previous.previous.previous.HISTORY_HEADS)
            and record['checked_history_dependencies'] == semantic.FUTURE
            and record['observer_sha256'] == byte.OBSERVER
            and record['abbreviations'] == dict(snapshots=33,added=[],
                final_names=['nat_pin_set','source_promise_payload','string'],full_port_complete=False),
            'incomplete byte review')
    require(audit['result_sha256'] == RESULT1392 and audit['plan_sha256'] == byte.PLAN
            and all(audit[k] == v for k,v in previous.lineage(origins[:-1],previous.REV1363).items())
            and all(record[k] == audit[k] for k in ('result_sha256','audit_sha256',
                                                      'plan_sha256','runtime_log_sha256')),
            'byte evidence mismatch')
    replay = json.loads(checked_bytes(origins[-1][0]/'knot-audit.json',audit['audit_sha256']))
    witnesses = replay['witnesses']
    require(len(witnesses) == 6 and record['constructor_links'] == replay['registrations']['constructor_links']
            and record['prepared_closures_sha256'] == history.digest(replay['prepared_closures'])
            and [row['name'] for row in replay['prepared_closures']] == list(byte.prepared.SPECS)
            and record['hoist'] == replay['hoist'] and record['prelude'] == replay['prelude']
            and record['hoist']['old_head'] == byte.mapping.OLD
            and record['hoist']['new_head'] == byte.mapping.NEW
            and record['hoist']['declaration'] == byte.mapping.DECL
            and record['prelude']['upstream_sha256'] == byte.tail.PRELUDE
            and record['prelude']['lines'] == 253 and record['prelude']['bytes'] == 15700
            and record['prelude']['lines_equation_bytes'] == 5630365
            and record['prelude']['lines_equation_sha256'] ==
                '1af612ff27a40681a1e7fddaaf1b2fdd524d3235345a36fd0b4ca59f21535191'
            and record['prelude']['proof_acceptance'] is record['prelude']['full_port_complete'] is False
            and record['generated_type_renamings'] == [r['name'] for r in replay['renamings']]
            and record['auxiliary_witness_sha256'] == {
                k:hashlib.sha256(bytes.fromhex(v)).hexdigest() for k,v in witnesses.items()},
            'different reviewed byte witnesses')


def check_bridge(state,plan,report):
    """Recheck induction, cases and the equivalence on the actual registry and propositions."""
    m,r = base.model,base.reg
    proofs = report['auxiliary_witnesses']
    delta = report['registrations']
    expected = r.ORIGINAL + r.EXPANDED + [r.EQUIV] + plan['expected_type_witnesses']
    require(plan['committed_normalization'] is report['diagnostic_normalization'] is True
            and len(expected) == len(set(expected)) == 13
            and delta['witnesses'] == expected and set(proofs) == set(expected)
            and delta['relations'] == [m.HEAD] and delta['registered_witnesses'] == r.EXPANDED
            and report['witnesses'] == {key:proofs[key] for key in plan['expected_type_witnesses']}
            and report['relation']['actual']['hex'] == proofs[r.ORIGINAL[0]]
            and report['relation']['name'] == r.ORIGINAL[0]
            and report['relation']['quotation_sha256'] == base.tail.COMMITTED
            and report['proof_acceptance'] is report['full_port_complete'] is False,
            'incomplete normalized relation evidence')
    defs = [d for d in state['terms']['DEFINITION'] if d['alpha'][1][2][:2] == ('c',m.HEAD)]
    require(len(defs) == 1 and defs[0]['free_variables'] == 0
            and defs[0]['alpha'][1][2][2] == m.HEAD_TYPE,
            'wrong normalized definition count, binding or type')
    rhs = defs[0]['alpha'][2]
    m.check_registered(state,{m.HEAD:rhs},[proofs[name] for name in r.EXPANDED],normalized=True)
    m.check_bridge(state,[proofs[name] for name in r.ORIGINAL],proofs[r.EQUIV])
    canonical = json.dumps(rhs,separators=(',',':')).encode()
    require(hashlib.sha256(canonical).hexdigest() == report['registered_body_sha256']
            == delta['registered_body_sha256'] == BODY_SHA,
            'wrong registered commitment fingerprint')


def prepare(build, last, origins, review_sha256):
    require(type(last) is int and last == LAST, 'wrong commitment endpoint')
    lineage(origins,review_sha256)
    require(Path(__file__).resolve() == CLOUD / 'hol_knot_committed_normalized_schedule.py'
            and all(Path(m.__file__).resolve() == CLOUD / Path(m.__file__).name
                    for m in (previous,original,segment,segment.publication,base,
                              base.model,base.norm,base.reg,base.tactics,
                              base.tail,byte,decoder,irun,history,common,semantic,current,knot,
                              hol_bytes_schedule_exit,ext,irun.sources,irun.audit)),
            'expected installed replay modules')
    pins = {}
    controls(pins)
    jobs,files,inputs,aliases,search,linked,loaded,prior_log,prefix = common.reviewed_recipe(
        build,origins,previous,1392,REV1392,previous.REV1363,hol_bytes_schedule_exit,
        check_review,byte,1826,1858)
    ext.bind(inputs,pins)
    plan,extra,units,opens = selection(linked+loaded,inputs,last)
    require(not files.keys() & extra.keys(), 'duplicate staged file')
    files.update(extra)
    files[ext.BOOT] += segment.continuation(plan,units)
    jobs = common.schedule(build,jobs,units,opens,byte,segment)
    require(len(jobs) == 7, 'wrong schedule length')
    return plan,jobs,files,inputs,aliases,search,linked,loaded,units,prior_log,prefix


def audit_run(log, prior_log, linked, loaded, units, prefix, plan):
    require(prior_log is not None and loaded[-2:] == [byte.AUDITOR,byte.TERMINAL],
            'missing byte replay')
    require(plan['committed_normalization'] is True and history.digest(plan) == segment.PLAN,
            'wrong normalized replay plan')
    segment.staged_bindings(log.parents[2],plan)
    with prior_log.open('rb') as before, log.open('rb') as after:
        require(prefix_digest(before) == prefix_digest(after) == prefix, 'changed HOL prefix')
        old,new,rows = common.snapshots(before,after,STAGES,PROTOCOL)
    report = segment.audit_records(old,new,plan,rows,linked+loaded,units)
    check_bridge(new,plan,report)
    return report


def reconstruct(build, last, prepare_segment, source):
    require(type(last) is int and last == LAST, 'wrong commitment endpoint')
    return dict(current.reconstruct(build,FIRST,last,prepare_segment,audit_run,source),**summary())


def main(argv=None):
    return common.main(sys.modules[__name__],argv)


if __name__ == '__main__':
    main()
