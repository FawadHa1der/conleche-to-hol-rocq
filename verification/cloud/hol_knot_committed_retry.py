#!/usr/bin/env python3
"""Replay the normalized commitment segment after the reviewed retry chain.

The normalized observer, mathematical checks, witness count and CLI summary
are unchanged. Bind the complete 1364–1392 v2 receipt and all earlier origins.
"""
import hashlib
import json
from pathlib import Path
import re
import sys

import hol_bytes_retry_exit
import hol_knot_bytes_retry as previous
import hol_knot_committed_normalized_schedule as normalized
from hol_knot_committed_normalized_schedule import (
    FIRST, LAST, ROWS, STAGES, PROTOCOL, BODY_SHA, base, original, byte, segment,
    common, current, decoder, ext, history, irun, knot, semantic, summary,
    audit_run, check_bridge, reconstruct,
)
from linux_job import sha
from replay_hol_stage2 import CLOUD, checked_bytes, require

RESULT1392 = None
REV1392 = None
BYTES_TEMPLATE = 'd2f1311c57b8bcbb073962af732af0f3dc5ab91ca788b60ac88d4c791138a9cd'
HERE = Path(__file__).resolve().parent
PREV = Path(previous.__file__).resolve().parent
NORMALIZED = Path(normalized.__file__).resolve().parent
CHECKERS = {
    **normalized.CHECKERS,
    **previous.CHECKERS,
    NORMALIZED/'hol_knot_committed_normalized_schedule.py': 'de5e74e13b4d208837d69969ceef27d2cff0d8d01dd928d5d1c29e082633305d',
    HERE/'hol_committed_retry_exit.py': 'b6789f71038f86ddf968c6d52a9a368f6ea3c279509e46d7c9d785127dd2407b',
}


def bytes_pin():
    """Reverse exactly the two expected predecessor digests and check the original template."""
    path = PREV / 'hol_knot_bytes_retry.py'
    require(Path(previous.__file__).resolve() == path == path.resolve(strict=True), 'wrong byte location')
    data = template = path.read_bytes()
    pair = (previous.RESULT1363, previous.REV1363)
    require(pair == (None,None) or all(isinstance(pin,str) and re.fullmatch('[0-9a-f]{64}',pin)
                                       for pin in pair), 'partial byte pins')
    for key, value in zip(('RESULT1363','REV1363'),pair,strict=True):
        line = f'\n{key} = {value!r}\n'.encode()
        require(template.count(line) == 1, 'changed byte pin site')
        template = template.replace(line, f'\n{key} = None\n'.encode())
    require(hashlib.sha256(template).hexdigest() == BYTES_TEMPLATE, 'changed byte retry')
    return {path:hashlib.sha256(data).hexdigest()}


def controls(inputs):
    require(all(path.resolve(strict=True) == path for path in CHECKERS)
            and all(CHECKERS[p] == v for p,v in normalized.CHECKERS.items())
            and STAGES == previous.STAGES + ('COMMITTED',)
            and PROTOCOL == previous.PROTOCOL + segment.PROTOCOL
            and ROWS == (*previous.ROWS,1392)
            and previous.segment is byte, 'unexpected retry control or protocol')
    ext.bind(inputs,CHECKERS)
    ext.bind(inputs,bytes_pin())
    previous.controls(inputs)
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


def prepare(build, last, origins, review_sha256):
    require(type(last) is int and last == LAST, 'wrong commitment endpoint')
    lineage(origins,review_sha256)
    require(Path(__file__).resolve() == CLOUD / 'hol_knot_committed_retry.py'
            and all(Path(m.__file__).resolve() == CLOUD / Path(m.__file__).name
                    for m in (previous,normalized,original,segment,segment.publication,base,
                              base.model,base.norm,base.reg,base.tactics,
                              base.tail,byte,decoder,irun,history,common,semantic,current,knot,
                              hol_bytes_retry_exit,ext,irun.sources,irun.audit)),
            'expected installed replay modules')
    require(origins[-1][0] == Path('/workspace/.proof-native/hol-rows-1364-1392-v2'),
            'wrong byte version')
    pins = {}
    controls(pins)
    jobs,files,inputs,aliases,search,linked,loaded,prior_log,prefix = common.reviewed_recipe(
        build,origins,previous,1392,REV1392,previous.REV1363,hol_bytes_retry_exit,
        check_review,byte,1826,1858)
    ext.bind(inputs,pins)
    plan,extra,units,opens = selection(linked+loaded,inputs,last)
    require(not files.keys() & extra.keys(), 'duplicate staged file')
    files.update(extra)
    files[ext.BOOT] += segment.continuation(plan,units)
    jobs = common.schedule(build,jobs,units,opens,byte,segment)
    require(len(jobs) == 7, 'wrong schedule length')
    return plan,jobs,files,inputs,aliases,search,linked,loaded,units,prior_log,prefix


def main(argv=None):
    return common.main(sys.modules[__name__],argv)


if __name__ == '__main__':
    main()
