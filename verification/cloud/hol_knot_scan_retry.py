#!/usr/bin/env python3
"""Continue the reviewed HOL split replay with rows 1351–1363.

The default preview checks only source, observer and schedule inputs.
Execution and reconstruction require the accepted 1350 evidence.
"""
import hashlib
import json
from pathlib import Path
import re
import sys

import hol_split_retry_exit
import hol_knot_split_retry as previous
import hol_knot_scan_segment as scan
import hol_knot_scan_value as nested
from hol_knot_split_retry import common, current, decoder, ext, history, irun, knot, semantic, split
from hol_knot_scan_segment import FIRST, LAST
from linux_job import sha
from replay_hol_stage2 import CLOUD, checked_bytes, prefix_digest, require

RESULT1350 = None
REV1350 = None
ROWS = (*previous.ROWS,1350)
SPLIT_TEMPLATE = '9f9531752b82f5614eec54ba1b6e94a0871be6d5dfb6aaa7c82fa954d9ddcaca'
HERE = Path(__file__).resolve().parent
CHECKERS = {
    **previous.CHECKERS,
    CLOUD / 'hol_knot_tail_sources.py': 'b63e7a8c2843f17c8086c269a5dbe159f78bf2849cd4c2b80c984224bb7520ba',
    CLOUD / 'hol_knot_scan_segment.py': '120309da080b5a02997b10b69e725bccf406cbd3d8242fe1edde6ac5694cdbac',
    CLOUD / 'hol_knot_scan_types.py': '530ca214e3ac76e3c2b81a3aa9e80ac80cdafdfab281a21f5e035d9fcec76e74',
    CLOUD / 'hol_knot_scan_terms.py': '13c8567478e1f12037bb6aa3c16b0c190d89afaf261ae1e9f49201e4932b4931',
    CLOUD / 'hol_knot_scan_value.py': '4b262b193ed631f19e598d0a34d7b5f78dec0226679fc9da331258cd68358ce6',
    CLOUD / 'hol_knot_scan_sorted.py': 'b22c38195dafe5edd54b74fe64b19cc7256ea0167038c422827d5d5b479a74f2',
    HERE / 'hol_scan_retry_exit.py': 'c0cc4663d2757cc2d75967ae3acc521d7a68a00e643f1831b81866489d26525c',
    CLOUD/'hol_knot_scan_schedule.py': '9ee023bd63f2932a939936c88c808561693118552ca6d9ae8b9739df6ceb2aa6',
    CLOUD/'hol_scan_schedule_exit.py': 'dcf2e72660f9c969d347222ee7d1d0fb5edc13e2c0858ef9d5411790a72aa00a',
}
PROTOCOL = previous.PROTOCOL + scan.PROTOCOL
STAGES = previous.STAGES + ('SCAN',)


def summary():
    return dict(inductive_relations=[],relation_witnesses=0,deferred_orders=[],contiguous_through=LAST,
                source_changes=0,statements_changed=0)


def split_pin():
    """Reverse exactly the two expected predecessor digests and check the original template."""
    path = CLOUD / 'hol_knot_split_retry.py'
    require(Path(previous.__file__).resolve() == path == path.resolve(strict=True), 'wrong split location')
    data = template = path.read_bytes()
    pair = (previous.RESULT1128, previous.REV1128)
    require(pair == (None,None) or all(isinstance(pin,str) and re.fullmatch('[0-9a-f]{64}',pin)
                                       for pin in pair), 'partial split pins')
    for key, value in zip(('RESULT1128','REV1128'),pair,strict=True):
        line = f'\n{key} = {value!r}\n'.encode()
        require(template.count(line) == 1, 'changed split pin site')
        template = template.replace(line, f'\n{key} = None\n'.encode())
    require(hashlib.sha256(template).hexdigest() == SPLIT_TEMPLATE, 'changed split driver')
    return {path:hashlib.sha256(data).hexdigest()}


def controls(inputs):
    require(all(p.resolve(strict=True) == p for p in CHECKERS),'aliased scan control')
    ext.bind(inputs, CHECKERS)
    ext.bind(inputs, split_pin())
    previous.controls(inputs)
    ext.bind(inputs, {Path(__file__).resolve():sha(__file__)})


def selection(prior, inputs, last=LAST):
    require(type(last) is int and last == LAST, 'wrong scan endpoint')
    controls(inputs)
    return scan.extension(prior,inputs)


def static_preview(last=LAST):
    require(type(last) is int and last == LAST, 'wrong scan endpoint')
    rows = semantic.root({})['ordered_units']
    names = {r['unit'] for r in rows}
    needed = {u for row in rows[FIRST-1:LAST] for u in row['dependency_units']}
    prior = [rows[i-1]['unit'] for i in semantic.schedule(1,FIRST-1)] + sorted(needed-names)
    prior += [knot.ARITH_UNIT, irun.ARITH, split.AUDITOR, split.TERMINAL]
    plan, files, units, opens = selection(prior,{},last)
    control = scan.continuation(plan,units)
    return dict(first=FIRST, last=LAST, sources=len(plan['ordered_sources']), units=len(units),
                exports=len(plan['expected_exact_exports']),
                declarations=len(plan['expected_exact_declaration_bindings']),
                type_witnesses=len(plan['expected_type_witnesses']), **summary(),
                plan_sha256=history.digest(plan),
                observer_sha256=hashlib.sha256(files[scan.AUDITOR.lower()+'.ml']).hexdigest(),
                continuation_sha256=hashlib.sha256(control).hexdigest(),
                preview_only=True, source_only=True, predecessor_checked=False,
                proof_acceptance=False, full_port_complete=False)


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
            and record['observer_sha256'] == split.OBSERVER
            and record['abbreviations'] == dict(snapshots=226,added=[],
                final_names=['nat_pin_set','source_promise_payload','string'],full_port_complete=False),
            'incomplete split review')
    require(audit['result_sha256'] == RESULT1350 and audit['plan_sha256'] == split.PLAN
            and all(audit[k] == v for k,v in previous.lineage(origins[:-1],previous.REV1128).items())
            and all(record[k] == audit[k] for k in ('result_sha256','audit_sha256',
                                                      'plan_sha256','runtime_log_sha256')),
            'split evidence mismatch')
    replay = json.loads(checked_bytes(origins[-1][0]/'knot-audit.json',audit['audit_sha256']))
    names = replay['auxiliary_witnesses']
    alias, = [n for n in replay['combined_registrations']['auxiliaries'] if re.fullmatch('_[0-9]+',n)]
    require(len(names) == 11 and record['checked_constructor_alias'] == alias
            and record['generated_type_renamings'] == [r['name'] for r in replay['renamings']]
            and record['auxiliary_witness_sha256'] == {
                k:hashlib.sha256(bytes.fromhex(v)).hexdigest() for k,v in names.items()},
            'different reviewed split witnesses')


def prepare(build, last, origins, review_sha256):
    require(type(last) is int and last == LAST, 'wrong scan endpoint')
    lineage(origins,review_sha256)
    require(Path(__file__).resolve() == CLOUD / 'hol_knot_scan_retry.py'
            and all(Path(m.__file__).resolve() == CLOUD / Path(m.__file__).name
                    for m in (previous,scan,scan.types,scan.terms,scan.ordering,scan.tail,nested,split,decoder,irun,history,common,semantic,current,knot,
                              hol_split_retry_exit,ext,irun.sources,irun.audit)),
            'expected installed replay modules')
    require(origins[-1][0] == Path('/workspace/.proof-native/hol-rows-1129-1350-v2'),
            'wrong split version')
    pins = {}
    controls(pins)
    jobs,files,inputs,aliases,search,linked,loaded,prior_log,prefix = common.reviewed_recipe(
        build,origins,previous,1350,REV1350,previous.REV1128,hol_split_retry_exit,
        check_review,split,1586,1811)
    ext.bind(inputs,pins)
    plan,extra,units,opens = selection(linked+loaded,inputs,last)
    require(not files.keys() & extra.keys(), 'duplicate staged file')
    files.update(extra)
    files[ext.BOOT] += scan.continuation(plan,units)
    jobs = common.schedule(build,jobs,units,opens,split,scan)
    require(len(jobs) == 10, 'wrong schedule length')
    return plan,jobs,files,inputs,aliases,search,linked,loaded,units,prior_log,prefix


def audit_run(log, prior_log, linked, loaded, units, prefix, plan):
    require(prior_log is not None and loaded[-2:] == [split.AUDITOR,split.TERMINAL],
            'missing split replay')
    scan.staged_bindings(log.parents[2],plan)
    with prior_log.open('rb') as before, log.open('rb') as after:
        require(prefix_digest(before) == prefix_digest(after) == prefix, 'changed HOL prefix')
        old,new,rows = common.snapshots(before,after,STAGES,PROTOCOL)
    return scan.audit_records(old,new,plan,rows,linked+loaded,units)


def reconstruct(build, last, prepare_segment, source):
    require(type(last) is int and last == LAST, 'wrong scan endpoint')
    return dict(current.reconstruct(build,FIRST,last,prepare_segment,audit_run,source),**summary())


def main(argv=None):
    return common.main(sys.modules[__name__],argv)


if __name__ == '__main__':
    main()
