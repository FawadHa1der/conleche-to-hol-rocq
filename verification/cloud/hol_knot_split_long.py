#!/usr/bin/env python3
"""Continue the scheduled HOL kernel replay from 1128 through 1350.

Allow 3600 seconds only for the final ocamlrun, within the same 7200-second budget.
Use the authenticated history predecessor and the original split witnesses.
The argument-free preview validates only sources and generated controls.
"""
import hashlib
from pathlib import Path
import re
import sys

import hol_history_retry_exit
import hol_knot_history_retry as previous
import hol_knot_split_segment as split
from hol_knot_history_retry import common, current, decoder, ext, history, irun, knot, semantic
from hol_knot_split_segment import FIRST, LAST, tactics
from linux_job import sha
from replay_hol_stage2 import CLOUD, prefix_digest, require

RESULT1128 = '8e532ac66afcc1723dc8dbab13a9f77e9c2a849a7c10a5fc3eeff5c94027366d'
REV1128 = 'e31098d1b19f8bace83446fe814c708a8a020ee2a76c21240f0f5c2fae43ea1f'
ROWS = (*previous.ROWS, 1128)
HISTORY_TEMPLATE = 'be7b5a6973e2cc95be7cae881211e731ee5e9a86fe6f2eb2ccb0e05986a88bab'
HERE = Path(__file__).resolve().parent
CHECKERS = {
    **previous.CHECKERS,
    CLOUD / 'hol_knot_split_segment.py': 'e023e56e6132a7da20a1230daa473a9de5af6312113372159dd9354ab89a3c16',
    CLOUD / 'hol_split_tactics.py': 'f51d4e4cea4c578658a277419d823b9a4457fb7890ce37d35d36be2d04b022a5',
    HERE / 'hol_split_long_exit.py': '08b6ae49821f1042ddf447c8ebd52fa2ed035f1227ad8c5a742acf0e842da770',
    CLOUD/'hol_knot_split_retry.py': '9f9531752b82f5614eec54ba1b6e94a0871be6d5dfb6aaa7c82fa954d9ddcaca',
    CLOUD/'hol_split_retry_exit.py': '518697ce6b9e649ce74cf08f903ace1221d2ff5b010760cf7dfbbb2650ded748',
    CLOUD/'hol_knot_split_schedule.py': '3c80248a1959a3b6e0d67892bffab1a441f6a4e79c981946de449836ee1b1054',
    CLOUD/'hol_split_schedule_exit.py': '613aea017f14ea5c2a4252c0c1f48bd73726cd1b52229cbb1c7d39f4e31989fa',
    irun.ARITHMETIC: irun.ARITH_SHA,
}
PROTOCOL = previous.PROTOCOL + split.PROTOCOL
STAGES = previous.STAGES + ('SPLIT',)
HISTORY_HEADS = ['source_containerGeneratedHistory', 'source_containerRecursorHistoryState',
                 'source_containerHistoryState', 'source_containerAvailableHistoryState',
                 'source_generatedRecursorHistory']


def summary():
    return dict(inductive_relations=list(split.RELATIONS), relation_witnesses=9,
                deferred_orders=[], contiguous_through=LAST, **tactics.changes())


def history_pin():
    """Reverse exactly the two expected predecessor digests and check the original template."""
    path = CLOUD / 'hol_knot_history_retry.py'
    require(Path(previous.__file__).resolve() == path == path.resolve(strict=True), 'wrong history location')
    data = template = path.read_bytes()
    pair = (previous.RESULT1001, previous.REV1001)
    require(pair == (None,None) or all(isinstance(pin,str) and re.fullmatch('[0-9a-f]{64}',pin)
                                       for pin in pair), 'partial history pins')
    for key, value in zip(('RESULT1001','REV1001'),pair,strict=True):
        line = f'\n{key} = {value!r}\n'.encode()
        require(template.count(line) == 1, 'changed history pin site')
        template = template.replace(line, f'\n{key} = None\n'.encode())
    require(hashlib.sha256(template).hexdigest() == HISTORY_TEMPLATE, 'changed history driver')
    return {path:hashlib.sha256(data).hexdigest()}


def controls(inputs):
    require(all(p.resolve(strict=True) == p for p in CHECKERS),'aliased split control')
    ext.bind(inputs, CHECKERS)
    ext.bind(inputs, history_pin())
    previous.controls(inputs)
    ext.bind(inputs, {Path(__file__).resolve():sha(__file__)})


IRUN_PAIR = (irun.AUDITOR,irun.TERMINAL)
fresh = previous.previous.fresh
OBSERVER = '96c1645d5d0b11f22e2d2ea84c6ad9bf3a2d788e47fd4f300a981fa7d69b15a1'
PROJECTION = 'Source_cached_shape_congruence.SOURCE_INDEXED_SIMPLE_READ_CONGRUENCE'


def observer(original):
    """Use the reviewed decoder bijection for the independent list types at row 1277."""
    before,after = (body.replace('DECODER_','SPLIT_').encode()
                    for body in (fresh.ORIGINAL,fresh.REPARSE))
    path = CLOUD/'hol_decoder_fresh.py'
    require(Path(fresh.__file__).resolve() == path == path.resolve(strict=True)
            and sha(path) == CHECKERS[path] and hashlib.sha256(original).hexdigest() == split.OBSERVER
            and original.count(before) == 1,'wrong original split observer or decoder control')
    data = original.replace(before,after)
    require(hashlib.sha256(data).hexdigest() == OBSERVER and data.count(after) == 1
            and data.replace(after,before) == original,'non-reversible split observer change')
    return data


def check_projection(rows):
    # The two locally bound args lists must retain independent type variables.
    matches = [r for r in rows if r['name'] == PROJECTION]
    require(len(matches) == 1 and all(len(matches[0][k].split(',')) == 2 for k in ('from','to')),
            'missing two-variable projection congruence')



def check_prior(prior):
    """The 715 observer and terminal end the first 1165 registry entries."""
    require(len(prior) == len(set(prior)) == 1586 and tuple(prior[1163:1165]) == IRUN_PAIR
            and prior[1162] == 'Source_recursor_value' and prior[1165] == 'Source_union_rec',
            'wrong inherited IRUN registry positions')


def selection(prior, inputs, last=LAST):
    require(type(last) is int and last == LAST, 'wrong split endpoint')
    controls(inputs)
    # The shared renderer temporarily names its observer and terminal IRUN.
    # Reserve those two identifiers only while building that template. The
    # actual selector, compiler dependencies, load roster and audit use the
    # complete unmodified registry, including the original IRUN controls.
    if len(prior) == 1586:
        check_prior(prior)
    elif prior != preview_prior():
        require(prior == preview_prior(with_controls=True),'unexpected source-only registry')
    template = prior
    if any(u in prior for u in IRUN_PAIR):
        require(all(prior.count(u) == 1 for u in IRUN_PAIR),'missing or repeated IRUN control')
        at = prior.index(irun.AUDITOR)
        require(tuple(prior[at:at+2]) == IRUN_PAIR,'nonadjacent IRUN controls')
        template = prior[:at]+prior[at+2:]
    plan,files,units,opens = split.extension(template,inputs)
    require(plan == irun.sources.select(FIRST,LAST,prior,inputs)
            and not set(IRUN_PAIR).intersection(units),'changed full split selection')
    split.registry(prior,plan,units)
    key = split.AUDITOR.lower()+'.ml'
    files[key] = observer(files[key])
    return plan,files,units,opens


def preview_prior(with_controls=False):
    """The independent source-only fixture omits historical observer units."""
    rows = previous.previous.catalogue()
    names = {r['unit'] for r in rows}
    needed = {u for row in rows[FIRST-1:LAST] for u in row['dependency_units']}
    prior = [rows[i-1]['unit'] for i in semantic.schedule(1,FIRST-1)] + sorted(needed-names)
    if with_controls:
        position = prior.index('Source_union_rec')
        prior[position:position] = IRUN_PAIR
    return prior + [knot.ARITH_UNIT, history.AUDITOR, history.TERMINAL]


def static_preview(last=LAST):
    require(type(last) is int and last == LAST, 'wrong split endpoint')
    prior = preview_prior(with_controls=True)
    plan, files, units, opens = selection(prior,{},last)
    control = split.continuation(plan,units)
    return dict(first=FIRST, last=LAST, sources=len(plan['ordered_sources']), units=len(units),
                exports=len(plan['expected_exact_exports']),
                declarations=len(plan['expected_exact_declaration_bindings']),
                type_witnesses=len(plan['expected_type_witnesses']), **summary(),
                plan_sha256=history.digest(plan),
                observer_sha256=hashlib.sha256(files[split.AUDITOR.lower()+'.ml']).hexdigest(),
                continuation_sha256=hashlib.sha256(control).hexdigest(),
                preview_only=True, source_only=True, predecessor_checked=False,
                proof_acceptance=False, full_port_complete=False)


def lineage(origins, review_sha256):
    require(all(isinstance(pin,str) and re.fullmatch('[0-9a-f]{64}',pin)
                for pin in (RESULT1128, REV1128, previous.RESULT1001, previous.REV1001))
            and len(origins) == len(ROWS) == len({p for p,_ in origins})
            and review_sha256 == REV1128 and origins[-1][1] == RESULT1128,
            'wrong origins or row 1128 review')
    return dict(previous.lineage(origins[:-1],previous.REV1001),
                knot1128_result_sha256=RESULT1128,knot1128_review_sha256=REV1128)


def check_review(record, audit, origins):
    for item in (record,audit):
        require(item['full_port_complete'] is item['proof_acceptance'] is False
                and all(type(item[key]) is int for key in ('first','last','type_witnesses',
                        'relation_witnesses','contiguous_through','commands'))
                and (item['first'],item['last']) == (1002,1128)
                and item['deferred_orders'] == [] and item['restored_orders'] == list(semantic.DELAY)
                and all(type(i) is int for i in item['restored_orders'])
                and item['contiguous_through'] == 1128 and item['commands'] == 124
                and item['inductive_relations'] == [] and item['relation_witnesses'] == item['type_witnesses'] == 0,
                'incorrect history coverage or witnesses')
    require(record['component_replay_accepted'] is True and audit['audit_reproduced'] is True
            and record['previous_review_sha256'] == previous.REV1001
            and record['mathematical_prefix_before'] == 943 and record['mathematical_prefix_after'] == 1469
            and record['mathematical_sources_before'] == 1338 and record['mathematical_sources_after'] == 1469
            and record['mathematical_sources_added'] == audit['sources'] == 131
            and record['registered_units_before'] == 1453
            and record['registered_units_after'] == audit['registered_units'] == 1586
            and record['closed_exports'] == audit['exports'] == 261
            and record['declarations'] == audit['declarations'] == 16
            and record['bodies'] == dict(new_definition=14,new_recursive_definition=2)
            and type(record['new_type_operators']) is int and record['new_type_operators'] == 0
            and audit['new_types'] == {}
            and record['new_basic_definitions'] == audit['new_definitions'] == 16
            and record['new_constants'] == audit['new_constants'] == 16
            and record['preserved_axioms'] == 3 and record['preserved_rewrites'] == 34
            and record['snapshots'] == dict(DECODER=[3,2699,34,83,2859],HISTORY=[3,2715,34,83,2875])
            and len(record['generated_type_renamings']) == audit['renamings']
            and record['checked_union_heads'] == list(irun.sources.UNION)
            and record['checked_history_heads'] == HISTORY_HEADS
            and record['checked_history_dependencies'] == semantic.FUTURE
            and type(record['source_changes']) is int and record['source_changes'] == 0
            and record['observer_sha256'] == history.OBSERVER
            and record['abbreviations'] == dict(snapshots=134, added=[],
                final_names=['nat_pin_set','source_promise_payload','string'],full_port_complete=False),
            'incomplete history review')
    require(audit['result_sha256'] == RESULT1128 and audit['plan_sha256'] == history.PLAN
            and all(audit[k] == v for k,v in previous.lineage(origins[:-1],previous.REV1001).items())
            and all(record[k] == audit[k] for k in ('result_sha256','audit_sha256',
                                                      'plan_sha256','runtime_log_sha256')),
            'history evidence mismatch')


def long_schedule(build, earlier, units, opens):
    """Keep the 2400-second history template intact and change the final job only."""
    jobs = common.schedule(build,earlier,units,opens,history,split)
    require(len(jobs) == 114 and [j['label'] for j in jobs[-3:]] == ['link','ocamlobjinfo','ocamlrun']
            and all(type(j['seconds']) is int for j in jobs)
            and [j['seconds'] for j in jobs] == [90]*112+[30,2400],
            'wrong split schedule or inherited timeouts')
    return [*jobs[:-1],dict(jobs[-1],seconds=3600)]


def prepare(build, last, origins, review_sha256):
    require(type(last) is int and last == LAST, 'wrong split endpoint')
    lineage(origins,review_sha256)
    require(Path(__file__).resolve() == CLOUD / 'hol_knot_split_long.py'
            and all(Path(m.__file__).resolve() == CLOUD / Path(m.__file__).name
                    for m in (previous,split,tactics,decoder,irun,history,common,semantic,current,knot,
                              hol_history_retry_exit,ext,irun.sources,irun.audit)),
            'expected installed replay modules')
    require(origins[-1][0] == Path('/workspace/.proof-native/hol-rows-1002-1128-v3'),
            'wrong history version')
    pins = {}
    controls(pins)
    jobs,files,inputs,aliases,search,linked,loaded,prior_log,prefix = common.reviewed_recipe(
        build,origins,previous,1128,REV1128,previous.REV1001,hol_history_retry_exit,
        check_review,history,1453,1586)
    ext.bind(inputs,pins)
    check_prior(linked+loaded)
    plan,extra,units,opens = selection(linked+loaded,inputs,last)
    require(not files.keys() & extra.keys(), 'duplicate staged file')
    files.update(extra)
    files[ext.BOOT] += split.continuation(plan,units)
    jobs = long_schedule(build,jobs,units,opens)
    return plan,jobs,files,inputs,aliases,search,linked,loaded,units,prior_log,prefix


def audit_records(old, new, plan, rows, prior, units):
    split.check_plan(plan)
    split.registry(prior,plan,units)
    decoder._inherited(old)
    decoder._inherited(new)
    require(previous.previous.DEFERRED_HEADS <= old['constants'].keys()
            and semantic.FUTURE.keys() <= old['constants'].keys()
            and set(split.RELATIONS).isdisjoint(old['constants']) and irun.sources.SPLIT not in old['types'],
            'wrong inherited split registration boundary')
    rows,summary = irun.abbrevs.audit(rows,old,new,units,plan,split.TAG)
    require(summary['snapshots'] == 226, 'incomplete abbreviation trace')
    rows,proofs = irun.audit.take_proofs(rows,new,plan,split.TAG)
    rows = split.registrations(rows,plan,proofs)
    reduced,subset,counts = irun.audit.ordinary_view(old,new,plan,proofs)
    report = fresh.stream(old,reduced,subset,rows,prior,units,split.AUDITOR,split.TERMINAL,split.TAG)
    check_projection(report['renamings'])
    report['abbreviations'] = summary
    return split.combined(report,plan,proofs,counts)


def audit_run(log, prior_log, linked, loaded, units, prefix, plan):
    require(prior_log is not None and loaded[-2:] == [history.AUDITOR,history.TERMINAL],
            'missing history replay')
    check_prior(linked+loaded)
    split.staged_bindings(log.parents[2],plan)
    with prior_log.open('rb') as before, log.open('rb') as after:
        require(prefix_digest(before) == prefix_digest(after) == prefix, 'changed HOL prefix')
        old,new,rows = common.snapshots(before,after,STAGES,PROTOCOL)
    return audit_records(old,new,plan,rows,linked+loaded,units)


def reconstruct(build, last, prepare_segment, source):
    require(type(last) is int and last == LAST, 'wrong split endpoint')
    return dict(current.reconstruct(build,FIRST,last,prepare_segment,audit_run,source),**summary())


def main(argv=None):
    return common.main(sys.modules[__name__],argv)


if __name__ == '__main__':
    main()
