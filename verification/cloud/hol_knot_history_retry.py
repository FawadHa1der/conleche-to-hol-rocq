#!/usr/bin/env python3
"""Continue the scheduled HOL proof replay through row 1128.

After 1002–1128 load 603, 604, 606 and 612. Verify the restored registry.
With no arguments check only the frozen sources and observer construction.
"""
import hashlib
import json
from pathlib import Path
import re
import sys

import hol_decoder_retry_exit
import hol_knot_decoder_retry as previous
import hol_knot_history_segment as history
import hol_knot_successor as common
from hol_knot_decoder_schedule import current, decoder, ext, irun, knot
from hol_knot_history_segment import FIRST, LAST, semantic
from linux_job import sha
from replay_hol_stage2 import CLOUD, checked_bytes, prefix_digest, require

RESULT1001 = '6468eabf79dc25d1e1b5543dab689dce5bbf4feaf40f57b432cab49a39cdf3e1'
REV1001 = '7c65f46546b11ea182351808c12226f5d049b2152b6363e2acd790f04e0f73a9'
ROWS = (*previous.ROWS, 1001)
DECODER_TEMPLATE = 'c4210da62811c46c19b356b56480dafe12be7fd6c14dd8c2e5459afb45a3a5f1'
HERE = Path(__file__).resolve().parent
CHECKERS = {
    **previous.CHECKERS,
    CLOUD / 'hol_knot_semantic_order.py': '3ecd66f2b8dfe975ec5301be985ae296d4bb8e3a493062ef3b5df40c147c0414',
    CLOUD / 'hol_knot_successor.py': 'b9d0df51d82b620d0ace947a7daa92b1e60ce033e8bebca79a01153c6c5a5e0c',
    CLOUD / 'hol_knot_history_segment.py': 'b8404811144a4366e5403ed63b75b9667788d996adadd8bd0091c6b995d1d417',
    HERE / 'hol_history_retry_exit.py': '3772821a9e94aadca4475259cd92d52bd70a14c671016366a87041bc0bded014',
    CLOUD/'hol_knot_history_schedule.py': 'fa5bece8556940fd4cbd4ad3ee4d27e2d0162f41dc66e442cb310b96297d9f81',
    CLOUD/'hol_history_schedule_exit.py': 'c62a39b70e2ce3cc708e66f18cab5107dd5523bc5620bca2cb9cac7b746ea4dd',
    CLOUD/'hol_knot_decoder_retry.py': '3a5cfa8d846fc7f586376c98a5a08267dfccf21458a0a982f061e3f4be450195',
    CLOUD/'evidence/hol-rows-716-1001-v3/review.py': '7ad5d0078c4777f3f228b11e20b27d8c10afb411aeaf180ec78ad52835ec0698',
    CLOUD/'evidence/hol-rows-716-1001-v3/decoder_review.py': 'fe78326b355a97b3717628180bbdfbb6cba967960809820d10838a430ed312d9',
    CLOUD/'evidence/hol-rows-716-1001-v2/decoder_review.py': '55b74d526574a2ea034a7ee1ef2be969065428ace520717a77406476fd17a1c3',
}
lfp = previous.previous.lfp
PROTOCOL = (ext.PROTOCOL + lfp.pins.PROTOCOL + lfp.post.PROTOCOL + lfp.nat.PROTOCOL
            + lfp.PROTOCOL + irun.PROTOCOL + decoder.PROTOCOL + history.PROTOCOL)
STAGES = ('NAT', 'LFP', 'IRUN', 'DECODER', 'HISTORY')


def summary():
    return dict(inductive_relations=[], relation_witnesses=0, **history.coverage())


def decoder_pin():
    """Verify the original scheduled driver under the two accepted installer digests."""
    path = CLOUD / 'hol_knot_decoder_schedule.py'
    require(Path(previous.base.__file__).resolve() == path == path.resolve(strict=True)
            and Path(previous.__file__).resolve() == CLOUD/'hol_knot_decoder_retry.py'
            and previous.base.OBSERVER == previous.fresh.BEFORE and previous.OBSERVER == previous.fresh.AFTER,
            'wrong decoder location or observer')
    data = template = path.read_bytes()
    pair = (previous.RESULT715, previous.REV715)
    require(pair == (previous.base.RESULT715,previous.base.REV715) and all(isinstance(pin,str) and re.fullmatch('[0-9a-f]{64}',pin)
                                       for pin in pair), 'partial decoder pins')
    for key, value in zip(('RESULT715','REV715'),pair,strict=True):
        line = f'\n{key} = {value!r}\n'.encode()
        require(template.count(line) == 1, 'changed decoder pin site')
        template = template.replace(line, f'\n{key} = None\n'.encode())
    require(hashlib.sha256(template).hexdigest() == DECODER_TEMPLATE, 'changed decoder driver')
    return {path:hashlib.sha256(data).hexdigest()}


def controls(inputs):
    require(all(p.resolve(strict=True) == p for p in CHECKERS),'aliased history control')
    ext.bind(inputs, CHECKERS)
    ext.bind(inputs, decoder_pin())
    ext.bind(inputs, current.supervisor_files())
    ext.bind(inputs, {Path(__file__).resolve():sha(__file__)})


def selection(prior, inputs, last=LAST):
    require(type(last) is int and last == LAST, 'wrong history endpoint')
    controls(inputs)
    return history.extension(prior, inputs)


def static_preview(last=LAST):
    require(type(last) is int and last == LAST, 'wrong history endpoint')
    rows = previous.catalogue()
    names = {r['unit'] for r in rows}
    needed = {u for row in rows[602:LAST] for u in row['dependency_units']}
    prior = [rows[i-1]['unit'] for i in semantic.schedule(1,history.SLOT-1)] + sorted(needed-names)
    prior += [decoder.AUDITOR, decoder.TERMINAL]
    plan, files, units, opens = selection(prior, {}, last)
    history.staged_bindings(history.sources.base.ROOT / 'hol-light', plan)
    control = history.continuation(plan,units)
    return dict(first=FIRST, last=LAST, sources=len(opens), units=len(units),
                exports=len(plan['expected_exact_exports']),
                declarations=len(plan['expected_exact_declaration_bindings']),
                type_witnesses=len(plan['expected_type_witnesses']), **summary(),
                plan_sha256=history.digest(plan),
                observer_sha256=hashlib.sha256(files[history.AUDITOR.lower()+'.ml']).hexdigest(),
                continuation_sha256=hashlib.sha256(control).hexdigest(),
                preview_only=True, source_only=True, predecessor_checked=False,
                proof_acceptance=False, full_port_complete=False)


def lineage(origins, review_sha256):
    require(all(isinstance(pin,str) and re.fullmatch('[0-9a-f]{64}',pin)
                for pin in (RESULT1001, REV1001, previous.RESULT715, previous.REV715))
            and len(origins) == len(ROWS) == len({p for p,_ in origins})
            and review_sha256 == REV1001 and origins[-1][1] == RESULT1001,
            'wrong origins or row 1001 review')
    return dict(previous.lineage(origins[:-1], previous.REV715),
                knot1001_result_sha256=RESULT1001, knot1001_review_sha256=REV1001)


def check_review(record, audit, origins):
    mapping = record['generated_type_maps']
    names = record['generated_type_renamings']
    require(type(mapping) is dict and type(names) is list and len(names) == len(set(names)) == len(mapping)
            and set(names) == mapping.keys() and type(audit['renamings']) is int,
            'different decoder rename coverage')
    for name, table in mapping.items():
        require(type(name) is str and type(table) is dict and table
                and len(set(table.values())) == len(table) and set(table).isdisjoint(table.values())
                and all(type(k) is str and re.fullmatch(r'\?[0-9]+',k)
                        for k in (*table,*table.values())), 'invalid decoder type map')
    for item in (record, audit):
        require(item['full_port_complete'] is item['proof_acceptance'] is False
                and all(type(item[key]) is int for key in ('first','last','type_witnesses',
                        'relation_witnesses','contiguous_through','commands'))
                and (item['first'], item['last']) == (716,1001)
                and item['deferred_orders'] == list(semantic.DELAY)
                and all(type(n) is int for n in item['deferred_orders'])
                and item['contiguous_through'] == 602 and item['commands'] == 284
                and item['inductive_relations'] == [] and item['relation_witnesses'] == item['type_witnesses'] == 0,
                'incorrect decoder coverage or witnesses')
    require(record['component_replay_accepted'] is True and audit['audit_reproduced'] is True
            and record['previous_review_sha256'] == previous.REV715
            and record['mathematical_prefix_before'] == record['mathematical_prefix_after'] == 943
            and record['mathematical_sources_before'] == 1052 and record['mathematical_sources_after'] == 1338
            and record['mathematical_sources_added'] == audit['sources'] == 286
            and record['registered_units_before'] == 1165
            and record['registered_units_after'] == audit['registered_units'] == 1453
            and record['closed_exports'] == audit['exports'] == 776
            and record['declarations'] == audit['declarations'] == 98
            and record['bodies'] == dict(new_definition=91, new_recursive_definition=7)
            and type(record['new_type_operators']) is int and record['new_type_operators'] == 0
            and audit['new_types'] == {}
            and record['new_basic_definitions'] == audit['new_definitions'] == 98
            and record['new_constants'] == audit['new_constants'] == 98
            and record['preserved_axioms'] == 3 and record['preserved_rewrites'] == 34
            and record['snapshots'] == dict(IRUN=[3,2601,34,83,2761], DECODER=[3,2699,34,83,2859])
            and len(record['generated_type_renamings']) == audit['renamings']
            and record['checked_union_heads'] == list(irun.sources.UNION)
            and type(record['source_changes']) is int and record['source_changes'] == 0
            and record['observer_sha256'] == previous.OBSERVER
            and record['abbreviations'] == dict(snapshots=289, added=[],
                final_names=['nat_pin_set','source_promise_payload','string'], full_port_complete=False),
            'incomplete decoder review')
    require(audit['result_sha256'] == RESULT1001 and audit['plan_sha256'] == previous.PLAN1001
            and all(audit[k] == v for k,v in previous.lineage(origins[:-1],previous.REV715).items())
            and all(record[k] == audit[k] for k in ('result_sha256','audit_sha256',
                                                      'plan_sha256','runtime_log_sha256')),
            'decoder evidence mismatch')


def check_maps(record, audit):
    # The full predecessor reconstruction checks every raw parse and both
    # directions of the actual typed substitution. Join those observations to
    # the independently inferred maps in the accepted component review.
    names, maps = [], {}
    for row in audit['renamings']:
        a, b = row['from'].split(','), row['to'].split(',')
        name = row['name']
        require(a == sorted(set(a)) and len(a) == len(b) and name not in maps,
                'duplicate or reordered decoder map')
        names.append(name)
        maps[name] = dict(zip(a,b,strict=True))
    require(record['generated_type_renamings'] == names and record['generated_type_maps'] == maps,
            'decoder map transfer mismatch')


def prepare(build, last, origins, review_sha256):
    require(type(last) is int and last == LAST, 'wrong history endpoint')
    lineage(origins, review_sha256)
    require(Path(__file__).resolve() == CLOUD / 'hol_knot_history_retry.py'
            and all(Path(m.__file__).resolve() == CLOUD / Path(m.__file__).name
                    for m in (previous, previous.base, previous.fresh, decoder, irun, history, common, semantic, current, knot,
                              hol_decoder_retry_exit, ext, irun.sources, irun.audit)),
            'expected installed replay modules')
    require(origins[-1][0] == Path('/workspace/.proof-native/hol-rows-716-1001-v3'),
            'wrong decoder version')
    pins = {}
    controls(pins)
    def check(record,audit,chain):
        check_review(record,audit,chain)
        raw = checked_bytes(chain[-1][0]/'knot-audit.json',audit['audit_sha256'])
        check_maps(record,json.loads(raw))
    jobs, files, inputs, aliases, search, linked, loaded, prior_log, prefix = common.reviewed_recipe(
        build, origins, previous, 1001, REV1001, previous.REV715, hol_decoder_retry_exit,
        check, decoder, 1165, 1453)
    ext.bind(inputs,pins)
    plan, extra, units, opens = selection(linked+loaded, inputs, last)
    require(not files.keys() & extra.keys(), 'duplicate staged file')
    files.update(extra)
    files[ext.BOOT] += history.continuation(plan, units)
    jobs = common.schedule(build, jobs, units, opens, decoder, history)
    require(len(jobs) == 124, 'wrong schedule length')
    return plan, jobs, files, inputs, aliases, search, linked, loaded, units, prior_log, prefix


def audit_run(log, prior_log, linked, loaded, units, prefix, plan):
    require(prior_log is not None and loaded[-2:] == [decoder.AUDITOR,decoder.TERMINAL],
            'missing decoder replay')
    history.staged_bindings(log.parents[2], plan)
    with prior_log.open('rb') as before, log.open('rb') as after:
        require(prefix_digest(before) == prefix_digest(after) == prefix, 'changed HOL prefix')
        old, new, rows = common.snapshots(before, after, STAGES, PROTOCOL)
    return history.audit_records(old, new, plan, rows, linked+loaded, units)


def reconstruct(build, last, prepare_segment, source):
    require(type(last) is int and last == LAST, 'wrong history endpoint')
    return dict(current.reconstruct(build, FIRST, last, prepare_segment, audit_run, source), **summary())


def main(argv=None):
    return common.main(sys.modules[__name__], argv)


if __name__ == '__main__':
    main()
