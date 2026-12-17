#!/usr/bin/env python3
"""Replay rows 716–1001 with reversible fresh type bijections in the observer."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

import hol_decoder_fresh as fresh
import hol_knot_decoder_schedule as base
from hol_knot_decoder_schedule import (
    CLOUD, RESULT715, REV715, ROWS, PLAN1001, CONTINUATION, DEFER, DEFERRED,
    DEFERRED_HEADS, previous, ext, irun, current, decoder, knot, sha, require,
    prefix_digest, checked_bytes, check_prior, catalogue, lineage, coverage, _read,
)

OBSERVER = fresh.AFTER
CHECKERS = {
    **base.CHECKERS,
    CLOUD / 'hol_knot_decoder_schedule.py': '092980faa6496e92084ab258b332ac06883974f7a12ea6736442a4895a127248',
    CLOUD / 'hol_decoder_retry_exit.py': '244b2c19d83751d1f9475c4220ab525e6426c42e8ddbc1cccf8d422906f125af',
    CLOUD / 'hol_decoder_fresh.py': '04a13c99916de5594078b13628db20e5a12cdd09b19994b318e4864acdbb855a',
}


def check_controls(last, inputs):
    require(type(last) is int and last == 1001 and base.OBSERVER == fresh.BEFORE
            and Path(__file__).resolve() == CLOUD / 'hol_knot_decoder_retry.py'
            and all(Path(m.__file__).resolve() == CLOUD / (m.__name__ + '.py') for m in (fresh, base)),
            'wrong endpoint or decoder driver')
    ext.bind(inputs, CHECKERS)
    ext.bind(inputs, {Path(__file__).resolve(): sha(__file__)})


def update_observer(files):
    key = decoder.AUDITOR.lower() + '.ml'
    files[key] = fresh.observer(files[key])


def selection(prior, inputs, last):
    check_controls(last, inputs)
    plan, files, units, opens = base.selection(prior, inputs, last)
    update_observer(files)
    return plan, files, units, opens


def prepare(build, last, origins, review_sha256):
    controls = {}
    check_controls(last, controls)
    prepared = base.prepare(build, last, origins, review_sha256)
    _, jobs, files, inputs, _, _, _, _, units, _, _ = prepared
    ext.bind(inputs, controls)
    update_observer(files)
    require(len(jobs) == 284 and len(units) == 288, 'different decoder schedule')
    return prepared


def static_preview(last):
    require(type(last) is int and last == 1001, 'invalid decoder range')
    catalog = knot.sources
    rows = json.loads(checked_bytes(catalog.PLAN, catalog.PLAN_SHA256))['ordered_units']
    names = {r['unit'] for r in rows}
    needed = {u for row in rows[715:last] for u in row['dependency_units']}
    earlier = [r['unit'] for r in rows[:715] if r['order'] not in DEFER] + sorted(needed - names)
    earlier.extend([irun.AUDITOR, irun.TERMINAL])
    plan, files, units, opens = selection(earlier, {}, last)
    serialized = (json.dumps(plan, indent=2, sort_keys=True) + '\n').encode()
    return dict(**coverage(), first=716, last=last, sources=len(opens), units=len(units),
                exports=len(plan['expected_exact_exports']),
                declarations=len(plan['expected_exact_declaration_bindings']),
                type_witnesses=len(plan['expected_type_witnesses']),
                inductive_relations=[], relation_witnesses=len(irun.audit.names(plan)),
                plan_sha256=hashlib.sha256(serialized).hexdigest(),
                observer_sha256=hashlib.sha256(files[decoder.AUDITOR.lower() + '.ml']).hexdigest(),
                continuation_sha256=hashlib.sha256(decoder.continuation(plan, units)).hexdigest(),
                preview_only=True, source_only=True, predecessor_checked=False,
                proof_acceptance=False, full_port_complete=False)


def audit_run(log, prior_log, linked, loaded, units, prefix, plan):
    require(prior_log is not None and loaded[-2:] == [irun.AUDITOR, irun.TERMINAL],
            'missing row 715 replay')
    check_prior(catalogue(), linked + loaded)
    irun.sources.source_bindings(log.parents[2], plan)
    with prior_log.open('rb') as before, log.open('rb') as after:
        require(prefix_digest(before) == prefix_digest(after) == prefix, 'changed HOL prefix')
        old, new, rows = _read(before, after)
    require(DEFERRED_HEADS.isdisjoint(old['constants']) and DEFERRED_HEADS.isdisjoint(new['constants']),
            'unexpected deferred constant in adjacent states')
    report = fresh.audit_records(old, new, plan, rows, linked + loaded, units)
    count = len(plan['expected_exact_declaration_bindings'])
    delta = report['registrations']
    require(delta['new_types'] == {} and not report['witnesses'] and not report['auxiliary_witnesses']
            and delta['new_constants'] == delta['new_definitions'] == count
            and report['combined_registrations'] == dict(new_constants=count, new_definitions=count,
                                                         auxiliaries=[], types=[], relations=[]),
            'unexpected decoder registrations')
    return report


def reconstruct(build, last, prepare_segment, source):
    report = current.reconstruct(build, 716, last, prepare_segment, audit_run, source)
    report.update(inductive_relations=[], relation_witnesses=0, **coverage())
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--build', type=Path)
    parser.add_argument('--last', type=int, default=1001)
    for row in ROWS:
        parser.add_argument(f'--through{row}', nargs=2, metavar=('BUILD', 'SHA256'))
    parser.add_argument('--review-sha256', help='reviewed row 715 component-review.json digest')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--execute', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args(argv)
    sys.setrecursionlimit(10000)
    origins = [(Path(pair[0]), pair[1]) for row in ROWS if (pair := getattr(args, f'through{row}'))]
    if not (origins or args.review_sha256 is not None or args.check or args.execute):
        print(json.dumps(static_preview(args.last), indent=2))
        return
    source = lineage(origins, args.review_sha256)
    require(args.build is not None and args.last == 1001, 'missing build or wrong decoder range')
    build = args.build.absolute()
    require(build == build.resolve() and build.exists() == args.check, 'wrong build directory')
    if args.check:
        report = reconstruct(build, args.last,
                             lambda p, n: prepare(p, n, origins, args.review_sha256), source)
        print(json.dumps(report, indent=2))
        return
    prepared = prepare(build, args.last, origins, args.review_sha256)
    plan, jobs, _, inputs, _, _, _, loaded, units, _, _ = prepared
    print(json.dumps(dict(**coverage(), first=716, last=args.last, prior_units=len(loaded), units=len(units),
                          sources=len(plan['ordered_sources']), commands=len(jobs), inputs=len(inputs),
                          exports=len(plan['expected_exact_exports']),
                          declarations=len(plan['expected_exact_declaration_bindings']),
                          type_witnesses=len(plan['expected_type_witnesses']),
                          inductive_relations=[], relation_witnesses=len(irun.audit.names(plan)),
                          preview_only=not args.execute, source_only=False, predecessor_checked=True,
                          proof_acceptance=False, full_port_complete=False)), flush=True)
    if args.execute:
        current.execute(build, prepared, audit_run, source)


if __name__ == '__main__':
    main()
