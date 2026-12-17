#!/usr/bin/env python3
"""Replay a closed subset of installer sources with original catalogue IDs.

Four modules need constants registered as late as row 1128. Leave them
outstanding. The on-disk plan always distinguishes the catalogue range
from the ordered list of modules actually selected.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys

import hol_knot_irun_retry as retry
from hol_knot_irun_retry import (ORIGINALS, HEAD, ROWS, current, ext, irun, lfp, lineage,
                                 previous, tactics)
from linux_job import sha
from replay_hol_stage2 import CLOUD, prefix_digest, require

DEFER = (603, 604, 606, 612)
PLAN = 'a6b8a04070ec12189be774344aace364296d42e4a0acada354b9cb93c6106730'
OBSERVER = '2cbfe462c3529d5ac74bb11ba698dfeb9fac10a7be146c2cbc3d2b438c28666f'
CONTINUATION = '923dee75dc12180336cac43ac82ab58986d1b41f40fd0999bce3f4b40fa3bf3a'
CHECKERS = {
    CLOUD / 'hol_knot_irun_retry.py': '695d3784ef24f3eb0618b5b8bee4e2288bb28ab8ddce7b63203b39ed287cc3ff',
    CLOUD / 'hol_irun_schedule_exit.py': '8c632654cb142cfdeb07f673bb2e7687d500587f48a133ed24f0e67f8e1539ab',
}


def controls():
    me = CLOUD / 'hol_knot_irun_schedule.py'
    require(Path(__file__).resolve() == me
            and Path(retry.__file__).resolve() == CLOUD / 'hol_knot_irun_retry.py',
            'unexpected schedule controller')
    extra = retry.controls()
    ext.bind(extra, CHECKERS)
    ext.bind(extra, {me: sha(me)})
    return extra


def digest(plan):
    return hashlib.sha256((json.dumps(plan, indent=2, sort_keys=True) + '\n').encode()).hexdigest()


def changes():
    return dict(deferred_orders=list(DEFER), contiguous_through=602, **tactics.changes())


def project(full):
    """Keep all original input pins, including the four pending sources."""
    require(digest(full) == previous.PLAN715, 'different complete catalogue selection')
    rows = full['ordered_sources']
    pending = {r['unit'] for r in rows if r['order'] in DEFER}
    kept = [r for r in rows if r['unit'] not in pending]
    vis = full['interface_plan']['source_visibility_candidates']
    require(len(pending) == 4 and not any(pending.intersection(vis[r['unit']]['candidate_additional_opens'])
                                          for r in kept), 'pending compile dependency')
    view = dict(full, deferred_orders=list(DEFER), ordered_sources=kept,
                interface_plan=dict(source_visibility_candidates={k: v for k, v in vis.items()
                                                                  if k not in pending}))
    for key in ('expected_exact_exports', 'expected_exact_declaration_bindings'):
        view[key] = [r for r in full[key] if r['unit'] not in pending]
    execution_view(view)
    return view


def execution_view(plan):
    """Use positions only in checks that index the observer's contiguous stream.

    This view is never used to open source files or assign catalogue IDs.
    The single special registration (568) has the same position in both.
    """
    require(digest(plan) == PLAN and plan['deferred_orders'] == list(DEFER)
            and [r['order'] for r in plan['ordered_sources']] ==
            [i for i in range(568, 716) if i not in DEFER], 'different execution schedule')
    dense = dict(plan, last=711, ordered_sources=[
        dict(row, order=i) for i, row in enumerate(plan['ordered_sources'], 568)])
    require([r['order'] for r in dense['expected_inductive_bindings']] == [568]
            and not dense['expected_type_bindings'] and not irun.support(dense),
            'moved special registration')
    irun.sources.check_plan(dense)
    return dense


def selection(prior, inputs, last):
    require(type(last) is int and last == 715, 'wrong scheduled segment')
    full, files, units, opens = previous.selection(prior, inputs, last)
    plan = project(full)
    for r in full['ordered_sources']:
        if r['order'] in DEFER:
            del files[r['unit'].lower() + '.ml']
            del opens[r['unit']]
            units.remove(r['unit'])
    require(units == [r['unit'] for r in plan['ordered_sources']] + [irun.AUDITOR, irun.TERMINAL]
            and list(opens) == units[:-2], 'wrong compile order')
    files[tactics.FILE] = tactics.repair(files[tactics.FILE])
    observer = irun.render(execution_view(plan))
    require(hashlib.sha256(observer).hexdigest() == OBSERVER
            and hashlib.sha256(irun.continuation(plan, units)).hexdigest() == CONTINUATION,
            'changed scheduled observer or continuation')
    files[irun.AUDITOR.lower() + '.ml'] = observer
    return plan, files, units, opens


def catalogue_prior():
    catalog = irun.sources.base
    rows = json.loads(catalog.read(catalog.PLAN, catalog.PLAN_SHA256, {}))['ordered_units']
    names = {r['unit'] for r in rows}
    needed = {u for row in rows[567:715] for u in row['dependency_units']}
    return [r['unit'] for r in rows[:567]] + sorted(needed - names) + [lfp.AUDITOR, lfp.TERMINAL]


def static_preview(last=715):
    controls()
    plan, files, units, opens = selection(catalogue_prior(), {}, last)
    return dict(first=568, last=last, sources=len(opens), units=len(units),
                exports=len(plan['expected_exact_exports']),
                declarations=len(plan['expected_exact_declaration_bindings']),
                type_witnesses=len(plan['expected_type_witnesses']),
                inductive_relations=[HEAD], relation_witnesses=len(irun.audit.names(plan)),
                plan_sha256=digest(plan), observer_sha256=OBSERVER, continuation_sha256=CONTINUATION,
                preview_only=True, source_only=True, predecessor_checked=False,
                proof_acceptance=False, full_port_complete=False, **changes())


def prepare(build, last, origins, review_sha256):
    require(type(last) is int and last == 715, 'wrong installer range')
    lineage(origins, review_sha256)
    require(Path(__file__).resolve() == CLOUD / 'hol_knot_irun_schedule.py'
            and all(Path(mod.__file__).resolve() == CLOUD / Path(mod.__file__).name
                    for mod in (irun, irun.sources, irun.audit, lfp, previous, previous.pins,
                                previous.hol_lfp_exit, current, ext, previous.knot)),
            'expected installed replay modules')
    checks = controls()
    ext.bind(checks, current.supervisor_files())
    jobs, files, inputs, aliases, search, linked, loaded, prior_log, prefix = (
        previous.reviewed_recipe(build, origins, review_sha256))
    ext.bind(inputs, checks)
    plan, extra, units, opens = selection(linked + loaded, inputs, last)
    require(not files.keys() & extra.keys(), 'duplicate staged files')
    files.update(extra)
    files[ext.BOOT] += irun.continuation(plan, units)
    jobs = previous.schedule(build, jobs, units, opens)
    require(len(jobs) == 139, 'unexpected command count')
    return plan, jobs, files, inputs, aliases, search, linked, loaded, units, prior_log, prefix


def staged_bindings(build, plan):
    """Compare all original and staged symbols and their complete source text."""
    src = irun.sources
    # Repeat the full selector and compare every projected binding before
    # opening a staged path. Use the original IDs for provenance.
    original, *_ = previous.selection(catalogue_prior(), {}, 715)
    require(digest(plan) == PLAN and project(original) == plan, 'unexpected staged schedule')
    src.normal_bindings(build, plan)
    catalog = json.loads(src.base.read(src.base.PLAN, src.base.PLAN_SHA256, {}))['ordered_units']
    actual = ([], [], [], [])
    changed = []
    for row in plan['ordered_sources']:
        unit = row['unit']
        path = build / (unit.lower() + '.ml')
        require(not path.is_symlink(), 'linked staged source ' + unit)
        original = src.base.read(ORIGINALS / path.name, row['source']['sha256'], {})
        expected = original
        if row['order'] == 568:
            require(unit == tactics.UNIT, 'wrong installer unit')
            expected = tactics.repair(original)
            changed.append(unit)
        data = path.read_bytes()
        require(data == expected, 'wrong staged proof ' + unit)
        clean, plain = src.base.source_text(data, unit)
        archived = catalog[row['order'] - 1]
        for dst, entries in zip(actual[:3], src.bindings(archived, clean, plain), strict=True):
            dst.extend(entries)
        if row['order'] in src.SPECS:
            actual[3].append(src.relation(row, clean, plain))
    require(changed == [tactics.UNIT], 'incorrect repair scope')
    for table, entries in zip(('expected_exact_exports', 'expected_exact_declaration_bindings',
                               'expected_type_bindings', 'expected_inductive_bindings'), actual, strict=True):
        require(plan[table] == entries, 'staged binding mismatch ' + table)


def audit_run(log, prior_log, linked, loaded, units, prefix, plan):
    require(prior_log is not None and loaded[-2:] == [lfp.AUDITOR, lfp.TERMINAL],
            'missing row 567 replay')
    staged_bindings(log.parents[2], plan)
    with prior_log.open('rb') as before, log.open('rb') as after:
        require(prefix_digest(before) == prefix_digest(after) == prefix, 'changed HOL prefix')
        old, new, rows = previous._read(before, after)
    report = irun.audit_records(old, new, execution_view(plan), rows, linked + loaded, units)
    return previous.combined(report, plan)


def reconstruct(build, last, prepare_segment, source):
    """Return the same digestible replay summary to the CLI and any successor."""
    report = current.reconstruct(build, 568, last, prepare_segment, audit_run, source)
    report.update(inductive_relations=[HEAD], relation_witnesses=3, **changes())
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--build', type=Path)
    parser.add_argument('--last', type=int, default=715)
    for row in ROWS:
        parser.add_argument(f'--through{row}', nargs=2, metavar=('BUILD', 'SHA256'))
    parser.add_argument('--review-sha256', help='reviewed row 567 component-review.json digest')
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
    require(args.build is not None and args.last == 715, 'missing build or wrong installer range')
    build = args.build.absolute()
    require(build == build.resolve() and build.exists() == args.check, 'wrong build directory')
    if args.check:
        report = reconstruct(build, args.last,
                             lambda p, n: prepare(p, n, origins, args.review_sha256), source)
        print(json.dumps(report, indent=2))
        return
    prepared = prepare(build, args.last, origins, args.review_sha256)
    plan, jobs, _, inputs, _, _, _, loaded, units, _, _ = prepared
    print(json.dumps(dict(first=568, last=args.last, prior_units=len(loaded), units=len(units),
                          sources=len(plan['ordered_sources']), commands=len(jobs), inputs=len(inputs),
                          exports=len(plan['expected_exact_exports']),
                          declarations=len(plan['expected_exact_declaration_bindings']),
                          type_witnesses=len(plan['expected_type_witnesses']),
                          inductive_relations=[HEAD], relation_witnesses=len(irun.audit.names(plan)),
                          preview_only=not args.execute, source_only=False, predecessor_checked=True,
                          proof_acceptance=False, full_port_complete=False,
                          **changes())), flush=True)
    if args.execute:
        current.execute(build, prepared, audit_run, source)


if __name__ == '__main__':
    main()
