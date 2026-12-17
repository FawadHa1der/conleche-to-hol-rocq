#!/usr/bin/env python3
"""Retry rows 568–715 with bounded case rewrites and explicit fold induction.

Reconstruct the frozen row 567 predecessor and unchanged row 715 plan via
the original driver. Only one staged file can differ. Both the input file
and its transformed bytes are checked on every reconstruction.
"""
import argparse
import json
from pathlib import Path
import sys

import hol_irun_tactics as tactics
import hol_knot_irun as previous
from hol_knot_irun import HEAD, ROWS, current, ext, irun, lfp, lineage
from linux_job import sha
from replay_hol_stage2 import CLOUD, prefix_digest, require

ORIGINALS = CLOUD.parents[1] / 'hol-light'
CHECKERS = {
    CLOUD / 'hol_knot_irun.py': 'd73a6c7444dc1a5086583018bf79ab0f47652f45ad16e5b463ce992f588fb3f4',
    CLOUD / 'hol_irun_retry_exit.py': '9d3fcf2862ba0deab8373056f0a6ce8c3d98191c95fe634fde3fa999abb72583',
    CLOUD / 'hol_irun_tactics.py': '20fec4f1f0c58c65fc0b269d7b1cc09ef72cc2738edf5bba2c6b9ded67a79990',
}


def controls():
    me = CLOUD / 'hol_knot_irun_retry.py'
    require(Path(__file__).resolve() == me
            and Path(previous.__file__).resolve() == CLOUD / 'hol_knot_irun.py'
            and Path(tactics.__file__).resolve() == CLOUD / 'hol_irun_tactics.py',
            'unexpected retry controller')
    inputs = {}
    ext.bind(inputs, CHECKERS)
    ext.bind(inputs, {me: sha(me)})
    return inputs


def static_preview(last):
    controls()
    report = previous.static_preview(last)
    tactics.repair((ORIGINALS / tactics.FILE).read_bytes())
    return dict(report, **tactics.changes())


def prepare(build, last, origins, review_sha256):
    extra = controls()
    prepared = previous.prepare(build, last, origins, review_sha256)
    plan, _, files, inputs, *_ = prepared
    require(plan['ordered_sources'][0]['unit'] == tactics.UNIT
            and plan['ordered_sources'][0]['order'] == 568
            and plan['ordered_sources'][0]['source']['sha256'] == tactics.ORIGINAL,
            'unexpected row 568')
    ext.bind(inputs, extra)
    files[tactics.FILE] = tactics.repair(files[tactics.FILE])
    return prepared


def staged_bindings(build, plan):
    """Compare all original and staged symbols and their complete source text."""
    src = irun.sources
    src.source_bindings(ORIGINALS, plan)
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
    report = irun.audit_records(old, new, plan, rows, linked + loaded, units)
    return previous.combined(report, plan)


def reconstruct(build, last, prepare_segment, source):
    """Return the same digestible replay summary to the CLI and any successor."""
    report = current.reconstruct(build, 568, last, prepare_segment, audit_run, source)
    report.update(inductive_relations=[HEAD], relation_witnesses=3, **tactics.changes())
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
    require(args.build is not None and 568 <= args.last <= 715, 'missing build or wrong installer range')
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
                          **tactics.changes())), flush=True)
    if args.execute:
        current.execute(build, prepared, audit_run, source)


if __name__ == '__main__':
    main()
