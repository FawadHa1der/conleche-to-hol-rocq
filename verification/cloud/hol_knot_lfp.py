#!/usr/bin/env python3
"""Extend a reviewed Linux HOL replay through row 355 with rows 356–567.

With no origins, only inspect the frozen source catalogue and controls.
For a fully checked recipe, provide five --throughN DIRECTORY SHA256 pairs,
the --review-sha256 of the accepted row 355 review, and --build. --execute
uses a fresh directory. --check reconstructs from an existing run. Neither
mode issues proof acceptance. All previous initializers run again on execution.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys

import check_hol_knot_replay as check
import hol_knot_extension as ext
import hol_knot_nat_segment as nat
import hol_knot_pins as pins
import hol_knot_nat as previous
import hol_knot_lfp_segment as lfp
import hol_parallel_hashes as current
import hol_nat_exit
from linux_job import sha
import replay_hol_knot as knot
from replay_hol_stage2 import CLOUD, checked_bytes, require
from replay_hol_stage3 import commands


RESULT355 = '6678900ac8cec6c160f8d8a75868e00751561d67a6781ef590057d9e3f3a3366'
REV355 = 'cb973a0d3f3cb663b1ddf4fcdffdea0becb2f824d494bb7f67846762b0633bba'
ROWS = (*previous.ROWS, 355)
CHECKERS = {
    CLOUD / 'hol_parallel_hashes.py': 'f5490413295d6125b1590d3aca41e48ca3d9e62aa320ecd3c9efe847b91bdcfd',
    CLOUD / 'linux_job_parallel.py': '660522709059b1d6f20ecad7053bcee098923a872f2defff7e86ff02af1b5586',
    CLOUD / 'hol_knot_nat.py': '271378154b54a931a4eab5a3cff31b3215f493edc9999c517516d130c3059824',
    CLOUD / 'hol_knot_nat_segment.py': '02bbd5cb49122f09ec54d79f9a4d62958cfad4c70eadd951a82ef0d880a8ba68',
    CLOUD / 'hol_knot_lfp_segment.py': '4a88b6d3a15d310fc0d76d8cf77cba1dc46e97f302c388fe0815f53747eb191c',
    CLOUD / 'hol_lfp_exit.py': 'da01e7132bb84312f1d234ec201af3c55c1b4f5ab555d5b42491b658997fc752',
}
PLAN355 = '663fa57738ea6107ef95741a8879d26f831a961568d2b1f4e9c588faeed6f657'


def static_preview(last):
    """Select from catalogue dependencies only. No reading of native build trees."""
    require(type(last) is int and 356 <= last <= 567, 'wrong LFP range')
    for mod in (previous, nat, lfp):
        src = Path(mod.__file__)
        require(sha(src) == CHECKERS[CLOUD / src.name], 'changed preview source ' + src.name)
    catalog = knot.sources
    rows = json.loads(checked_bytes(catalog.PLAN, catalog.PLAN_SHA256))['ordered_units']
    names = {r['unit'] for r in rows}
    needed = {u for row in rows[355:last] for u in row['dependency_units']}
    earlier = [r['unit'] for r in rows[:355]] + sorted(needed - names)
    earlier.extend([nat.AUDITOR, nat.TERMINAL])
    inputs = {}
    plan, files, units, opens = lfp.extension(earlier, inputs, last)
    serialized = (json.dumps(plan, indent=2, sort_keys=True) + '\n').encode()
    return dict(first=356, last=last, sources=len(opens), units=len(units),
                exports=len(plan['expected_exact_exports']),
                declarations=len(plan['expected_exact_declaration_bindings']),
                type_witnesses=len(plan['expected_type_witnesses']),
                plan_sha256=hashlib.sha256(serialized).hexdigest(),
                observer_sha256=hashlib.sha256(files[lfp.AUDITOR.lower() + '.ml']).hexdigest(),
                continuation_sha256=hashlib.sha256(lfp.continuation(units)).hexdigest(),
                preview_only=True, source_only=True, predecessor_checked=False,
                proof_acceptance=False, full_port_complete=False)


def lineage(origins, review_sha256):
    """Require the five exact result pins and the separately accepted review."""
    require(len(origins) == len(ROWS) and review_sha256 == REV355
            and origins[-1][1] == RESULT355 and len({p for p, _ in origins}) == len(ROWS),
            'wrong origins or row 355 review')
    return dict(previous.lineage(origins[:-1], previous.REV286),
                knot355_result_sha256=RESULT355, knot355_review_sha256=REV355)


def check_review(record, audit, origins):
    """Check coverage against both the independent review and the rebuilt audit."""
    require(record['component_replay_accepted'] is True
            and record['previous_review_sha256'] == previous.REV286
            and record['mathematical_prefix_before'] == 627 and record['mathematical_prefix_after'] == 696
            and record['mathematical_sources_added'] == audit['sources'] == 69
            and record['registered_units_before'] == 734
            and record['registered_units_after'] == audit['registered_units'] == 805
            and record['closed_exports'] == audit['exports'] == 294
            and record['declarations'] == audit['declarations'] == 26
            and record['new_constants'] == audit['new_constants'] == 26
            and record['new_basic_definitions'] == audit['new_definitions'] == 26
            and record['type_witnesses'] == audit['type_witnesses'] == 0
            and record['new_type_operators'] == 0 and audit['new_types'] == {}
            and record['preserved_axioms'] == 3 and record['preserved_rewrites'] == 34
            and [m['name'] for m in record['multi_types']] == list(nat.ops.SPECS)
            and [len(m['mapping']) for m in record['multi_types']] == [4, 3]
            and len(record['generated_type_renamings']) == audit['renamings'] == 1
            and record['source_changes'] == 0 and record['abbreviations'] == dict(
                snapshots=72, added=[], final_names=['nat_pin_set', 'source_promise_payload', 'string'],
                full_port_complete=False), 'incomplete row 355 component review')
    require((audit['first'], audit['last']) == (287, 355)
            and audit['result_sha256'] == RESULT355 and audit['audit_reproduced'] is True
            and all(audit[k] == v for k, v in previous.lineage(origins[:-1], previous.REV286).items())
            and audit['plan_sha256'] == PLAN355 and audit['commands'] == 57
            and all(record[k] == audit[k] for k in ('result_sha256', 'audit_sha256',
                                                     'plan_sha256', 'runtime_log_sha256', 'commands'))
            and all(r[k] is False for r in (record, audit)
                    for k in ('full_port_complete', 'proof_acceptance')), 'row 355 replay mismatch')


def review_inputs(origins, audit):
    root, digest = origins[-1]
    folder = CLOUD / 'evidence' / root.name
    report = folder / 'component-review.json'
    replay = folder / 'checked-replay.json'
    record = json.loads(checked_bytes(report, REV355))
    require(json.loads(checked_bytes(replay, record['review_sha256'])) == audit,
            'checked replay changed')
    check_review(record, audit, origins)
    argv = [sys.executable, '-B', '-u', 'verification/cloud/hol_knot_nat.py', '--build', str(root)]
    for row, (path, pin) in zip(ROWS[:-1], origins[:-1], strict=True):
        argv.extend([f'--through{row}', str(path), pin])
    argv.extend(['--review-sha256', previous.REV286, '--last', '355', '--execute'])
    end = hol_nat_exit.verify(argv)
    require(end['exit_code'] == end['wait_status'] == 0 and end['signal'] is None
            and end['result_sha256'] == digest, 'unverified row 355 process exit')
    files = ['driver-start.json', 'driver-exit.json', 'launch-tool-return.json', 'driver.log']
    # The monitored waitpid is authoritative if the original client disconnected.
    if (folder / 'terminal-tool-return.json').exists():
        files.append('terminal-tool-return.json')
    bindings = {report: REV355, replay: record['review_sha256'],
                **{folder / name: sha(folder / name) for name in files}}
    require(all(p.resolve(strict=True) == p for p in bindings), 'aliased predecessor evidence')
    return bindings


def reviewed_recipe(build, origins, review_sha256):
    """Reconstruct the full chain once, reusing only authenticated staged inputs."""
    lineage(origins, review_sha256)
    root, pin = origins[-1]
    path = root / 'knot-result.json'
    require(all(p.resolve(strict=True) == p and p != build for p, _ in origins)
            and root.parent == build.parent and not path.is_symlink(), 'unexpected predecessor path')
    result = json.loads(checked_bytes(path, pin))
    checked_bytes(CLOUD / 'evidence' / root.name / 'component-review.json', REV355)
    plan, jobs, files, inputs, aliases, search, linked, loaded, units, log, prefix = (
        previous.prepare(root, 355, origins[:-1], previous.REV286))

    def restore(where, last):
        require(where == root and last == 355, 'different predecessor request')
        return (plan, jobs, files.copy(), inputs.copy(), aliases, search, linked, loaded, units, log, prefix)

    audit = check.reconstruct(root, 287, 355, restore, nat.audit_run,
                              previous.lineage(origins[:-1], previous.REV286))
    require(root in search and build not in search and not any(
        p in Path(key).parents for key in inputs for p in (root, build)), 'mixed recipe paths')
    ext.bind(inputs, review_inputs(origins, audit))
    loaded = loaded + units
    require(result['baseline_units'] == linked and result['loaded_units'] == loaded
            and len(linked) == 428 and len(loaded) == 377 and len(set(linked + loaded)) == 805
            and loaded[-2:] == [nat.AUDITOR, nat.TERMINAL], 'wrong row 355 registry')
    prior_log = Path(result['commands'][-1]['attempt']) / 'command.log'
    ext.bind(inputs, {path: pin, root / 'knot-audit.json': audit['audit_sha256'],
                      prior_log: audit['runtime_log_sha256']})
    staged = {k for k in files if k.endswith(('.cmo', '.cmi'))}
    require(staged == {u.lower() + suffix for u in loaded[:-len(units)]
                       for suffix in ('.cmi', '.cmo')}, 'unexpected inherited object inventory')
    previous.stage_objects(root, loaded, result['inputs'], files, inputs)
    return (pins.relocate(jobs, root, build), files, inputs, aliases, (search - {root}) | {build},
            linked, loaded, prior_log, prefix)


def schedule(build, earlier, units, opens):
    require(earlier[-4]['label'] == 'compile_' + nat.TERMINAL
            and earlier[-5]['label'] == 'compile_' + nat.AUDITOR
            and earlier[-1]['label'] == 'ocamlrun' and earlier[-1]['seconds'] == 2400,
            'unexpected row 355 schedule')
    require(units[-2:] == [lfp.AUDITOR, lfp.TERMINAL] and set(opens) == set(units[:-2]),
            'wrong LFP compile units')
    templates = [earlier[0], earlier[-4], None, earlier[-5], *earlier[-3:]]
    jobs = commands(build, templates, units, opens)
    for unit, job in zip(units, jobs[1:-3], strict=True):
        require(job['label'] == 'compile_' + unit and ('-pp' in job['command']) == (unit != lfp.TERMINAL),
                'wrong parser for ' + unit)
    return knot.batch_sources(build, jobs, units)


def prepare(build, last, origins, review_sha256):
    require(type(last) is int and 356 <= last <= 567, 'wrong LFP range')
    lineage(origins, review_sha256)
    require(Path(__file__).resolve() == CLOUD / 'hol_knot_lfp.py'
            and all(Path(mod.__file__).resolve() == CLOUD / Path(mod.__file__).name
                    for mod in (nat, lfp, previous, pins, hol_nat_exit, check, ext, knot)),
            'expected installed replay modules')
    controls = {}
    ext.bind(controls, CHECKERS)
    ext.bind(controls, current.supervisor_files())
    ext.bind(controls, {Path(__file__).resolve(): sha(__file__)})
    jobs, files, inputs, aliases, search, linked, loaded, prior_log, prefix = (
        reviewed_recipe(build, origins, review_sha256))
    ext.bind(inputs, controls)
    plan, extra, units, opens = lfp.extension(linked + loaded, inputs, last)
    require(not files.keys() & extra.keys(), 'duplicate staged files')
    files.update(extra)
    files[ext.BOOT] += lfp.continuation(units)
    jobs = schedule(build, jobs, units, opens)
    return plan, jobs, files, inputs, aliases, search, linked, loaded, units, prior_log, prefix


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--build', type=Path)
    parser.add_argument('--last', type=int, default=567)
    for row in ROWS:
        parser.add_argument(f'--through{row}', nargs=2, metavar=('BUILD', 'SHA256'))
    parser.add_argument('--review-sha256', help='reviewed row 355 component-review.json digest')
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
    require(args.build is not None and 356 <= args.last <= 567, 'missing build or wrong LFP range')
    build = args.build.absolute()
    require(build == build.resolve() and build.exists() == args.check, 'wrong build directory')
    if args.check:
        report = current.reconstruct(build, 356, args.last,
                                   lambda p, n: prepare(p, n, origins, args.review_sha256),
                                   lfp.audit_run, source)
        print(json.dumps(report, indent=2))
        return
    prepared = prepare(build, args.last, origins, args.review_sha256)
    plan, jobs, _, inputs, _, _, _, loaded, units, _, _ = prepared
    print(json.dumps(dict(first=356, last=args.last, prior_units=len(loaded), units=len(units),
                          sources=len(plan['ordered_sources']), commands=len(jobs), inputs=len(inputs),
                          exports=len(plan['expected_exact_exports']),
                          declarations=len(plan['expected_exact_declaration_bindings']),
                          type_witnesses=len(plan['expected_type_witnesses']),
                          preview_only=not args.execute, source_only=False, predecessor_checked=True,
                          proof_acceptance=False, full_port_complete=False)), flush=True)
    if args.execute:
        current.execute(build, prepared, lfp.audit_run, source)


if __name__ == '__main__':
    main()
