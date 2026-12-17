#!/usr/bin/env python3
"""Append the pin definitions and their dependents to a reviewed row 166 replay.

Use --through110 DIRECTORY SHA256 and --through166 DIRECTORY SHA256 for
execution or reconstruction, together with --review-sha256 DIGEST of the
reviewed row 166 component-review.json. Without origins, preview the sources and
commands without invoking a compiler. Every replay runs all initializers.
"""
import argparse
import json
from pathlib import Path
import sys

import check_hol_knot_replay as check
from check_hol_stage3_delta import source_bindings
import driver_exit
import hol_knot_after as pins
import hol_knot_extension as ext
from linux_job import sha
import replay_hol_knot as knot
from replay_hol_stage2 import CLOUD, checked_bytes, prefix_digest, require
from replay_hol_stage3 import commands


def previous_objects(build, digest, audit, linked, loaded, files, inputs):
    """Bind the audited predecessor, then copy only authenticated pairs."""
    path = build / 'knot-result.json'
    result = json.loads(checked_bytes(path, digest))
    require(audit['result_sha256'] == digest and audit['audit_reproduced'] is True
            and (audit['first'], audit['last']) == (111, 166)
            and result['baseline_units'] == linked and result['loaded_units'] == loaded,
            'wrong preceding replay')
    log = Path(result['commands'][-1]['attempt']) / 'command.log'
    ext.bind(inputs, {path: digest, log: audit['runtime_log_sha256'],
                      build / 'knot-audit.json': audit['audit_sha256']})
    expected = result['inputs']
    require(files[ext.BOOT] == checked_bytes(build / ext.BOOT, expected[str(build / ext.BOOT)]),
            'different bootstrap before pins')
    for unit in loaded:
        for suffix in ('.cmi', '.cmo'):
            name = unit.lower() + suffix
            src = build / name
            require(not src.is_symlink(), 'aliased predecessor object')
            data = checked_bytes(src, expected[str(src)])
            if name in files:
                require(data == files[name], 'earlier object changed ' + name)
            else:
                files[name] = data
                inputs[str(src)] = expected[str(src)]
    return log


def schedule(build, earlier, units, opens):
    # Unlike the original base templates, the first four earlier units use
    # Camlp5. Select the plain terminal and HOL auditor explicitly.
    require(earlier[-4]['label'] == 'compile_' + ext.TERMINAL and
            earlier[-5]['label'] == 'compile_' + ext.AUDITOR and
            earlier[-1]['label'] == 'ocamlrun' and earlier[-1]['seconds'] == 2400,
            'unexpected preceding command schedule')
    templates = [earlier[0], earlier[-4], None, earlier[-5], *earlier[-3:]]
    jobs = commands(build, templates, units, opens)
    for unit, job in zip(units, jobs[1:-3], strict=True):
        require(job['label'] == 'compile_' + unit and
                ('-pp' in job['command']) == (unit != pins.TERMINAL),
                'wrong HOL syntax for ' + unit)
    return jobs


MONITOR = CLOUD / 'hol_pins_exit.py'
CHECKERS = {
    MONITOR: 'f2a0d3787185be1053bc2d421d3a6bfe53ddfb2b0780c2078eec547cb9d8732f',
    CLOUD / 'driver_exit.py': '50fc6a44d9320d6ffb869c279a80c1964ae9cbba04d44298c992f2bf7de54aa1',
    CLOUD / 'hol_knot_extension.py': 'd0d3ce20c49fa1c2805443daaaf0118ef6aaf0e8fb86639a822080b11ade0216',
    CLOUD / 'hol_knot_after.py': 'dedea6b777d85f2fe7813a7b1b548620f0412e59e018c5ec5f2857dfb584cf3c',
    CLOUD / 'hol_knot_abbrevs.py': '6205173c406787020c6f4ca5cef18baf00e52d391717e093ccf46600b79de681',
    CLOUD / 'hol_knot_after_render.py': 'e963507ae535540e4d000e01a7bcfeb2fa668fe649bbb5dd9311766a053c6b9f',
    CLOUD / 'hol_knot_after_sources.py': '5e89ee13fe5e62710c2a8e994838b464164afac555fda3cfdd0f2f4e6221e18c',
}
OLD_REVIEW = 'd775b322fe72868d198c58700c7a61222982f52baf2eb07344ab9caf8e6f1cd1'


def review_inputs(origins, review_sha256, audit):
    """Tie the live reconstruction to both independent component reviews."""
    (prior, old_digest), (root, digest) = origins
    folder = CLOUD / 'evidence' / root.name
    old = CLOUD / 'evidence' / prior.name / 'component-review.json'
    report, replay = folder / 'component-review.json', folder / 'checked-replay.json'
    previous = json.loads(checked_bytes(old, OLD_REVIEW))
    record = json.loads(checked_bytes(report, review_sha256))
    require(previous['component_replay_accepted'] is True and previous['result_sha256'] == old_digest
            and record['previous_review_sha256'] == OLD_REVIEW and record['component_replay_accepted'] is True
            and previous['mathematical_prefix_after'] == record['mathematical_prefix_before'] == 451
            and record['mathematical_prefix_after'] == 507 and record['mathematical_sources_added'] == 56
            and record['registered_units_after'] == 610 and record['closed_exports'] == 320
            and record['declarations'] == 154 and record['preserved_axioms'] == 3
            and record['preserved_rewrites'] == 34, 'incomplete predecessor component review')
    require(json.loads(checked_bytes(replay, record['review_sha256'])) == audit
            and audit['result_sha256'] == digest and audit['knot110_result_sha256'] == old_digest
            and audit['audit_reproduced'] is True
            and all(record[k] == audit[k] for k in ('result_sha256', 'audit_sha256',
                                                    'plan_sha256', 'runtime_log_sha256'))
            and all(r[k] is False for r in (record, audit, previous)
                    for k in ('full_port_complete', 'proof_acceptance')),
            'changed review or predecessor audit')
    argv = [sys.executable, '-B', '-u', 'verification/cloud/hol_knot_extension.py',
            '--build', str(root), '--predecessor', str(prior), '--result-sha256', old_digest,
            '--last', '166', '--execute']
    end = driver_exit.verify(argv)
    require(end['exit_code'] == end['wait_status'] == 0 and end['signal'] is None
            and end['result_sha256'] == digest, 'unverified predecessor process exit')
    return {old: OLD_REVIEW, report: review_sha256, replay: record['review_sha256'],
            **{folder / name: sha(folder / name) for name in
               ('driver-start.json', 'driver-exit.json', 'launch-tool-return.json', 'driver.log')}}


def relocate(jobs, root, build):
    """Change only the working directory, private runtime and bootstrap paths."""
    require(root != build and root.parent == build.parent, 'expected separate sibling builds')
    def names(b):
        return [str(b), 'HOME=' + str(b / 'runtime-home'), 'TMPDIR=' + str(b / 'runtime-tmp'),
                str(b / Path(ext.BOOT).with_suffix('.cmo')), str(b / 'stage2-baseline.byte')]
    mapping = dict(zip(names(root), names(build), strict=True))
    def move(arg):
        if arg in mapping:
            return mapping[arg]
        require(str(root) not in arg and str(build) not in arg, 'unexpected working path in command')
        return arg
    result = []
    for job in jobs:
        row = dict(job)
        row['command'] = [move(arg) for arg in job['command']]
        if 'child_environment' in job:
            env = row['child_environment'] = dict(job['child_environment'])
            for key in ('HOME', 'TMPDIR'):
                env[key] = mapping[key + '=' + env[key]].split('=', 1)[1]
        require(all(Path(p).parent == root for p in job['outputs']), 'nonlocal output')
        row['outputs'] = [str(build / Path(p).name) for p in job['outputs']]
        result.append(row)
    return result


def reviewed_recipe(build, origins, review_sha256):
    """Reconstruct the row 166 recipe once. Never reuse mutable staging maps."""
    earlier, (root, digest) = origins
    checked_bytes(root / 'knot-result.json', digest)
    recipe = ext.prepare(root, 166, earlier)
    _, jobs, files, inputs, aliases, search, linked, loaded, units, log, prefix = recipe

    def restore(path, last):
        require(path == root and last == 166, 'different predecessor request')
        # reconstruct() adds knot-plan.json to files and command outputs to inputs.
        return (recipe[0], jobs, files.copy(), inputs.copy(), aliases, search, linked, loaded,
                units, log, prefix)

    audit = check.reconstruct(root, 111, 166, restore, ext.audit_run,
                              {'knot110_result_sha256': earlier[1]})
    require(root in search and build not in search and not any(
        p in Path(key).parents for key in inputs for p in (root, build)), 'mixed recipe paths')
    ext.bind(inputs, review_inputs(origins, review_sha256, audit))
    loaded = loaded + units
    prior_log = previous_objects(root, digest, audit, linked, loaded, files, inputs)
    return (relocate(jobs, root, build), files, inputs, aliases, (search - {root}) | {build},
            linked, loaded, prior_log, prefix)


def prepare(build, last=197, origins=(), review_sha256=None):
    require(167 <= last <= 567 and len(origins) in (0, 2)
            and bool(origins) == bool(review_sha256), 'wrong replay range or origins')
    if origins:
        jobs, files, inputs, aliases, search, linked, loaded, prior_log, prefix = (
            reviewed_recipe(build, origins, review_sha256))
    else:
        (_, jobs, files, inputs, aliases, search, linked, loaded, units166, prior_log, prefix) = (
            ext.prepare(build, 166))
        loaded = loaded + units166
    ext.bind(inputs, CHECKERS)
    ext.bind(inputs, {Path(__file__).resolve(): sha(__file__)})
    plan, extra, units, opens = pins.extension(linked + loaded, inputs, last)
    source_bindings(CLOUD.parents[1] / 'hol-light', plan)
    require(not files.keys() & extra.keys(), 'duplicate staged files')
    files.update(extra)
    files[ext.BOOT] += pins.continuation(units)
    jobs = knot.batch_sources(build, schedule(build, jobs, units, opens), units)
    return plan, jobs, files, inputs, aliases, search, linked, loaded, units, prior_log, prefix


def records(previous, actual):
    """Reproduce all old protocol observations, including intermediate states."""
    for text in (previous, actual):
        require(text.endswith('\n') and not any(s in text for s in
                ('\r', '\x00', 'Fatal error:', 'Exception:', 'Error in included file')),
                'incomplete or failed replay')

    def observe(text):
        return [row for row in text.splitlines() if row.startswith(ext.PROTOCOL + pins.PROTOCOL)]

    require(actual.splitlines().count('PINS_BEGIN') == 1, 'missing or repeated pin replay')
    replay, suffix = actual.split('\nPINS_BEGIN\n')
    require(observe(replay) == observe(previous), 'predecessor observations changed')
    # NEXT has two snapshots. The second one immediately precedes PINS.
    _, segment = replay.split('\nNEXT_BEGIN\n')
    _, next_phase = segment.split('CLOUD_STAGE2_STATE_END\tAFTER_SETS\t')
    _, old, tail = ext.phase(next_phase.splitlines(), 'NEXT')
    require(not tail, 'trailing predecessor events')
    lines, new, tail = ext.phase(suffix.splitlines(), 'PINS')
    require(not tail, 'trailing pin events')
    return old, new, [row.split('\t') for row in observe('\n'.join(lines))]


def audit_run(log, prior_log, linked, loaded, units, prefix, plan):
    require(prior_log is not None and loaded[-1] == ext.TERMINAL, 'missing row 166 replay')
    with prior_log.open('rb') as before, log.open('rb') as after:
        require(prefix_digest(before) == prefix_digest(after) == prefix, 'changed HOL prefix')
        old, new, rows = records(before.read().decode(), after.read().decode())
    return pins.audit_records(old, new, plan, rows, linked + loaded, units)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, required=True)
    parser.add_argument('--last', type=int, default=197)
    parser.add_argument('--through110', nargs=2, metavar=('BUILD', 'SHA256'))
    parser.add_argument('--through166', nargs=2, metavar=('BUILD', 'SHA256'))
    parser.add_argument('--review-sha256', help='SHA256 of reviewed row 166 component-review.json')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--execute', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    sys.setrecursionlimit(10000)
    build = args.build.absolute()
    require(build == build.resolve() and build.exists() == args.check, 'wrong build directory')
    origins = [(Path(pair[0]).resolve(strict=True), pair[1])
               for pair in (args.through110, args.through166) if pair]
    require((len(origins) == 2 and args.review_sha256)
            or (not origins and not args.execute and not args.check and not args.review_sha256),
            'both reviewed origins required')
    source = {f'knot{n}_result_sha256': item[1] for n, item in zip((110, 166), origins)}
    if origins:
        source['knot166_review_sha256'] = args.review_sha256
    if args.check:
        report = check.reconstruct(build, 167, args.last, lambda p, n: prepare(p, n, origins, args.review_sha256),
                                   audit_run, source)
        print(json.dumps(report, indent=2))
        return
    prepared = prepare(build, args.last, origins, args.review_sha256)
    plan, jobs, _, inputs, _, _, _, loaded, units, _, _ = prepared
    print(json.dumps(dict(first=167, last=args.last, prior_units=len(loaded), units=len(units),
                          sources=len(plan['ordered_sources']), commands=len(jobs), inputs=len(inputs),
                          exports=len(plan['expected_exact_exports']),
                          declarations=len(plan['expected_exact_declaration_bindings']),
                          preview_only=not args.execute, predecessor_checked=bool(origins),
                          proof_acceptance=False, full_port_complete=False)), flush=True)
    if args.execute:
        knot.execute(build, prepared, audit_run, source)


if __name__ == '__main__':
    main()
