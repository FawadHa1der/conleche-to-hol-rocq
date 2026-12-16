#!/usr/bin/env python3
"""Append the pin definitions and their dependents to a reviewed row 166 replay.

Use --through110 DIRECTORY SHA256 and --through166 DIRECTORY SHA256 for
execution or reconstruction. Without either option, preview the sources and
commands without invoking a compiler. Every replay runs all initializers.
"""
import argparse
import json
from pathlib import Path
import sys

import check_hol_knot_replay as check
from check_hol_stage3_delta import source_bindings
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


def prepare(build, last=197, origins=()):
    require(167 <= last <= 567 and len(origins) in (0, 2), 'wrong replay range or origins')
    earlier = origins[0] if origins else None
    (_, jobs, files, inputs, aliases, search, linked, loaded, units166, _, prefix) = (
        ext.prepare(build, 166, earlier))
    loaded = loaded + units166
    prior_log = None
    if origins:
        root, digest = origins[1]
        checked_bytes(root / 'knot-result.json', digest)
        audit = check.reconstruct(root, 111, 166, lambda b, n: ext.prepare(b, n, earlier),
                                  ext.audit_run, {'knot110_result_sha256': earlier[1]})
        prior_log = previous_objects(root, digest, audit, linked, loaded, files, inputs)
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
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--execute', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    sys.setrecursionlimit(10000)
    build = args.build.absolute()
    require(build == build.resolve() and build.exists() == args.check, 'wrong build directory')
    origins = [(Path(pair[0]).resolve(strict=True), pair[1])
               for pair in (args.through110, args.through166) if pair]
    require(len(origins) == 2 or (not origins and not args.execute and not args.check),
            'both reviewed origins required')
    source = {f'knot{n}_result_sha256': item[1] for n, item in zip((110, 166), origins)}
    if args.check:
        report = check.reconstruct(build, 167, args.last, lambda p, n: prepare(p, n, origins),
                                   audit_run, source)
        print(json.dumps(report, indent=2))
        return
    prepared = prepare(build, args.last, origins)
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
