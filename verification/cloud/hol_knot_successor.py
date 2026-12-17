"""Shared mechanics for a complete single-process HOL successor replay.

Callers supply the pinned predecessor, monitor, previous audit requirements
and new observer. No state, evidence or command is reused without checking
the prior receipt chain and reconstructing the original audit.
"""
import argparse
import json
from pathlib import Path
import sys

import hol_knot_extension as ext
import hol_knot_nat as nat
import hol_knot_pins as pins
import hol_parallel_hashes as current
from linux_job import sha
import replay_hol_knot as knot
from replay_hol_stage2 import CLOUD, checked_bytes, require
from replay_hol_stage3 import commands


def review_inputs(root, origins, result, audit, previous, last, review_pin, previous_review, monitor, check):
    """Join the exact child exit, component decision and regenerated summary."""
    folder = CLOUD / 'evidence' / root.name
    report = folder / 'component-review.json'
    replay = folder / 'checked-replay.json'
    record = json.loads(checked_bytes(report, review_pin))
    require(json.loads(checked_bytes(replay, record['review_sha256'])) == audit,
            'checked replay changed')
    require(type(record['command_inputs']) is int and record['command_inputs'] == len(result['inputs'])
            and record['bootstrap_sha256'] == result['inputs'][str(root / ext.BOOT)],
            'different command inventory or bootstrap')
    check(record, audit, origins)
    require(len(previous.ROWS)+1 == len(origins)
            and Path(previous.__file__).resolve() == CLOUD.parents[1] / monitor.DRIVER,
            'wrong monitor target or predecessor count')
    argv = [sys.executable, '-B', '-u', monitor.DRIVER, '--build', str(root)]
    for row, (path, pin) in zip(previous.ROWS, origins[:-1], strict=True):
        argv.extend([f'--through{row}', str(path), pin])
    argv.extend(['--review-sha256', previous_review, '--last', str(last), '--execute'])
    end = monitor.verify(argv)
    require(end['exit_code'] == end['wait_status'] == 0 and end['signal'] is None
            and end['result_sha256'] == origins[-1][1], 'unverified predecessor process exit')
    files = ['driver-start.json', 'driver-exit.json', 'launch-tool-return.json', 'driver.log']
    if (folder / 'terminal-tool-return.json').exists():
        files.append('terminal-tool-return.json')
    bindings = {report: review_pin, replay: record['review_sha256'],
                **{folder / name: sha(folder / name) for name in files}}
    require(all(p.resolve(strict=True) == p for p in bindings), 'aliased predecessor evidence')
    return bindings


def reviewed_recipe(build, origins, previous, last, review_pin, previous_review,
                    monitor, check, old_control, prior_total, new_total):
    """Reconstruct once. Relocate only the authenticated object inventory."""
    root, pin = origins[-1]
    path = root / 'knot-result.json'
    require(all(p.resolve(strict=True) == p and p != build for p, _ in origins)
            and root.parent == build.parent and not path.is_symlink(), 'unexpected predecessor path')
    result = json.loads(checked_bytes(path, pin))
    checked_bytes(CLOUD / 'evidence' / root.name / 'component-review.json', review_pin)
    plan, jobs, files, inputs, aliases, search, linked, loaded, units, log, prefix = (
        previous.prepare(root, last, origins[:-1], previous_review))

    def restore(where, expected):
        require(where == root and expected == last, 'different predecessor request')
        return (plan, jobs, files.copy(), inputs.copy(), aliases, search, linked, loaded, units, log, prefix)

    audit = previous.reconstruct(root, last, restore, previous.lineage(origins[:-1], previous_review))
    require(root in search and build not in search and not any(
        p in Path(key).parents for key in inputs for p in (root, build)), 'mixed recipe paths')
    ext.bind(inputs, review_inputs(root, origins, result, audit, previous, last,
                                  review_pin, previous_review, monitor, check))
    require(len(loaded) + len(linked) == prior_total, 'wrong inherited inventory size')
    loaded = loaded + units
    require(result['baseline_units'] == linked and result['loaded_units'] == loaded
            and len(linked) == 428 and len(loaded) + len(linked) == len(set(linked + loaded)) == new_total
            and loaded[-2:] == [old_control.AUDITOR, old_control.TERMINAL], 'wrong predecessor registry')
    prior_log = Path(result['commands'][-1]['attempt']) / 'command.log'
    ext.bind(inputs, {path: pin, root / 'knot-audit.json': audit['audit_sha256'],
                      prior_log: audit['runtime_log_sha256']})
    staged = {k for k in files if k.endswith(('.cmo', '.cmi'))}
    require(staged == {u.lower() + suffix for u in loaded[:-len(units)]
                       for suffix in ('.cmi', '.cmo')}, 'unexpected inherited object inventory')
    nat.stage_objects(root, loaded, result['inputs'], files, inputs)
    return (pins.relocate(jobs, root, build), files, inputs, aliases, (search - {root}) | {build},
            linked, loaded, prior_log, prefix)


def schedule(build, earlier, units, opens, old, new):
    require(earlier[-4]['label'] == 'compile_' + old.TERMINAL
            and earlier[-5]['label'] == 'compile_' + old.AUDITOR
            and earlier[-1]['label'] == 'ocamlrun' and earlier[-1]['seconds'] == 2400,
            'unexpected predecessor schedule')
    require(units[-2:] == [new.AUDITOR, new.TERMINAL] and list(opens) == units[:-2],
            'wrong compile units or order')
    templates = [earlier[0], earlier[-4], None, earlier[-5], *earlier[-3:]]
    jobs = commands(build, templates, units, opens)
    for unit, job in zip(units, jobs[1:-3], strict=True):
        require(job['label'] == 'compile_' + unit and ('-pp' in job['command']) == (unit != new.TERMINAL),
                'wrong parser for ' + unit)
    return knot.batch_sources(build, jobs, units)


def events(stream, stages, prefixes):
    """Track contiguous terminal states and immediate transitions at every later phase."""
    next_phase = dict(zip(stages[:-1], stages[1:], strict=True))
    boundary = None
    for raw in stream:
        line = raw.decode()
        require(line.endswith('\n') and line.splitlines() == [line[:-1]]
                and not any(s in line for s in ('\r', '\x00', 'Fatal error:', 'Exception:',
                                                'Error in included file')), 'incomplete or failed replay')
        line = line[:-1]
        if line.startswith('CLOUD_STAGE2_STATE_'):
            phase = line.split('\t', 2)[1:2]
            require(phase and (not boundary or phase == [boundary]), 'changed snapshot phase')
            if phase[0] in stages:
                boundary = phase[0]
        elif boundary:
            require(boundary in next_phase and line == next_phase[boundary] + '_BEGIN',
                    'trailing or interrupted terminal snapshot')
            boundary = None
        if line.startswith(prefixes):
            yield line


def snapshots(previous_log, actual, stages, prefixes):
    """Compare the ordered prefix including old witnesses, then decode adjacent states."""
    old_phase, phase = stages[-2:]
    current_stream = events(actual, stages, prefixes)
    snapshot, boundaries = [], 0
    for line in events(previous_log, stages, prefixes):
        require(not line.startswith(phase+'_') and next(current_stream, None) == line,
                'predecessor observations changed')
        if line == old_phase + '_BEGIN':
            boundaries += 1
        if line.startswith('CLOUD_STAGE2_STATE_') and line.split('\t', 2)[1:2] == [old_phase]:
            snapshot.append(line)
        elif snapshot:
            raise ValueError('trailing predecessor event')
    require(boundaries == 1 and snapshot and next(current_stream, None) == phase+'_BEGIN',
            'missing successor boundary')
    old = knot.final_state(snapshot, old_phase)
    del snapshot
    rows, final = [], []
    for line in current_stream:
        if line.startswith('CLOUD_STAGE2_STATE_'):
            final.append(line)
        else:
            require(not final and line != phase+'_BEGIN', 'misplaced successor event')
            rows.append(line.split('\t'))
    require(final, 'missing terminal snapshot')
    return old, knot.final_state(final, phase), rows


def main(driver, argv=None):
    """Use one exact endpoint and all authenticated origins for a successor."""
    parser = argparse.ArgumentParser(description=driver.__doc__, allow_abbrev=False)
    parser.add_argument('--build', type=Path)
    parser.add_argument('--last', type=int, default=driver.LAST, choices=[driver.LAST])
    for row in driver.ROWS:
        parser.add_argument(f'--through{row}', nargs=2, metavar=('BUILD','SHA256'))
    parser.add_argument('--review-sha256', help='accepted predecessor component review digest')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--execute', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args(argv)
    sys.setrecursionlimit(10000)
    origins = [(Path(pair[0]), pair[1]) for row in driver.ROWS if (pair := getattr(args, f'through{row}'))]
    if not (origins or args.review_sha256 is not None or args.check or args.execute):
        print(json.dumps(driver.static_preview(args.last), indent=2))
        return
    source = driver.lineage(origins, args.review_sha256)
    require(args.build is not None, 'missing build')
    build = args.build.absolute()
    require(build == build.resolve() and build.exists() == args.check, 'wrong build directory')
    if args.check:
        report = driver.reconstruct(build, args.last,
                                    lambda p, n: driver.prepare(p, n, origins, args.review_sha256), source)
        print(json.dumps(report, indent=2))
        return
    prepared = driver.prepare(build, args.last, origins, args.review_sha256)
    plan, jobs, _, inputs, _, _, _, loaded, units, _, _ = prepared
    print(json.dumps(dict(first=plan['first'], last=plan['last'], prior_units=len(loaded), units=len(units),
                          sources=len(plan['ordered_sources']), commands=len(jobs), inputs=len(inputs),
                          exports=len(plan['expected_exact_exports']),
                          declarations=len(plan['expected_exact_declaration_bindings']),
                          type_witnesses=len(plan['expected_type_witnesses']), **driver.summary(),
                          preview_only=not args.execute, source_only=False, predecessor_checked=True,
                          proof_acceptance=False, full_port_complete=False)), flush=True)
    if args.execute:
        current.execute(build, prepared, driver.audit_run, source)
