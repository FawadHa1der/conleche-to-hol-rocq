#!/usr/bin/env python3
"""Replay the first installer relation and its consumers through row 715.

The source preview requires only the frozen source catalogue. The full
recipe authenticates all six previous builds and the reviewed row 567
result. All inherited initializers run again. Neither execution nor
reconstruction grants component or port acceptance.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys

import hol_knot_extension as ext
import hol_knot_inductive as irun
import hol_knot_lfp as previous
import hol_knot_lfp_segment as lfp
import hol_knot_pins as pins
import hol_lfp_exit
import hol_parallel_hashes as current
from linux_job import sha
import replay_hol_knot as knot
from replay_hol_stage2 import CLOUD, checked_bytes, prefix_digest, require
from replay_hol_stage3 import commands

RESULT567 = '2b313825a8239a44d9a581de83a55e59905d23f9dd123d8629761f973fc0ea24'
REV567 = 'bd9530609e64ee04ceaa4f9867f06b79540296a1c689f21430f56ded7c591d7f'
ROWS = (*previous.ROWS, 567)
CHECKERS = {
    CLOUD / 'hol_parallel_hashes.py': 'f5490413295d6125b1590d3aca41e48ca3d9e62aa320ecd3c9efe847b91bdcfd',
    CLOUD / 'linux_job_parallel.py': '660522709059b1d6f20ecad7053bcee098923a872f2defff7e86ff02af1b5586',
    CLOUD / 'hol_knot_lfp.py': 'b448686115e3f3d858ce04b03b3040f6e0cffad514899d9254963f419d24f2f6',
    CLOUD / 'hol_knot_lfp_segment.py': '4a88b6d3a15d310fc0d76d8cf77cba1dc46e97f302c388fe0815f53747eb191c',
    CLOUD / 'hol_lfp_exit.py': 'da01e7132bb84312f1d234ec201af3c55c1b4f5ab555d5b42491b658997fc752',
    CLOUD / 'hol_knot_inductive.py': '45c9d6760c146c6ecee611600278c1568bad9a93933cda289cc8b80c736cbcc9',
    CLOUD / 'hol_knot_inductive_audit.py': '92f041e73e90a32cca0186fedd85ee82a94be94dfde3575c6c12900f73f30fec',
    CLOUD / 'hol_knot_inductive_sources.py': 'f4a7bc8c8b20d419de96dadc0f4f02f668910cc0cdc49d035cf2020088389b14',
    CLOUD / 'hol_irun_exit.py': '7a2589d49d9aef76c8e6c157a577be70db5328d5e4114834d74e2ef5dd6ddfb3',
}
PLAN567 = '5cde7f090dc1c451189acb09685ade7948f5883486d3fe70f4b392af78f66694'
PLAN715 = 'f9425d8f1b0b03eeab1cc907b8db3f3062986873ce4bc5e90e953274aeacfb2a'
HEAD = 'source_fueledRun'


def selection(prior, inputs, last):
    require(type(last) is int and 568 <= last <= 715, 'invalid installer range')
    require(prior[-2:] == [lfp.AUDITOR, lfp.TERMINAL], 'missing LFP controls')
    ext.bind(inputs, CHECKERS)
    plan, files, units, opens = irun.extension(prior, inputs, last)
    irun.sources.source_bindings(CLOUD.parents[1] / 'hol-light', plan)
    require(len({u.lower() for u in prior + units}) == len(prior + units)
            and not irun.support(plan) and not plan['expected_type_bindings']
            and [r['head'] for r in plan['expected_inductive_bindings']] == [HEAD],
            'unexpected relation, type or module')
    if last == 715:
        data = (json.dumps(plan, indent=2, sort_keys=True) + '\n').encode()
        require(hashlib.sha256(data).hexdigest() == PLAN715, 'changed installer plan')
    return plan, files, units, opens


def static_preview(last):
    require(type(last) is int and 568 <= last <= 715, 'invalid installer range')
    catalog = knot.sources
    rows = json.loads(checked_bytes(catalog.PLAN, catalog.PLAN_SHA256))['ordered_units']
    names = {r['unit'] for r in rows}
    needed = {u for row in rows[567:last] for u in row['dependency_units']}
    earlier = [r['unit'] for r in rows[:567]] + sorted(needed - names)
    earlier.extend([lfp.AUDITOR, lfp.TERMINAL])
    plan, files, units, opens = selection(earlier, {}, last)
    serialized = (json.dumps(plan, indent=2, sort_keys=True) + '\n').encode()
    return dict(first=568, last=last, sources=len(opens), units=len(units),
                exports=len(plan['expected_exact_exports']),
                declarations=len(plan['expected_exact_declaration_bindings']),
                type_witnesses=len(plan['expected_type_witnesses']),
                inductive_relations=[HEAD], relation_witnesses=len(irun.audit.names(plan)),
                plan_sha256=hashlib.sha256(serialized).hexdigest(),
                observer_sha256=hashlib.sha256(files[irun.AUDITOR.lower() + '.ml']).hexdigest(),
                continuation_sha256=hashlib.sha256(irun.continuation(plan, units)).hexdigest(),
                preview_only=True, source_only=True, predecessor_checked=False,
                proof_acceptance=False, full_port_complete=False)


def lineage(origins, review_sha256):
    require(RESULT567 is not None and REV567 is not None and len(origins) == len(ROWS)
            and review_sha256 == REV567 and origins[-1][1] == RESULT567
            and len({p for p, _ in origins}) == len(ROWS), 'wrong origins or row 567 review')
    return dict(previous.lineage(origins[:-1], previous.REV355),
                knot567_result_sha256=RESULT567, knot567_review_sha256=REV567)


def check_review(record, audit, origins):
    require(record['component_replay_accepted'] is True
            and record['previous_review_sha256'] == previous.REV355
            and record['mathematical_prefix_before'] == 696 and record['mathematical_prefix_after'] == 908
            and record['mathematical_sources_added'] == audit['sources'] == 212
            and record['registered_units_before'] == 805
            and record['registered_units_after'] == audit['registered_units'] == 1019
            and record['closed_exports'] == audit['exports'] == 810
            and record['declarations'] == audit['declarations'] == 107
            and record['bodies'] == dict(new_definition=78, new_recursive_definition=29)
            and record['new_type_operators'] == 1 and audit['new_types'] == {lfp.DATUM: 0}
            and record['type_witnesses'] == audit['type_witnesses'] == 2
            and record['new_basic_definitions'] == audit['new_definitions'] == 109
            and record['new_constants'] == audit['new_constants'] == 111
            and record['preserved_axioms'] == 3 and record['preserved_rewrites'] == 34
            and record['snapshots'] == dict(NAT=[3, 2449, 34, 82, 2607], LFP=[3, 2558, 34, 83, 2718])
            and len(record['generated_type_renamings']) == audit['renamings']
            and record['source_changes'] == 0 and record['abbreviations'] == dict(
                snapshots=215, added=[], final_names=['nat_pin_set', 'source_promise_payload', 'string'],
                full_port_complete=False), 'incomplete row 567 component review')
    require((record['first'], record['last']) == (audit['first'], audit['last']) == (356, 567)
            and audit['result_sha256'] == RESULT567 and audit['audit_reproduced'] is True
            and all(audit[k] == v for k, v in previous.lineage(origins[:-1], previous.REV355).items())
            and audit['plan_sha256'] == PLAN567 and audit['commands'] == 194
            and all(record[k] == audit[k] for k in ('result_sha256', 'audit_sha256',
                                                     'plan_sha256', 'runtime_log_sha256', 'commands'))
            and all(r[k] is False for r in (record, audit)
                    for k in ('full_port_complete', 'proof_acceptance')), 'row 567 replay mismatch')


def review_inputs(origins, audit):
    root, digest = origins[-1]
    folder = CLOUD / 'evidence' / root.name
    report = folder / 'component-review.json'
    replay = folder / 'checked-replay.json'
    record = json.loads(checked_bytes(report, REV567))
    require(json.loads(checked_bytes(replay, record['review_sha256'])) == audit,
            'checked replay changed')
    check_review(record, audit, origins)
    argv = [sys.executable, '-B', '-u', 'verification/cloud/hol_knot_lfp.py', '--build', str(root)]
    for row, (path, pin) in zip(ROWS[:-1], origins[:-1], strict=True):
        argv.extend([f'--through{row}', str(path), pin])
    argv.extend(['--review-sha256', previous.REV355, '--last', '567', '--execute'])
    end = hol_lfp_exit.verify(argv)
    require(end['exit_code'] == end['wait_status'] == 0 and end['signal'] is None
            and end['result_sha256'] == digest, 'unverified row 567 process exit')
    files = ['driver-start.json', 'driver-exit.json', 'launch-tool-return.json', 'driver.log']
    # The monitored waitpid is authoritative if the original client disconnected.
    if (folder / 'terminal-tool-return.json').exists():
        files.append('terminal-tool-return.json')
    bindings = {report: REV567, replay: record['review_sha256'],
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
    checked_bytes(CLOUD / 'evidence' / root.name / 'component-review.json', REV567)
    plan, jobs, files, inputs, aliases, search, linked, loaded, units, log, prefix = (
        previous.prepare(root, 567, origins[:-1], previous.REV355))

    def restore(where, last):
        require(where == root and last == 567, 'different predecessor request')
        return (plan, jobs, files.copy(), inputs.copy(), aliases, search, linked, loaded, units, log, prefix)

    audit = current.reconstruct(root, 356, 567, restore, lfp.audit_run,
                                previous.lineage(origins[:-1], previous.REV355))
    require(root in search and build not in search and not any(
        p in Path(key).parents for key in inputs for p in (root, build)), 'mixed recipe paths')
    ext.bind(inputs, review_inputs(origins, audit))
    loaded = loaded + units
    require(result['baseline_units'] == linked and result['loaded_units'] == loaded
            and len(linked) == 428 and len(loaded) == 591 and len(set(linked + loaded)) == 1019
            and loaded[-2:] == [lfp.AUDITOR, lfp.TERMINAL], 'wrong row 567 registry')
    prior_log = Path(result['commands'][-1]['attempt']) / 'command.log'
    ext.bind(inputs, {path: pin, root / 'knot-audit.json': audit['audit_sha256'],
                      prior_log: audit['runtime_log_sha256']})
    staged = {k for k in files if k.endswith(('.cmo', '.cmi'))}
    require(staged == {u.lower() + suffix for u in loaded[:-len(units)]
                       for suffix in ('.cmi', '.cmo')}, 'unexpected inherited object inventory')
    previous.previous.stage_objects(root, loaded, result['inputs'], files, inputs)
    return (pins.relocate(jobs, root, build), files, inputs, aliases, (search - {root}) | {build},
            linked, loaded, prior_log, prefix)


def schedule(build, earlier, units, opens):
    require(earlier[-4]['label'] == 'compile_' + lfp.TERMINAL
            and earlier[-5]['label'] == 'compile_' + lfp.AUDITOR
            and earlier[-1]['label'] == 'ocamlrun' and earlier[-1]['seconds'] == 2400,
            'unexpected row 567 schedule')
    require(units[-2:] == [irun.AUDITOR, irun.TERMINAL] and set(opens) == set(units[:-2]),
            'wrong relation compile units')
    templates = [earlier[0], earlier[-4], None, earlier[-5], *earlier[-3:]]
    jobs = commands(build, templates, units, opens)
    for unit, job in zip(units, jobs[1:-3], strict=True):
        require(job['label'] == 'compile_' + unit and ('-pp' in job['command']) == (unit != irun.TERMINAL),
                'wrong parser for ' + unit)
    return knot.batch_sources(build, jobs, units)


def prepare(build, last, origins, review_sha256):
    require(type(last) is int and 568 <= last <= 715, 'wrong installer range')
    lineage(origins, review_sha256)
    require(Path(__file__).resolve() == CLOUD / 'hol_knot_irun.py'
            and all(Path(mod.__file__).resolve() == CLOUD / Path(mod.__file__).name
                    for mod in (irun, irun.sources, irun.audit, lfp, previous, pins,
                                hol_lfp_exit, current, ext, knot)),
            'expected installed replay modules')
    controls = {}
    ext.bind(controls, CHECKERS)
    ext.bind(controls, current.supervisor_files())
    ext.bind(controls, {Path(__file__).resolve(): sha(__file__)})
    jobs, files, inputs, aliases, search, linked, loaded, prior_log, prefix = (
        reviewed_recipe(build, origins, review_sha256))
    ext.bind(inputs, controls)
    plan, extra, units, opens = selection(linked + loaded, inputs, last)
    require(not files.keys() & extra.keys(), 'duplicate staged files')
    files.update(extra)
    files[ext.BOOT] += irun.continuation(plan, units)
    jobs = schedule(build, jobs, units, opens)
    require(last != 715 or len(jobs) == 139, 'unexpected command count')
    return plan, jobs, files, inputs, aliases, search, linked, loaded, units, prior_log, prefix


def _events(stream):
    """Keep all audit families, including the three relation witnesses."""
    prefixes = (ext.PROTOCOL + lfp.pins.PROTOCOL + lfp.post.PROTOCOL +
                lfp.nat.PROTOCOL + lfp.PROTOCOL + irun.PROTOCOL)
    boundary = None
    for raw in stream:
        line = raw.decode()
        require(line.endswith('\n') and line.splitlines() == [line[:-1]]
                and not any(s in line for s in ('\r', '\x00', 'Fatal error:', 'Exception:',
                                                'Error in included file')), 'incomplete or failed replay')
        line = line[:-1]
        if line.startswith('CLOUD_STAGE2_STATE_'):
            phase = line.split('\t', 2)[1:2]
            if boundary:
                require(phase == [boundary], 'changed snapshot phase')
            elif phase in (['NAT'], ['LFP'], ['IRUN']):
                boundary = phase[0]
        elif boundary:
            require((boundary, line) in (('NAT', 'LFP_BEGIN'), ('LFP', 'IRUN_BEGIN')),
                    'trailing or interrupted terminal snapshot')
            boundary = None
        if line.startswith(prefixes):
            yield line


def _read(previous_log, actual):
    """The LFP review already decodes NAT. Match the entire prior stream first."""
    current = _events(actual)
    snapshot = []
    boundaries = 0
    for line in _events(previous_log):
        require(not line.startswith(irun.TAG) and next(current, None) == line,
                'predecessor observations changed')
        if line == 'LFP_BEGIN':
            boundaries += 1
        if line.startswith('CLOUD_STAGE2_STATE_') and line.split('\t', 2)[1:2] == ['LFP']:
            snapshot.append(line)
        elif snapshot:
            raise ValueError('trailing predecessor event')
    require(boundaries == 1 and snapshot and next(current, None) == 'IRUN_BEGIN',
            'missing relation boundary')
    old = knot.final_state(snapshot, 'LFP')
    del snapshot
    rows, final = [], []
    for line in current:
        if line.startswith('CLOUD_STAGE2_STATE_'):
            final.append(line)
        else:
            require(not final and line != 'IRUN_BEGIN', 'misplaced relation event')
            rows.append(line.split('\t'))
    require(final, 'missing final relation snapshot')
    return old, knot.final_state(final, 'IRUN'), rows


def combined(report, plan):
    """Count the independently verified least relation exactly once."""
    ordinary = report['registrations']
    delta = report['combined_registrations']
    count = len(plan['expected_exact_declaration_bindings'])
    require(ordinary['new_types'] == {} and not report['witnesses']
            and ordinary['new_constants'] == ordinary['new_definitions'] == count
            and delta == dict(new_constants=count + 1, new_definitions=count + 1,
                              auxiliaries=[HEAD], types=[], relations=[HEAD])
            and list(report['auxiliary_witnesses']) == irun.audit.names(plan)
            and len(report['auxiliary_witnesses']) == 3, 'unaccounted registration')
    report['ordinary_registrations'] = ordinary
    report['registrations'] = dict(ordinary, new_constants=delta['new_constants'],
                                   new_definitions=delta['new_definitions'])
    return report


def audit_run(log, prior_log, linked, loaded, units, prefix, plan):
    require(prior_log is not None and loaded[-2:] == [lfp.AUDITOR, lfp.TERMINAL],
            'missing row 567 replay')
    irun.sources.source_bindings(log.parents[2], plan)
    with prior_log.open('rb') as before, log.open('rb') as after:
        require(prefix_digest(before) == prefix_digest(after) == prefix, 'changed HOL prefix')
        old, new, rows = _read(before, after)
    report = irun.audit_records(old, new, plan, rows, linked + loaded, units)
    return combined(report, plan)


def reconstruct(build, last, prepare_segment, source):
    """Return the same digestible replay summary to the CLI and any successor."""
    report = current.reconstruct(build, 568, last, prepare_segment, audit_run, source)
    report.update(inductive_relations=[HEAD], relation_witnesses=3)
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
                          proof_acceptance=False, full_port_complete=False)), flush=True)
    if args.execute:
        current.execute(build, prepared, audit_run, source)


if __name__ == '__main__':
    main()
