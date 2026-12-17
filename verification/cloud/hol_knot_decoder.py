#!/usr/bin/env python3
"""Run the decoder segment on top of the seven authenticated HOL builds.

Recover the row 715 result with its own relation-aware replay function.
Keep all prior event families and check the complete adjacent snapshots.
Component review is separate.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys

import hol_knot_extension as ext
import hol_knot_decoder_segment as decoder
import hol_knot_irun as previous
import hol_knot_irun_retry as retry
import hol_knot_inductive as irun
import hol_knot_nat as nat
import hol_knot_pins as pins
import hol_irun_retry_exit
import hol_parallel_hashes as current
from linux_job import sha
import replay_hol_knot as knot
from replay_hol_stage2 import CLOUD, checked_bytes, prefix_digest, require
from replay_hol_stage3 import commands

RESULT715 = None
REV715 = None
ROWS = (*previous.ROWS, 715)
CHECKERS = {
    **previous.CHECKERS,
    **retry.CHECKERS,
    CLOUD / 'hol_knot_irun_retry.py': '695d3784ef24f3eb0618b5b8bee4e2288bb28ab8ddce7b63203b39ed287cc3ff',
    CLOUD / 'hol_knot_irun.py': 'd73a6c7444dc1a5086583018bf79ab0f47652f45ad16e5b463ce992f588fb3f4',
    CLOUD / 'hol_knot_decoder_segment.py': '9d379e3792d00aba42e255bde89074c8d43fbd9fe09969520e7e6e2b20d61eb3',
    CLOUD / 'hol_decoder_exit.py': 'b228e28e2ebafa5e020b11f3d174f12514974658bd4a56f7a09b40fcb567963d',
}
PLAN1001 = 'ab852e0f4839641da1b38ab9296a8bc229bede53ad97c93109c8ef87261103a7'


def selection(prior, inputs, last):
    require(type(last) is int and 716 <= last <= 1001, 'invalid decoder range')
    require(prior[-2:] == [irun.AUDITOR, irun.TERMINAL], 'missing IRUN controls')
    ext.bind(inputs, CHECKERS)
    plan, files, units, opens = decoder.extension(prior, inputs, last)
    irun.sources.source_bindings(CLOUD.parents[1] / 'hol-light', plan)
    require(len({u.lower() for u in prior + units}) == len(prior + units)
            and not irun.support(plan) and not plan['expected_type_bindings']
            and not plan['expected_inductive_bindings'] and not plan['expected_type_witnesses'],
            'unexpected relation, type or module')
    if last == 1001:
        data = (json.dumps(plan, indent=2, sort_keys=True) + '\n').encode()
        require(hashlib.sha256(data).hexdigest() == PLAN1001, 'changed decoder plan')
    return plan, files, units, opens


def static_preview(last):
    require(type(last) is int and 716 <= last <= 1001, 'invalid decoder range')
    catalog = knot.sources
    rows = json.loads(checked_bytes(catalog.PLAN, catalog.PLAN_SHA256))['ordered_units']
    names = {r['unit'] for r in rows}
    needed = {u for row in rows[715:last] for u in row['dependency_units']}
    earlier = [r['unit'] for r in rows[:715]] + sorted(needed - names)
    earlier.extend([irun.AUDITOR, irun.TERMINAL])
    plan, files, units, opens = selection(earlier, {}, last)
    serialized = (json.dumps(plan, indent=2, sort_keys=True) + '\n').encode()
    return dict(first=716, last=last, sources=len(opens), units=len(units),
                exports=len(plan['expected_exact_exports']),
                declarations=len(plan['expected_exact_declaration_bindings']),
                type_witnesses=len(plan['expected_type_witnesses']),
                inductive_relations=[], relation_witnesses=len(irun.audit.names(plan)),
                plan_sha256=hashlib.sha256(serialized).hexdigest(),
                observer_sha256=hashlib.sha256(files[decoder.AUDITOR.lower() + '.ml']).hexdigest(),
                continuation_sha256=hashlib.sha256(decoder.continuation(plan, units)).hexdigest(),
                preview_only=True, source_only=True, predecessor_checked=False,
                proof_acceptance=False, full_port_complete=False)


def lineage(origins, review_sha256):
    require(RESULT715 is not None and REV715 is not None and len(origins) == len(ROWS)
            and review_sha256 == REV715 and origins[-1][1] == RESULT715
            and len({p for p, _ in origins}) == len(ROWS), 'wrong origins or row 715 review')
    return dict(previous.lineage(origins[:-1], previous.REV567),
                knot715_result_sha256=RESULT715, knot715_review_sha256=REV715)


def check_review(record, audit, origins):
    require(record['component_replay_accepted'] is True
            and record['previous_review_sha256'] == previous.REV567
            and record['mathematical_prefix_before'] == 908 and record['mathematical_prefix_after'] == 1056
            and record['mathematical_sources_added'] == audit['sources'] == 148
            and record['registered_units_before'] == 1019
            and record['registered_units_after'] == audit['registered_units'] == 1169
            and record['closed_exports'] == audit['exports'] == 453
            and record['declarations'] == audit['declarations'] == 47
            and record['bodies'] == dict(new_definition=44, new_recursive_definition=3)
            and record['new_type_operators'] == 0 and audit['new_types'] == {}
            and record['type_witnesses'] == audit['type_witnesses'] == 0
            and record['inductive_relations'] == audit['inductive_relations'] == [previous.HEAD]
            and record['relation_witnesses'] == audit['relation_witnesses'] == 3
            and record['new_basic_definitions'] == audit['new_definitions'] == 48
            and record['new_constants'] == audit['new_constants'] == 48
            and record['preserved_axioms'] == 3 and record['preserved_rewrites'] == 34
            and record['snapshots'] == dict(LFP=[3, 2558, 34, 83, 2718], IRUN=[3, 2606, 34, 83, 2766])
            and len(record['generated_type_renamings']) == audit['renamings']
            and type(record['statements_changed']) is int and record['statements_changed'] == 0
            and record['command_inputs'] == 6653
            and all(type(report[k]) is type(value) and report[k] == value
                    for report in (record, audit) for k, value in retry.tactics.changes().items())
            and record['abbreviations'] == dict(
                snapshots=151, added=[], final_names=['nat_pin_set', 'source_promise_payload', 'string'],
                full_port_complete=False), 'incomplete row 715 component review')
    require((record['first'], record['last']) == (audit['first'], audit['last']) == (568, 715)
            and audit['result_sha256'] == RESULT715 and audit['audit_reproduced'] is True
            and all(audit[k] == v for k, v in previous.lineage(origins[:-1], previous.REV567).items())
            and audit['plan_sha256'] == previous.PLAN715 and audit['commands'] == 139
            and all(record[k] == audit[k] for k in ('result_sha256', 'audit_sha256',
                                                     'plan_sha256', 'runtime_log_sha256', 'commands'))
            and all(r[k] is False for r in (record, audit)
                    for k in ('full_port_complete', 'proof_acceptance')), 'row 715 replay mismatch')


def review_inputs(origins, audit):
    root, digest = origins[-1]
    folder = CLOUD / 'evidence' / root.name
    report = folder / 'component-review.json'
    replay = folder / 'checked-replay.json'
    record = json.loads(checked_bytes(report, REV715))
    require(json.loads(checked_bytes(replay, record['review_sha256'])) == audit,
            'checked replay changed')
    check_review(record, audit, origins)
    saved = json.loads(checked_bytes(root / 'knot-audit.json', audit['audit_sha256']))
    proofs = saved['auxiliary_witnesses']
    require(len(proofs) == 3 and record['relation_witness_sha256'] == {
        key: hashlib.sha256(bytes.fromhex(value)).hexdigest() for key, value in proofs.items()
    }, 'changed relation witnesses')
    argv = [sys.executable, '-B', '-u', 'verification/cloud/hol_knot_irun_retry.py', '--build', str(root)]
    for row, (path, pin) in zip(ROWS[:-1], origins[:-1], strict=True):
        argv.extend([f'--through{row}', str(path), pin])
    argv.extend(['--review-sha256', previous.REV567, '--last', '715', '--execute'])
    end = hol_irun_retry_exit.verify(argv)
    require(end['exit_code'] == end['wait_status'] == 0 and end['signal'] is None
            and end['result_sha256'] == digest, 'unverified row 715 process exit')
    files = ['driver-start.json', 'driver-exit.json', 'launch-tool-return.json', 'driver.log']
    # The monitored waitpid is authoritative if the original client disconnected.
    if (folder / 'terminal-tool-return.json').exists():
        files.append('terminal-tool-return.json')
    bindings = {report: REV715, replay: record['review_sha256'],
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
    checked_bytes(CLOUD / 'evidence' / root.name / 'component-review.json', REV715)
    plan, jobs, files, inputs, aliases, search, linked, loaded, units, log, prefix = (
        retry.prepare(root, 715, origins[:-1], previous.REV567))

    def restore(where, last):
        require(where == root and last == 715, 'different predecessor request')
        return (plan, jobs, files.copy(), inputs.copy(), aliases, search, linked, loaded, units, log, prefix)

    audit = retry.reconstruct(root, 715, restore, previous.lineage(origins[:-1], previous.REV567))
    require(root in search and build not in search and not any(
        p in Path(key).parents for key in inputs for p in (root, build)), 'mixed recipe paths')
    ext.bind(inputs, review_inputs(origins, audit))
    loaded = loaded + units
    require(result['baseline_units'] == linked and result['loaded_units'] == loaded
            and len(linked) == 428 and len(loaded) == 741 and len(set(linked + loaded)) == 1169
            and loaded[-2:] == [irun.AUDITOR, irun.TERMINAL], 'wrong row 715 registry')
    prior_log = Path(result['commands'][-1]['attempt']) / 'command.log'
    ext.bind(inputs, {path: pin, root / 'knot-audit.json': audit['audit_sha256'],
                      prior_log: audit['runtime_log_sha256']})
    staged = {k for k in files if k.endswith(('.cmo', '.cmi'))}
    require(staged == {u.lower() + suffix for u in loaded[:-len(units)]
                       for suffix in ('.cmi', '.cmo')}, 'unexpected inherited object inventory')
    nat.stage_objects(root, loaded, result['inputs'], files, inputs)
    return (pins.relocate(jobs, root, build), files, inputs, aliases, (search - {root}) | {build},
            linked, loaded, prior_log, prefix)


def schedule(build, earlier, units, opens):
    require(earlier[-4]['label'] == 'compile_' + irun.TERMINAL
            and earlier[-5]['label'] == 'compile_' + irun.AUDITOR
            and earlier[-1]['label'] == 'ocamlrun' and earlier[-1]['seconds'] == 2400,
            'unexpected row 715 schedule')
    require(units[-2:] == [decoder.AUDITOR, decoder.TERMINAL] and set(opens) == set(units[:-2]),
            'wrong decoder compile units')
    templates = [earlier[0], earlier[-4], None, earlier[-5], *earlier[-3:]]
    jobs = commands(build, templates, units, opens)
    for unit, job in zip(units, jobs[1:-3], strict=True):
        require(job['label'] == 'compile_' + unit and ('-pp' in job['command']) == (unit != decoder.TERMINAL),
                'wrong parser for ' + unit)
    return knot.batch_sources(build, jobs, units)


def prepare(build, last, origins, review_sha256):
    require(type(last) is int and 716 <= last <= 1001, 'wrong decoder range')
    lineage(origins, review_sha256)
    require(Path(__file__).resolve() == CLOUD / 'hol_knot_decoder.py'
            and all(Path(mod.__file__).resolve() == CLOUD / Path(mod.__file__).name
                    for mod in (decoder, irun, irun.sources, irun.audit, nat, previous, retry, retry.tactics, pins,
                                hol_irun_retry_exit, current, ext, knot)),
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
    files[ext.BOOT] += decoder.continuation(plan, units)
    jobs = schedule(build, jobs, units, opens)
    require(last != 1001 or len(jobs) == 284, 'unexpected command count')
    return plan, jobs, files, inputs, aliases, search, linked, loaded, units, prior_log, prefix


def _events(stream):
    """Keep all audit families, through the decoder terminal state."""
    prefixes = (ext.PROTOCOL + previous.lfp.pins.PROTOCOL + previous.lfp.post.PROTOCOL +
                previous.lfp.nat.PROTOCOL + previous.lfp.PROTOCOL + irun.PROTOCOL + decoder.PROTOCOL)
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
            elif phase in (['NAT'], ['LFP'], ['IRUN'], ['DECODER']):
                boundary = phase[0]
        elif boundary:
            require((boundary, line) in (('NAT', 'LFP_BEGIN'), ('LFP', 'IRUN_BEGIN'),
                                         ('IRUN', 'DECODER_BEGIN')),
                    'trailing or interrupted terminal snapshot')
            boundary = None
        if line.startswith(prefixes):
            yield line


def _read(previous_log, actual):
    """Match the entire prior stream including IRUN witness records."""
    current = _events(actual)
    snapshot = []
    boundaries = 0
    for line in _events(previous_log):
        require(not line.startswith(decoder.TAG) and next(current, None) == line,
                'predecessor observations changed')
        if line == 'IRUN_BEGIN':
            boundaries += 1
        if line.startswith('CLOUD_STAGE2_STATE_') and line.split('\t', 2)[1:2] == ['IRUN']:
            snapshot.append(line)
        elif snapshot:
            raise ValueError('trailing predecessor event')
    require(boundaries == 1 and snapshot and next(current, None) == 'DECODER_BEGIN',
            'missing decoder boundary')
    old = knot.final_state(snapshot, 'IRUN')
    del snapshot
    rows, final = [], []
    for line in current:
        if line.startswith('CLOUD_STAGE2_STATE_'):
            final.append(line)
        else:
            require(not final and line != 'DECODER_BEGIN', 'misplaced decoder event')
            rows.append(line.split('\t'))
    require(final, 'missing final decoder snapshot')
    return old, knot.final_state(final, 'DECODER'), rows


def audit_run(log, prior_log, linked, loaded, units, prefix, plan):
    require(prior_log is not None and loaded[-2:] == [irun.AUDITOR, irun.TERMINAL],
            'missing row 715 replay')
    irun.sources.source_bindings(log.parents[2], plan)
    with prior_log.open('rb') as before, log.open('rb') as after:
        require(prefix_digest(before) == prefix_digest(after) == prefix, 'changed HOL prefix')
        old, new, rows = _read(before, after)
    report = decoder.audit_records(old, new, plan, rows, linked + loaded, units)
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
    report.update(inductive_relations=[], relation_witnesses=0)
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
    require(args.build is not None and 716 <= args.last <= 1001, 'missing build or wrong decoder range')
    build = args.build.absolute()
    require(build == build.resolve() and build.exists() == args.check, 'wrong build directory')
    if args.check:
        report = reconstruct(build, args.last,
                             lambda p, n: prepare(p, n, origins, args.review_sha256), source)
        print(json.dumps(report, indent=2))
        return
    prepared = prepare(build, args.last, origins, args.review_sha256)
    plan, jobs, _, inputs, _, _, _, loaded, units, _, _ = prepared
    print(json.dumps(dict(first=716, last=args.last, prior_units=len(loaded), units=len(units),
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
