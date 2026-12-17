#!/usr/bin/env python3
"""Replay a contiguous segment after the independently reviewed row 197.

Supply all three --throughN BUILD SHA256 pairs and the row 197 component
review digest for execution or reconstruction. Without origins there is
only a source and command preview. Every earlier initializer runs again.
"""
import argparse
import json
from pathlib import Path
import sys

import check_hol_knot_replay as check
import hol_knot_after as previous
import hol_knot_extension as ext
import hol_knot_pins as pins
import hol_knot_post_pins as post
import hol_pins_exit
from linux_job import sha
import replay_hol_knot as knot
from replay_hol_stage2 import CLOUD, checked_bytes, require
from replay_hol_stage3 import commands

REV166 = 'ace94d03b6b4fd32c3932f9b538289f614dc80abaaa5d2aa64fb4ae89fbe193c'
REV197 = '7c644ac3342e18ccfbce4bb5ef418ab5fb51cedafc31dfb98e8edba5ddb67452'
CHECKERS = {
    CLOUD / 'hol_knot_pins.py': '1cbfaf906567c0d0c1464f997ae89c0628abe4e90358c68557e7aa15beee4625',
    CLOUD / 'hol_post_exit.py': '6f63596c4792dc4b442052afabea42465438fc8f8258e2be908ff731bfd3e830',
    CLOUD / 'hol_knot_post_pins.py': 'e4657aec7988b5c63fbceb318f616b285f9fe0cd6ab8dca04f3c0c8776dcf4cb',
}


def lineage(origins):
    require(len(origins) in (2, 3), 'missing reviewed replay')
    source = {f'knot{n}_result_sha256': h for n, (_, h) in zip((110, 166, 197), origins)}
    source['knot166_review_sha256'] = REV166
    if len(origins) == 3:
        source['knot197_review_sha256'] = REV197
    return source


def review_inputs(origins, audit):
    """Bind the actual predecessor process, replay, and separate review."""
    (first, h110), (middle, h166), (root, h197) = origins
    folder = CLOUD / 'evidence' / root.name
    report = folder / 'component-review.json'
    replay = folder / 'checked-replay.json'
    record = json.loads(checked_bytes(report, REV197))
    require(record['previous_review_sha256'] == REV166 and record['component_replay_accepted'] is True
            and record['mathematical_prefix_before'] == 507 and record['mathematical_prefix_after'] == 538
            and record['mathematical_sources_added'] == audit['sources'] == 31
            and record['registered_units_before'] == 610 and record['registered_units_after'] ==
            audit['registered_units'] == 643 and record['closed_exports'] == audit['exports'] == 155
            and record['declarations'] == audit['declarations'] == 60 and record['source_changes'] == 0
            and record['preserved_axioms'] == 3 and record['preserved_rewrites'] == 34
            and record['abbreviations']['snapshots'] == 34
            and record['abbreviations']['added'] == ['nat_pin_set'], 'incomplete row 197 review')
    require(json.loads(checked_bytes(replay, record['review_sha256'])) == audit
            and audit['result_sha256'] == h197 and audit['audit_reproduced'] is True
            and all(audit[k] == v for k, v in lineage(origins[:2]).items())
            and all(record[k] == audit[k] for k in ('result_sha256', 'audit_sha256',
                                                    'plan_sha256', 'runtime_log_sha256'))
            and all(r[k] is False for r in (record, audit) for k in ('full_port_complete', 'proof_acceptance')),
            'predecessor audit mismatch')
    argv = [sys.executable, '-B', '-u', 'verification/cloud/hol_knot_pins.py', '--build', str(root),
            '--through110', str(first), h110, '--through166', str(middle), h166,
            '--review-sha256', REV166, '--last', '197', '--execute']
    end = hol_pins_exit.verify(argv)
    require(end['exit_code'] == end['wait_status'] == 0 and end['signal'] is None
            and end['result_sha256'] == h197, 'unverified row 197 exit')
    return {report: REV197, replay: record['review_sha256'],
            **{folder / name: sha(folder / name) for name in (
                'driver-start.json', 'driver-exit.json', 'launch-tool-return.json',
                'terminal-tool-return.json', 'driver.log')}}


def verified_objects(root, digest, audit, linked, loaded, files, inputs):
    """Copy only matched pairs from the reconstructed, reviewed registry."""
    path = root / 'knot-result.json'
    result = json.loads(checked_bytes(path, digest))
    require((audit['first'], audit['last']) == (167, 197) and audit['result_sha256'] == digest
            and audit['audit_reproduced'] is True and result['baseline_units'] == linked
            and result['loaded_units'] == loaded and len(loaded) == 215 and len(linked) == 428
            and len(set(linked + loaded)) == 643, 'unexpected predecessor registry')
    log = Path(result['commands'][-1]['attempt']) / 'command.log'
    ext.bind(inputs, {path: digest, log: audit['runtime_log_sha256'],
                      root / 'knot-audit.json': audit['audit_sha256']})
    for name in [ext.BOOT] + [u.lower() + suffix for u in loaded for suffix in ('.cmi', '.cmo')]:
        src = root / name
        require(not src.is_symlink(), 'aliased predecessor input')
        expected = result['inputs'][str(src)]
        data = checked_bytes(src, expected)
        if name in files:
            require(data == files[name], 'predecessor copy mismatch ' + name)
        else:
            require(name != ext.BOOT and str(src) not in inputs, 'unexpected staging map')
            files[name] = data
            inputs[str(src)] = expected
    return log


def reviewed_recipe(build, origins):
    """Rebuild all preceding requests once and isolate their mutable maps."""
    root, digest = origins[-1]
    checked_bytes(root / 'knot-result.json', digest)
    recipe = pins.prepare(root, 197, origins[:2], REV166)
    plan, jobs, files, inputs, aliases, search, linked, loaded, units, log, prefix = recipe

    def restore(path, last):
        require(path == root and last == 197, 'different predecessor request')
        return (plan, jobs, files.copy(), inputs.copy(), aliases, search, linked, loaded, units, log, prefix)

    audit = check.reconstruct(root, 167, 197, restore, pins.audit_run, lineage(origins[:2]))
    require(root in search and build not in search and not any(
        p in Path(key).parents for key in inputs for p in (root, build)), 'mixed recipe paths')
    ext.bind(inputs, review_inputs(origins, audit))
    loaded = loaded + units
    prior_log = verified_objects(root, digest, audit, linked, loaded, files, inputs)
    return (pins.relocate(jobs, root, build), files, inputs, aliases, (search - {root}) | {build},
            linked, loaded, prior_log, prefix)


def schedule(build, earlier, units, opens):
    require(earlier[-4]['label'] == 'compile_' + previous.TERMINAL
            and earlier[-5]['label'] == 'compile_' + previous.AUDITOR
            and earlier[-1]['label'] == 'ocamlrun' and earlier[-1]['seconds'] == 2400,
            'unexpected preceding command schedule')
    require(units[-2:] == [post.AUDITOR, post.TERMINAL] and set(opens) == set(units[:-2]),
            'wrong post-pin compile units')
    templates = [earlier[0], earlier[-4], None, earlier[-5], *earlier[-3:]]
    jobs = commands(build, templates, units, opens)
    for unit, job in zip(units, jobs[1:-3], strict=True):
        require(job['label'] == 'compile_' + unit and ('-pp' in job['command']) == (unit != post.TERMINAL),
                'wrong HOL syntax for ' + unit)
    return knot.batch_sources(build, jobs, units)


def prepare(build, last=286, origins=()):
    require(198 <= last <= 567 and len(origins) in (0, 3), 'wrong replay range or origins')
    if origins:
        jobs, files, inputs, aliases, search, linked, loaded, prior_log, prefix = reviewed_recipe(build, origins)
    else:
        (_, jobs, files, inputs, aliases, search, linked, loaded, prior, prior_log, prefix) = pins.prepare(build, 197)
        loaded = loaded + prior
    ext.bind(inputs, CHECKERS)
    ext.bind(inputs, {Path(__file__).resolve(): sha(__file__)})
    plan, extra, units, opens = post.extension(linked + loaded, inputs, last)
    require(not files.keys() & extra.keys(), 'duplicate staged files')
    files.update(extra)
    files[ext.BOOT] += post.continuation(units)
    jobs = schedule(build, jobs, units, opens)
    return plan, jobs, files, inputs, aliases, search, linked, loaded, units, prior_log, prefix


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--build', type=Path, required=True)
    parser.add_argument('--last', type=int, default=286)
    for n in (110, 166, 197):
        parser.add_argument(f'--through{n}', nargs=2, metavar=('BUILD', 'SHA256'))
    parser.add_argument('--review-sha256', help='reviewed row 197 component-review.json SHA-256')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--execute', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    sys.setrecursionlimit(10000)
    build = args.build.absolute()
    require(build == build.resolve() and build.exists() == args.check, 'wrong build directory')
    origins = [(Path(pair[0]).resolve(strict=True), pair[1])
               for pair in (args.through110, args.through166, args.through197) if pair]
    require((len(origins) == 3 and args.review_sha256 == REV197)
            or (not origins and not args.execute and not args.check and args.review_sha256 is None),
            'three predecessor results and the row 197 review required')
    if args.check:
        report = check.reconstruct(build, 198, args.last, lambda p, n: prepare(p, n, origins),
                                   post.audit_run, lineage(origins))
        print(json.dumps(report, indent=2))
        return
    prepared = prepare(build, args.last, origins)
    plan, jobs, _, inputs, _, _, _, loaded, units, _, _ = prepared
    print(json.dumps(dict(first=198, last=args.last, prior_units=len(loaded), units=len(units),
                          sources=len(plan['ordered_sources']), commands=len(jobs), inputs=len(inputs),
                          exports=len(plan['expected_exact_exports']),
                          declarations=len(plan['expected_exact_declaration_bindings']),
                          preview_only=not args.execute, predecessor_checked=bool(origins),
                          proof_acceptance=False, full_port_complete=False)), flush=True)
    if args.execute:
        knot.execute(build, prepared, post.audit_run, lineage(origins))


if __name__ == '__main__':
    main()
