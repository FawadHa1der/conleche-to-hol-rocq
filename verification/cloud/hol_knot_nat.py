#!/usr/bin/env python3
"""Extend a reviewed Linux HOL replay through row 286 with rows 287–355.

With no origins, only inspect the frozen source catalogue and controls.
For a fully checked recipe, provide four --throughN DIRECTORY SHA256 pairs,
the --review-sha256 of the accepted row 286 review, and --build. --execute
uses a fresh directory. --check reconstructs from an existing run. Neither
mode issues proof acceptance. All previous initializers run again on execution.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

import check_hol_knot_replay as check
import hol_knot_extension as ext
import hol_knot_nat_segment as nat
import hol_knot_pins as pins
import hol_knot_post as previous
import hol_knot_post_pins as post
import hol_post_exit
from linux_job import sha
import replay_hol_knot as knot
from replay_hol_stage2 import CLOUD, checked_bytes, require
from replay_hol_stage3 import commands


# Only an independently accepted predecessor can supply these two digests.
RESULT286 = '393bc17bfa040b60ead8c8c66f15d27a26a32aeabd54d6f59d3fb0788c6e8997'
REV286 = 'f8637596fc496b45974422ce1f9b0b02519484aee84f5c1fd14484c96c0ee418'
ROWS = (110, 166, 197, 286)
EARLIER = (
    'a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9',
    '8e91b39bb52c303eba1396aed8ce5109a92756a958764db0f1b052b6206dea5d',
    'cb7287bd77aded3dd06820bf6d632b49c5901aa2b51948050818a8493d47ad42',
)
CHECKERS = {
    CLOUD / 'hol_knot_post.py': 'b375ea8ed45651c0f686663527a92924c980027e7ed809c7c331df9cdaf47884',
    CLOUD / 'hol_knot_nat_ops.py': 'd6c957dc93afd12bab46d5f0008066dee6530a4897269f6b75bbd1178b8a8805',
    CLOUD / 'hol_knot_nat_segment.py': '02bbd5cb49122f09ec54d79f9a4d62958cfad4c70eadd951a82ef0d880a8ba68',
    CLOUD / 'hol_nat_exit.py': 'd543b8693f6a1f64f29668ea92c8fcef95c63731b18b8205c1b7657b96297b6a',
}
PLAN286 = 'e70b3120a5ac59d07e43e1f77af69b52caf337cb52189ce0e30a571e892075e0'


def static_preview(last):
    """Select from catalogue dependencies only. No reading of native build trees."""
    require(type(last) is int and 287 <= last <= 355, 'wrong natural operation range')
    for mod in (previous, nat, nat.ops):
        src = Path(mod.__file__)
        require(sha(src) == CHECKERS[CLOUD / src.name], 'changed preview source ' + src.name)
    catalog = knot.sources
    rows = json.loads(checked_bytes(catalog.PLAN, catalog.PLAN_SHA256))['ordered_units']
    names = {r['unit'] for r in rows}
    needed = {u for row in rows[286:last] for u in row['dependency_units']}
    earlier = [r['unit'] for r in rows[:286]] + sorted(needed - names)
    earlier.extend([post.AUDITOR, post.TERMINAL])
    inputs = {}
    plan, files, units, opens = nat.extension(earlier, inputs, last)
    serialized = (json.dumps(plan, indent=2, sort_keys=True) + '\n').encode()
    return dict(first=287, last=last, sources=len(opens), units=len(units),
                exports=len(plan['expected_exact_exports']),
                declarations=len(plan['expected_exact_declaration_bindings']),
                plan_sha256=hashlib.sha256(serialized).hexdigest(),
                observer_sha256=hashlib.sha256(files[nat.AUDITOR.lower() + '.ml']).hexdigest(),
                continuation_sha256=hashlib.sha256(nat.continuation(units)).hexdigest(),
                preview_only=True, source_only=True, predecessor_checked=False,
                proof_acceptance=False, full_port_complete=False)


def lineage(origins, review_sha256):
    """Bind all four exact predecessor results before opening any build."""
    require(all(isinstance(h, str) and re.fullmatch('[a-f0-9]{64}', h)
                for h in (RESULT286, REV286)), 'row 286 result and independent review not pinned')
    require(review_sha256 == REV286 and tuple(h for _, h in origins) == EARLIER + (RESULT286,)
            and len({p for p, _ in origins}) == 4, 'wrong origins or row 286 review')
    return dict(previous.lineage(origins[:3]), knot286_result_sha256=RESULT286,
                knot286_review_sha256=REV286)


def check_review(record, audit, origins):
    """Check coverage against both the independent review and the rebuilt audit."""
    require(record['component_replay_accepted'] is True
            and record['previous_review_sha256'] == previous.REV197
            and record['mathematical_prefix_before'] == 538 and record['mathematical_prefix_after'] == 627
            and record['mathematical_sources_added'] == audit['sources'] == 89
            and record['registered_units_before'] == 643
            and record['registered_units_after'] == audit['registered_units'] == 734
            and record['closed_exports'] == audit['exports'] == 321
            and record['declarations'] == audit['declarations'] == 29
            and record['new_constants'] == audit['new_constants'] == 29
            and record['new_basic_definitions'] == audit['new_definitions'] == 29
            and record['type_witnesses'] == audit['type_witnesses'] == 0
            and record['new_type_operators'] == 0 and audit['new_types'] == {}
            and record['preserved_axioms'] == 3 and record['preserved_rewrites'] == 34
            and record['source_changes'] == 0 and record['abbreviations'] == dict(
                snapshots=92, added=[], final_names=['nat_pin_set','source_promise_payload','string'],
                full_port_complete=False), 'incomplete row 286 component review')
    require((audit['first'], audit['last']) == (198, 286)
            and audit['result_sha256'] == RESULT286 and audit['audit_reproduced'] is True
            and all(audit[k] == v for k, v in previous.lineage(origins[:3]).items())
            and audit['plan_sha256'] == PLAN286 and audit['commands'] == 83
            and all(record[k] == audit[k] for k in ('result_sha256', 'audit_sha256',
                                                     'plan_sha256', 'runtime_log_sha256', 'commands'))
            and all(r[k] is False for r in (record, audit)
                    for k in ('full_port_complete', 'proof_acceptance')), 'row 286 replay mismatch')


def review_inputs(origins, audit):
    root, digest = origins[-1]
    folder = CLOUD / 'evidence' / root.name
    report = folder / 'component-review.json'
    replay = folder / 'checked-replay.json'
    record = json.loads(checked_bytes(report, REV286))
    require(json.loads(checked_bytes(replay, record['review_sha256'])) == audit,
            'checked replay changed')
    check_review(record, audit, origins)
    argv = [sys.executable, '-B', '-u', 'verification/cloud/hol_knot_post.py', '--build', str(root)]
    for row, (path, pin) in zip(ROWS[:-1], origins[:-1], strict=True):
        argv.extend([f'--through{row}', str(path), pin])
    argv.extend(['--review-sha256', previous.REV197, '--last', '286', '--execute'])
    end = hol_post_exit.verify(argv)
    require(end['exit_code'] == end['wait_status'] == 0 and end['signal'] is None
            and end['result_sha256'] == digest, 'unverified row 286 process exit')
    files = ['driver-start.json', 'driver-exit.json', 'launch-tool-return.json', 'driver.log']
    # The monitored waitpid is authoritative if the original client disconnected.
    if (folder / 'terminal-tool-return.json').exists():
        files.append('terminal-tool-return.json')
    bindings = {report: REV286, replay: record['review_sha256'],
                **{folder / name: sha(folder / name) for name in files}}
    require(all(p.resolve(strict=True) == p for p in bindings), 'aliased predecessor evidence')
    return bindings


def stage_objects(root, loaded, recorded, files, inputs):
    """Check each inherited pair and stage exactly the new objects from row 286."""
    for name in [ext.BOOT] + [u.lower() + suffix for u in loaded for suffix in ('.cmi', '.cmo')]:
        path = root / name
        require(not path.is_symlink(), 'aliased predecessor input')
        expected = recorded[str(path)]
        data = checked_bytes(path, expected)
        if name in files:
            require(files[name] == data, 'predecessor staging mismatch ' + name)
        else:
            require(name != ext.BOOT and str(path) not in inputs, 'unexpected predecessor file')
            files[name] = data
            inputs[str(path)] = expected


def reviewed_recipe(build, origins, review_sha256):
    """Reconstruct the full chain once, reusing only authenticated staged inputs."""
    lineage(origins, review_sha256)
    root, pin = origins[-1]
    path = root / 'knot-result.json'
    require(all(p.resolve(strict=True) == p and p != build for p, _ in origins)
            and root.parent == build.parent and not path.is_symlink(), 'unexpected predecessor path')
    result = json.loads(checked_bytes(path, pin))
    checked_bytes(CLOUD / 'evidence' / root.name / 'component-review.json', REV286)
    plan, jobs, files, inputs, aliases, search, linked, loaded, units, log, prefix = (
        previous.prepare(root, 286, origins[:3]))

    def restore(where, last):
        require(where == root and last == 286, 'different predecessor request')
        return (plan, jobs, files.copy(), inputs.copy(), aliases, search, linked, loaded, units, log, prefix)

    audit = check.reconstruct(root, 198, 286, restore, post.audit_run, previous.lineage(origins[:3]))
    require(root in search and build not in search and not any(
        p in Path(key).parents for key in inputs for p in (root, build)), 'mixed recipe paths')
    ext.bind(inputs, review_inputs(origins, audit))
    loaded = loaded + units
    require(result['baseline_units'] == linked and result['loaded_units'] == loaded
            and len(linked) == 428 and len(loaded) == 306 and len(set(linked + loaded)) == 734
            and loaded[-2:] == [post.AUDITOR, post.TERMINAL], 'wrong row 286 registry')
    prior_log = Path(result['commands'][-1]['attempt']) / 'command.log'
    ext.bind(inputs, {path: pin, root / 'knot-audit.json': audit['audit_sha256'],
                      prior_log: audit['runtime_log_sha256']})
    staged = {k for k in files if k.endswith(('.cmo', '.cmi'))}
    require(staged == {u.lower() + suffix for u in loaded[:-len(units)]
                       for suffix in ('.cmi', '.cmo')}, 'unexpected inherited object inventory')
    stage_objects(root, loaded, result['inputs'], files, inputs)
    return (pins.relocate(jobs, root, build), files, inputs, aliases, (search - {root}) | {build},
            linked, loaded, prior_log, prefix)


def schedule(build, earlier, units, opens):
    require(earlier[-4]['label'] == 'compile_' + post.TERMINAL
            and earlier[-5]['label'] == 'compile_' + post.AUDITOR
            and earlier[-1]['label'] == 'ocamlrun' and earlier[-1]['seconds'] == 2400,
            'unexpected row 286 schedule')
    require(units[-2:] == [nat.AUDITOR, nat.TERMINAL] and set(opens) == set(units[:-2]),
            'wrong NAT compile units')
    templates = [earlier[0], earlier[-4], None, earlier[-5], *earlier[-3:]]
    jobs = commands(build, templates, units, opens)
    for unit, job in zip(units, jobs[1:-3], strict=True):
        require(job['label'] == 'compile_' + unit and ('-pp' in job['command']) == (unit != nat.TERMINAL),
                'wrong parser for ' + unit)
    return knot.batch_sources(build, jobs, units)


def prepare(build, last, origins, review_sha256):
    require(type(last) is int and 287 <= last <= 355, 'wrong NAT range')
    lineage(origins, review_sha256)
    require(Path(__file__).resolve() == CLOUD / 'hol_knot_nat.py'
            and all(Path(mod.__file__).resolve() == CLOUD / Path(mod.__file__).name
                    for mod in (nat, nat.ops, previous, pins, post, hol_post_exit, check, ext, knot)),
            'expected installed replay modules')
    controls = {}
    ext.bind(controls, CHECKERS)
    ext.bind(controls, {Path(__file__).resolve(): sha(__file__)})
    jobs, files, inputs, aliases, search, linked, loaded, prior_log, prefix = (
        reviewed_recipe(build, origins, review_sha256))
    ext.bind(inputs, controls)
    plan, extra, units, opens = nat.extension(linked + loaded, inputs, last)
    require(not files.keys() & extra.keys(), 'duplicate staged files')
    files.update(extra)
    files[ext.BOOT] += nat.continuation(units)
    jobs = schedule(build, jobs, units, opens)
    return plan, jobs, files, inputs, aliases, search, linked, loaded, units, prior_log, prefix


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--build', type=Path)
    parser.add_argument('--last', type=int, default=355)
    for row in ROWS:
        parser.add_argument(f'--through{row}', nargs=2, metavar=('BUILD', 'SHA256'))
    parser.add_argument('--review-sha256', help='reviewed row 286 component-review.json digest')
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
    require(args.build is not None and 287 <= args.last <= 355, 'missing build or wrong NAT range')
    build = args.build.absolute()
    require(build == build.resolve() and build.exists() == args.check, 'wrong build directory')
    if args.check:
        report = check.reconstruct(build, 287, args.last,
                                   lambda p, n: prepare(p, n, origins, args.review_sha256),
                                   nat.audit_run, source)
        print(json.dumps(report, indent=2))
        return
    prepared = prepare(build, args.last, origins, args.review_sha256)
    plan, jobs, _, inputs, _, _, _, loaded, units, _, _ = prepared
    print(json.dumps(dict(first=287, last=args.last, prior_units=len(loaded), units=len(units),
                          sources=len(plan['ordered_sources']), commands=len(jobs), inputs=len(inputs),
                          exports=len(plan['expected_exact_exports']),
                          declarations=len(plan['expected_exact_declaration_bindings']),
                          preview_only=not args.execute, source_only=False, predecessor_checked=True,
                          proof_acceptance=False, full_port_complete=False)), flush=True)
    if args.execute:
        knot.execute(build, prepared, nat.audit_run, source)


if __name__ == '__main__':
    main()
