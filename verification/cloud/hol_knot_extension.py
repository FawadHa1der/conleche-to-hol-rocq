#!/usr/bin/env python3
"""Plan rows 111–166 after the knot replay and verify the finite-set boundary.

A preview uses only the planned registry. It never creates evidence or runs
HOL. A replay requires the reviewed predecessor's exact result and objects.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys

import check_hol_knot_replay as predecessor
from check_hol_stage3_delta import source_bindings
import hol_core_spine_tactics
import hol_core_loop_tactics
import hol_ordered_comparison_tactics
import hol_walk_field_tactics
import hol_equality_knot_tactics
import hol_cache_tactics
import hol_comparison_tactics
import hol_core_option_tactics
import hol_irrelevance_tactics
import hol_projection_tactics
import hol_fabrication_tactics
import hol_major_tactics
import hol_iota_tactics
import hol_whnf_tactics
import hol_whnf_memo_tactic
import hol_restore
import hol_knot_multi_types as multi_types
import hol_knot_open_site as open_site
import hol_knot_wildcards as wildcards
import hol_set_audit as sets
from linux_job import sha
import replay_hol_knot as knot
from replay_hol_stage2 import CLOUD, checked_bytes, require
import replay_hol_stage2 as s2
import replay_hol_stage3 as s3

CACHE = CLOUD / 'hol_knot_cache_arithmetic.ml'
PINS = {
    Path(multi_types.__file__).resolve(): 'd1d301fe68133b031a5d312072d5728108dca04e9ce73909769d652b058162f0',
    Path(open_site.__file__).resolve(): 'b401a42ec6831831327c2d13b683951fdc6ffa97ccc7c9d3e5d587ff09870623',
    Path(hol_walk_field_tactics.__file__).resolve(): '5d5db4e4923ad92209fd4b0a8329a1190e26f64dfea8c123d317b4a7a460e29a',
    Path(hol_equality_knot_tactics.__file__).resolve(): '5796a85b562ef13cf7b9534fe5c5dedad2fc011a259ae4a1b55e188b2baa53a3',
    Path(hol_ordered_comparison_tactics.__file__).resolve(): '412049212301a6cdb8f850979d0cc5e77a25ca5f055d62aae8bfe3b1b2f37ff1',
    Path(hol_core_loop_tactics.__file__).resolve(): '590a5cf2eafc56f53c34381340351a01b291c44bcb2a0472e67009ed10714293',
    Path(hol_core_spine_tactics.__file__).resolve(): '9d88b929a163fda2a78287da7bef8fbcb2975ea73b1639b9d68548915a1d3dd0',
    Path(hol_iota_tactics.__file__).resolve(): '9622b7339dfeea73a558fc6ccf11e08c98b2cf1eddf31152c6f2a95d5ab0f243',
    Path(hol_major_tactics.__file__).resolve(): 'c3b40e8780277a7230857ce40d7576e941e377b30b5bdaa40b9d38ef7f8a0b90',
    Path(hol_core_option_tactics.__file__).resolve(): '195e46b23610cf8abe4fe710a058103ec26bbe11c5d8251dd71a928ffd759763',
    Path(hol_comparison_tactics.__file__).resolve(): '0d5473782b0c91945194469b61dc4d3f3cf421d4b4495f819d0f143e4d0218a7',
    Path(hol_irrelevance_tactics.__file__).resolve(): 'b68e913dfa3071bca7a959b5a90f4be9ca31da7f58bb0ec1c667ecb54dfdeee6',
    Path(hol_projection_tactics.__file__).resolve(): 'c942bf0626fbbdff0ec8e1f5ecb0fe849d662bda23907547994d7bedff8db773',
    Path(hol_fabrication_tactics.__file__).resolve(): '980094dd8168033314a9fd761a96c340efb4fea33ba9f6600c00917f593af8e9',
    Path(hol_whnf_memo_tactic.__file__).resolve(): '916214ac2df254d750375ad5f13da7441d7d9e9d2c18c5720b566c17ee81a225',
    Path(hol_whnf_tactics.__file__).resolve(): 'b15d9ce9d0d62890afade0d8be28ec019cf3dbd5d69d3ebaf9c736b9a496d92f',
    Path(hol_cache_tactics.__file__).resolve(): 'b9e7ee57e0a410899f3cefaee3b6e3cdfcab81e2fbe3e8fb15dcc4487a8f3eab',
    Path(wildcards.__file__).resolve(): '5ba48f470060fa018fb8e52645f1363bcce9df0b67774f0fad4c26cb80c61a46',
    CACHE: '89aff9c0485819460c9b9ea2181af4afb3bf85f0bb129233e47137d4939b6efd',
    CLOUD / 'hol_set_sources.py': '2b350d6cde3ee1259211c4cbe76dcda88aac4f2d1e42d8fc1a5e13a1069fbf09',
    CLOUD / 'hol_set_audit.py': '9ac4bbc831032ea22e501469f2accd18f7c0549ff93ce638a3317d3fd7855318',
    sets.TEMPLATE: '15982cc63c92c42d490e5a09d5f7aa420cfee7334cf3ee51d6df9d06558173b3',
    CLOUD / 'check_hol_knot_replay.py': '826a2a003bc79b0d38786435f2ea8f88cfc01ddde5e514cf597ffaefa189e733',
    CLOUD / 'check_hol_stage3_delta.py': '6dd3f186ad88e25398ebf28d4cad9022a7e49c6514720c19e64c097d73ad8e5e',
}
SUPPORT = ['Hol_set_before', 'Hol_knot_sets', 'Hol_set_audit', 'Hol_knot_cache_arithmetic']
AUDITOR = 'Native_next_export_audit'
TERMINAL = 'Native_next_end'
BOOT = s2.BOOTSTRAP.lower() + '.ml'
PROTOCOL = ('CLOUD_', '[NATIVE ', 'STAGE2_', '[DYNAMIC RESTORE STAGE2 ',
            'STAGE3_', 'KNOT_', 'HSET_', 'NEXT_')


def bind(inputs, pins):
    for name, digest in pins.items():
        require(inputs.setdefault(str(name), digest) == digest and sha(name) == digest,
                'conflicting or changed input ' + str(name))


# Keep the reviewed 65–110 selector and historical providers byte-exact.
# The core lacks MEM_REVERSE. Derive reversal of ALL in the original proof.
# Each edit is (staged tactic, archived tactic), as in SOURCE_EDITS.
STAGED_TACTICS = {
    **hol_cache_tactics.TACTICS,
    **hol_whnf_tactics.TACTICS,
    **hol_whnf_memo_tactic.TACTICS,
    **hol_comparison_tactics.TACTICS,
    **hol_core_option_tactics.TACTICS,
    **hol_core_spine_tactics.TACTICS,
    **hol_core_loop_tactics.TACTICS,
    **hol_ordered_comparison_tactics.TACTICS,
    **hol_walk_field_tactics.TACTICS,
    **hol_equality_knot_tactics.TACTICS,
    **hol_irrelevance_tactics.TACTICS,
    **hol_projection_tactics.TACTICS,
    **hol_fabrication_tactics.TACTICS,
    **hol_major_tactics.TACTICS,
    **hol_iota_tactics.TACTICS,
}


def stage_source(row):
    name, src = row['unit'], row['source']
    original = checked_bytes(knot.sources.local(src['path']), src['sha256'])
    if name not in STAGED_TACTICS:
        return original
    digest, edits = STAGED_TACTICS[name]
    require(src['sha256'] == src['historical_sha256'] and edits, 'wrong historical source ' + name)
    staged = original
    for revised, old in edits:
        require(old and revised and old != revised and staged.count(old) == 1,
                'unexpected historical tactic ' + name)
        staged = staged.replace(old, revised)
    restored = staged
    for revised, old in reversed(edits):
        require(restored.count(revised) == 1, 'ambiguous tactic inverse ' + name)
        restored = restored.replace(revised, old)
    require(restored == original and hashlib.sha256(staged).hexdigest() == digest,
            'wrong staged source ' + name)
    for pattern in (knot.sources.QUOTED, knot.sources.DATATYPE):
        require(pattern.findall(staged.decode()) == pattern.findall(original.decode()),
                'tactic changed a quoted statement ' + name)
    src['staged_sha256'] = digest
    return staged


def extension(prior, inputs, last):
    require(111 <= last <= 166 and knot.ARITH_UNIT in prior and prior[-1] == knot.TERMINAL,
            'outside the reviewed extension or missing preceding knot')
    bind(inputs, PINS)
    bind(inputs, {Path(__file__).resolve(): sha(__file__)})
    extra = {}
    set_plan, support = sets.units_for_replay(extra)
    bind(inputs, extra)
    support[SUPPORT[-1].lower()] = checked_bytes(CACHE, PINS[CACHE])
    require(list(support) == [u.lower() for u in SUPPORT], 'changed support units')
    files = {name + '.ml': data for name, data in support.items()}
    plan = knot.sources.select(111, last, prior, inputs)
    source_bindings(CLOUD.parents[1] / 'hol-light', plan)
    plan['finite_sets'] = set_plan
    units = SUPPORT.copy()
    # All four units use the isolated trial's Camlp5 syntax. In particular
    # the set auditor references uppercase HOL theorem bindings.
    opens = {unit: [] for unit in SUPPORT}
    for row in plan['ordered_sources']:
        name = row['unit']
        units.append(name)
        files[name.lower() + '.ml'] = stage_source(row)
        visibility = plan['interface_plan']['source_visibility_candidates'][name]
        opens[name] = list(visibility['candidate_additional_opens'])
        if row['order'] == 111:
            opens[name].extend([SUPPORT[1], SUPPORT[3]])
        if row['order'] in (121, 124):
            opens[name].append(knot.ARITH_UNIT)
    units.extend([AUDITOR, TERMINAL])
    require(len(set(prior + units)) == len(prior + units), 'duplicate extension unit')
    # Check original bindings before staging. The observer reparses exactly the staged terms.
    wildcards.stage(plan, files)
    files[AUDITOR.lower() + '.ml'] = multi_types.render(plan)
    files[TERMINAL.lower() + '.ml'] = b'let () = print_endline "NEXT_END"\n'
    return plan, files, units, opens


def continuation(units):
    control = s3.CONTINUE.replace('STAGE3_', 'NEXT_').replace('stage 3', 'next')
    require(control.count('emit_state "TERMINAL"') == control.count('    units in') == 1,
            'unexpected continuation template')
    control = control.replace('emit_state "TERMINAL"', 'emit_state "NEXT"')
    control = control.replace('    units in', '    if name = "Hol_knot_cache_arithmetic" '
                              'then emit_state "AFTER_SETS";\n    units in')
    return control.replace('@@LOADS@@', ';'.join(map(json.dumps, units))).encode()


def prepare(build, last=166, reviewed=None):
    base = hol_restore.prepare(build)
    (_, _, files, inputs, aliases, search, linked, loaded, earlier,
     _, prefix) = knot.stage(build, 110, base)
    loaded = loaded + earlier
    prior_log = None
    if reviewed is not None:
        root, digest = reviewed
        result_path = root / 'knot-result.json'
        previous = json.loads(checked_bytes(result_path, digest))
        checked = predecessor.check(root)
        require(checked['result_sha256'] == digest and checked['audit_reproduced']
                and previous['baseline_units'] == linked and previous['loaded_units'] == loaded,
                'mismatched predecessor')
        prior_log = Path(previous['commands'][-1]['attempt']) / 'command.log'
        bind(inputs, {result_path: digest, prior_log: checked['runtime_log_sha256'],
                      root / 'knot-audit.json': checked['audit_sha256']})
        require(files[BOOT] == checked_bytes(root / BOOT, previous['inputs'][str(root / BOOT)]),
                'different predecessor bootstrap')
        for unit in earlier:
            for ext in ('.cmi', '.cmo'):
                path = root / (unit.lower() + ext)
                inputs[str(path)] = previous['inputs'][str(path)]
                files[path.name] = checked_bytes(path, inputs[str(path)])
    plan, extra, units, opens = extension(linked + loaded, inputs, last)
    require(not files.keys() & extra.keys(), 'duplicate staged files')
    files.update(extra)
    files[BOOT] += continuation(units)
    jobs = s3.commands(build, base[0], units, opens)
    for unit, job in zip(units, jobs[1:-3], strict=True):
        require(job['label'] == 'compile_' + unit and
                ('-pp' in job['command']) == (unit != TERMINAL),
                'wrong HOL compiler syntax for ' + unit)
    require(len(jobs) == len(units) + 4 and jobs[-1]['label'] == 'ocamlrun'
            and jobs[-1]['seconds'] == 1200, 'changed command schedule')
    jobs[-1] = {**jobs[-1], 'seconds': 2400}
    jobs = knot.batch_sources(build, jobs, units)
    return plan, jobs, files, inputs, aliases, search, linked, loaded, units, prior_log, prefix


def phase(lines, name):
    indices = [i for i, row in enumerate(lines) if row.startswith('CLOUD_STAGE2_STATE_')]
    require(indices and indices == list(range(indices[0], indices[-1] + 1)), 'missing or split snapshot')
    return (lines[:indices[0]], knot.final_state(lines[indices[0]:indices[-1]+1], name),
            lines[indices[-1]+1:])


def audit_support(records, prior, before, after, plan):
    """Join the set monitor's two registries to the surrounding bootstrap states."""
    rows = [line for line in records if not line.startswith('HSET_')]
    expected = []
    for i, unit in enumerate(SUPPORT):
        expected += ['NEXT_LOADING\t' + unit,
                     'NEXT_UNITS\t' + unit + '\t' + '\t'.join(sorted(prior + SUPPORT[:i+1]))]
    require(rows == expected and records[:5] == expected[:5] and records[-3:] == expected[-3:],
            'wrong support registry or misplaced set audit')
    old, new, report = sets.audit(records[5:-3], plan)
    require(old == before and new == after, 'set monitor and bootstrap disagree')
    return report


def audit_run(log, prior_log, linked, loaded, units, prefix, plan):
    require(prior_log is not None and units[:4] == SUPPORT, 'missing replay predecessor')
    with prior_log.open('rb') as previous, log.open('rb') as actual:
        require(s2.prefix_digest(previous) == s2.prefix_digest(actual) == prefix,
                'changed Linux HOL prefix')
        prior = previous.read().decode()
        text = actual.read().decode()
    require(text.endswith('\n') and not any(s in text for s in
            ('\r', '\x00', 'Fatal error:', 'Exception:', 'Error in included file')),
            'incomplete or failed replay')

    def observe(buf):
        return [s for s in buf.splitlines() if s.startswith(PROTOCOL)]

    replay, suffix = text.split('\nNEXT_BEGIN\n')
    require(observe(replay) == observe(prior), 'predecessor trace changed')
    _, knot_trace = ('\n' + replay).split('\nKNOT_BEGIN\n')
    _, before, tail = phase(knot_trace.splitlines(), 'KNOT')
    require(not tail, 'trailing predecessor events')
    head, body = suffix.split('\nNEXT_LOADING\t' + units[4] + '\n')
    events, after, tail = phase(head.splitlines(), 'AFTER_SETS')
    require(not tail, 'trailing support events')
    support = audit_support(observe('\n'.join(events)), linked + loaded, before, after, plan['finite_sets'])
    lines, final, tail = phase(body.splitlines(), 'NEXT')
    require(not tail, 'trailing knot events')
    records = [['NEXT_LOADING', units[4]]] + [
        row.split('\t') for row in observe('\n'.join(lines))]
    records, site = open_site.verify(records, final, plan)
    records, maps = multi_types.verify(records, final, plan)
    report = knot.audit_records(after, final, plan, records, linked + loaded + SUPPORT,
                                units[4:], AUDITOR, TERMINAL, 'NEXT_')
    if site is not None:
        report['open_site'] = site
    if maps:
        report['multi_types'] = maps
    report['finite_sets'] = support
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, required=True)
    parser.add_argument('--last', type=int, default=166)
    parser.add_argument('--predecessor', type=Path, help='reviewed row 110 build')
    parser.add_argument('--result-sha256', help='reviewed row 110 result digest')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--execute', action='store_true')
    mode.add_argument('--check', action='store_true', help='reconstruct a completed run')
    args = parser.parse_args()
    sys.setrecursionlimit(10000)
    build = args.build.absolute()
    require(build == build.resolve() and build.exists() == args.check,
            'choose a new unaliased build for execution or an existing one for review')
    require(bool(args.predecessor) == bool(args.result_sha256), 'supply both predecessor arguments')
    reviewed = None
    if args.predecessor:
        reviewed = args.predecessor.resolve(strict=True), args.result_sha256
    if args.check or args.execute:
        require(reviewed is not None, 'execution and review require the exact row 110 result')
    origin = {'knot110_result_sha256': args.result_sha256}
    if args.check:
        def restore(path, last):
            return prepare(path, last, reviewed)

        summary = predecessor.reconstruct(build, 111, args.last, restore, audit_run, origin)
        print(json.dumps(summary, indent=2))
        return

    prepared = prepare(build, args.last, reviewed)
    plan, jobs, _, inputs, _, _, _, _, units, _, _ = prepared
    print(json.dumps(dict(source_rows=len(plan['ordered_sources']),
                          exports=len(plan['expected_exact_exports']),
                          declarations=len(plan['expected_exact_declaration_bindings']),
                          types=len(plan['expected_type_bindings']),
                          witnesses=len(plan['expected_type_witnesses']),
                          set_constants=len(plan['finite_sets']['expected_new_constants']),
                          inputs=len(inputs), commands=len(jobs), units=len(units),
                          preview_only=not args.execute, predecessor_checked=bool(reviewed),
                          proof_acceptance=False, full_port_complete=False)), flush=True)
    if args.execute:
        knot.execute(build, prepared, audit_run, origin)


if __name__ == '__main__':
    main()
