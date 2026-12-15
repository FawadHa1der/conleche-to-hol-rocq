#!/usr/bin/env python3
"""Isolate the row 98 leaves, row 106 spine trace or common fuel proofs.

The default dry run checks pinned sources and quoted exports. --repair tests
local tactic substitutions in the diagnostic copy only. This is not a knot
replay or registration audit.
"""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile

import diagnose_hol_cached_reads as reads
import diagnose_hol_ensure_sort as sort
import diagnose_hol_knot_arithmetic as arithmetic
import diagnose_hol_memo_lanes as lanes
import hol_knot_sources as sources
from linux_job import exclusive_json, sha


# One-based inclusive ranges beyond the validated cached-read or sort trial.
UNFOLD = {
    'Source_lambda': [(123, 126)],
    'Source_cached_calls': [(36, 54)],
    'Source_cached_constant_backing': [(9, 20), (29, 36), (45, 59), (68, 75)],
    'Source_cached_constant_effects': [(57, 64)],
    'Source_cached_leaf_refinement': [(17, 26), (103, 126)],
}
LEAF = {
    'Con_leche': [(636, 639)],
    'Source_nest_syntax': [(7, 9)],
    'Source_nest_context': [(12, 13)],
    'Source_table_records': [(9, 28)],
    'Source_indexed_env': [(17, 25), (40, 41), (85, 92)],
    'Source_inference': [(139, 139)],
    'Source_lambda': [(123, 126)],
    'Source_knot': [(31, 34), (43, 46)],
    'Source_cached_calls': [(8, 25), (36, 54)],
    'Source_abstract_range': [(5, 22)],
    'Source_cached_inference_operations': [(11, 48)],
    'Source_cached_inference_loops': [(9, 81)],
    'Source_indexed_literal_guards': [(7, 19), (24, 31)],
    'Source_cached_inference_body': [(13, 84), (104, 113)],
    'Source_cached_constant_backing': [(9, 83)],
    'Source_cached_constant_effects': [(49, 72)],
    'Source_cached_leaf_refinement': [(17, 126)],
}
SPINE = {
    'Source_cached_inference_loops': [(9, 32)],
    'Source_cached_bulk_step_joins': [(80, 84)],
    'Source_cached_spine_simulation': [(28, 32), (81, 101)],
}
FUEL = {
    'Source_inference': [(139, 139)],
    'Source_knot': [(35, 42)],
    'Source_fuel_run_composition': [(9, 13)],
    'Source_cached_bulk_step_joins': [(14, 25)],
    'Source_binder_chained_inference': [(21, 34), (93, 99)],
    'Source_cached_inference_simulation': [(30, 47)],
}
CASES = {'leaf': LEAF, 'unfold': UNFOLD, 'spine': SPINE, 'fuel': FUEL}
REVISED = ('Source_cached_leaf_refinement', 'Source_cached_spine_simulation')


def prepare(root, case='leaf', trace=False, repair=False):
    if case == 'spine':
        prerequisites, pins, units = sort.prepare(root, trace, True)
        tag, check = 'SORT', 'sort_check'
    else:
        prerequisites, pins, units = reads.prepare(root, trace, False)
        tag, check = 'READS', 'reads_check'
    for path in (Path(__file__).resolve(), Path(lanes.__file__).resolve()):
        pins[str(path)] = sha(path)
    plan_path = root / 'hol-linux-knot-65-110-v2/knot-plan.json'
    plan = json.loads(sources.read(plan_path, pins[str(plan_path)], pins))
    providers = sources.catalogs(json.loads(sources.read(sources.PLAN, sources.PLAN_SHA256, pins)), pins)
    orders = {r['unit']: r['order'] for r in plan['ordered_sources']}
    exports = {(r['unit'], r['local_name']): r['quotation'] for r in plan['expected_exact_exports']}
    parts = [units['diagnose'].decode()]
    if trace:
        parts.append(lanes.TRACE)
    names = []
    for unit, ranges in CASES[case].items():
        path, digest, _ = providers[unit]
        # The v2 stage already includes the abstract-range correction.
        # Always compare the inverse edits with the historical catalog.
        current, edits = sources.SOURCE_EDITS.get(unit, (digest, []))
        data = original = sources.read(path, current, pins)
        for revised, old, count in edits:
            if original.count(revised) != count:
                raise ValueError('wrong inverse edit count for ' + unit)
            original = original.replace(revised, old)
        if hashlib.sha256(original).hexdigest() != digest:
            raise ValueError('wrong provider source for ' + unit)
        # Slice using the archived line numbers. Apply the pinned tactic
        # changes to complete selected proofs only after checking their text.
        if unit in REVISED:
            data = original
        lines = data.decode().splitlines(keepends=True)
        for start, end in ranges:
            chunk = ''.join(lines[start-1:end])
            if not chunk.startswith('let ') or not chunk.rstrip().endswith(';;'):
                raise ValueError(f'incomplete slice {path.name} lines {start}-{end}')
            parts.append(f'(* {path.name} lines {start}-{end} *)')
            cursor = 0
            for match in sources.QUOTED.finditer(chunk):
                name, form, quote = match.groups()
                if not form.startswith('prove') or unit not in orders:
                    continue
                if exports[unit, name] != quote or name in names:
                    raise ValueError('wrong archived theorem ' + name)
                parts.append(chunk[cursor:match.start()])
                cursor = chunk.index(';;', match.end()) + 2
                proof = chunk[match.start():cursor]
                if repair and unit in REVISED:
                    for new, old, count in edits:
                        if old.decode() in proof:
                            if proof.count(old.decode()) != count:
                                raise ValueError('unexpected proof tactic for ' + name)
                            proof = proof.replace(old.decode(), new.decode())
                line = start + chunk.count('\n', 0, match.start())
                if trace:
                    parts.append(f'let () = print_endline "SOURCE {path.name}:{line}";;')
                    proof = lanes.instrument(proof, path.name, line)
                if sources.QUOTED.findall(proof) != [match.groups()]:
                    raise ValueError('diagnostic changed a statement ' + name)
                parts.append(f'let () = print_endline "TAIL_TRY {name}";;')
                parts.append(proof)
                parts.append(f'let () = {check} "{name}" `{quote}` {name};;')
                names.append(name)
            parts.append(chunk[cursor:])
    selected = {
        'leaf': [name for (unit, name) in exports if orders[unit] == 98],
        'unfold': ['SOURCE_CACHED_UNFOLD_RUN'],
        'spine': ['SOURCE_CACHED_SPINE_TRACE'],
        'fuel': ['SOURCE_FUEL_RUNS_THREE', 'SOURCE_FUEL_RUNS_FOUR',
                 'SOURCE_WHNF_SORT_AT_TWO', 'SOURCE_FUEL_RUNS_FIVE'],
    }[case]
    if not selected or names[-len(selected):] != selected:
        raise ValueError('incomplete tail trial')
    parts.append('let () = print_endline "TAIL_END";;\n')
    units['diagnose'] = '\n'.join(parts).encode()
    expected = [f'{tag}_{event} {name}' for name in prerequisites for event in ('TRY', 'OK')]
    expected.append(tag + '_END')
    for name in names:
        expected.extend([f'TAIL_TRY {name}', f'{tag}_OK {name}'])
    return names, pins, units, expected + ['TAIL_END']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root', type=Path, default=sources.ROOT.parent / '.proof-native')
    parser.add_argument('--case', choices=CASES, default='leaf')
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--trace', action='store_true')
    parser.add_argument('--repair', action='store_true', help='try tactics for rows 98 and 106')
    args = parser.parse_args()
    root = args.proof_root.resolve(strict=True)
    repair = args.repair and args.case != 'fuel'
    names, pins, units, expected = prepare(root, args.case, args.trace, repair)
    print(f'Prepared {args.case}, {len(names)} checked statements after prerequisites. '
          f'Trial repair: {repair}', flush=True)
    if not args.execute:
        return
    directory = root / ('hol-knot-fuel-diagnostics' if args.case == 'fuel' else 'hol-knot-tail-diagnostics')
    directory.mkdir(exist_ok=True)
    build = Path(tempfile.mkdtemp(dir=directory))
    print(build, flush=True)
    for name in ('home', 'tmp'):
        (build / name).mkdir()
    for name, data in units.items():
        path = build / (name + '.ml')
        path.write_bytes(data)
        pins[str(path)] = hashlib.sha256(data).hexdigest()
    exclusive_json(build / 'trial.json', dict(
        trace=args.trace, case=args.case, repair=repair, proofs=names,
        source_ranges=CASES[args.case], expected=expected,
        trial_sha256=pins[str(build / 'diagnose.ml')], proof_acceptance=False,
        full_port_complete=False))
    lines = arithmetic.run_trial(root, build, pins, list(units))
    if [line for line in lines if line.startswith(('READS_', 'SORT_', 'TAIL_'))] != expected:
        raise SystemExit('incomplete or out-of-order tail trace')
    print('Isolated proofs passed. The full knot replay remains required.')


if __name__ == '__main__':
    main()
