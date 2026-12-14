#!/usr/bin/env python3
"""Isolate the binder leaf and step proofs from HOL rows 99, 100 and 102.

By default validate all sources and quotations without invoking HOL. The
--steps-only variant runs the two independent step proofs if a leaf fails.
--mirrors includes both pure leaf proofs after the cached trials.
No diagnostic changes registration or proof acceptance.
"""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile

import diagnose_hol_cached_reads as reads
import diagnose_hol_knot_arithmetic as arithmetic
import hol_knot_sources as sources
from linux_job import exclusive_json, sha


# One-based inclusive ranges. Keep the actual state, calls, bind success
# proofs, expression operations, loop definitions and rebuild functions.
SLICES = {
    'Con_leche': [(211, 214), (244, 249), (453, 467)],
    'Source_list_inst': [(4, 27)],
    'Source_abstract_range': [(5, 22)],
    'Source_inference': [(15, 30), (139, 139)],
    'Source_lambda': [(123, 126)],
    'Source_cached_control': [(6, 7), (10, 11)],
    'Source_cached_calls': [(8, 15), (18, 21), (36, 54)],
    'Source_cached_inference_operations': [(11, 15), (34, 42)],
    'Source_cached_inference_loops': [(33, 81)],
    'Source_cached_bulk_mirrors': [(10, 16)],
}
LEAF = 'Source_cached_bulk_leaf_simulation'
STEPS = 'Source_cached_bulk_step_joins'
MIRRORS = 'Source_cached_bulk_mirrors'
MIRROR_SLICES = {
    'Con_leche': [(566, 567), (576, 577), (585, 588), (614, 615), (640, 646),
                  (691, 692), (702, 703)],
    'Source_inference': [(31, 31), (34, 41), (44, 47)],
    MIRRORS: [(17, 26)],
}
OPEN = r"""open Hol_fast;;
open Hol_knot_arithmetic;;
let bulk_check name tm th =
  if hyp th <> [] || frees (concl th) <> [] || not (aconv tm (concl th))
  then failwith ("bulk theorem mismatch " ^ name);
  Printf.printf "\nBULK_OK %s\n%!" name;;
"""


def trial(plan, pins, trace, steps_only, mirrors):
    parts = [OPEN]
    if trace:
        parts.append(arithmetic.TRACE)
    providers = sources.catalogs(json.loads(sources.read(sources.PLAN, sources.PLAN_SHA256, pins)), pins)
    slices = list(SLICES.items())
    if mirrors:
        slices.extend(MIRROR_SLICES.items())
    for unit, ranges in slices:
        path, digest, _ = providers[unit]
        # The v2 arithmetic trial already used the repaired abstractRange.
        # Check its inverse against the earlier source provider, too.
        current, edits = sources.SOURCE_EDITS.get(unit, (digest, []))
        data = original = sources.read(path, current, pins)
        for revised, old, count in edits:
            if original.count(revised) != count:
                raise ValueError('wrong inverse edit count for ' + unit)
            original = original.replace(revised, old)
        if hashlib.sha256(original).hexdigest() != digest:
            raise ValueError('wrong archived source for ' + unit)
        lines = data.decode().splitlines(keepends=True)
        for start, end in ranges:
            chunk = ''.join(lines[start-1:end])
            if not chunk.startswith('let ') or not chunk.rstrip().endswith(';;'):
                raise ValueError(f'incomplete slice {path.name} lines {start}-{end}')
            parts.append(f'(* {path.name} lines {start}-{end} *)\n' + chunk)

    names = []
    rows = [(100, LEAF, range(4)), (102, STEPS, range(3, 5))]
    if mirrors:
        rows.append((99, MIRRORS, range(2)))
    for order, unit, indices in rows:
        if unit == LEAF and steps_only:
            continue
        text = reads.row_source(plan, pins, order, unit)
        matches = [m for m in sources.QUOTED.finditer(text) if m[2].startswith('prove')]
        exports = [r for r in plan['expected_exact_exports'] if r['unit'] == unit]
        if [(m[1], m[3]) for m in matches] != [(r['local_name'], r['quotation']) for r in exports]:
            raise ValueError('changed exports in ' + unit)
        if unit == STEPS:
            start = text.index('let source_cached_bulk_step_match_tac ')
            helper = text[start:matches[3].start()]
            if not helper.rstrip().endswith(';;'):
                raise ValueError('missing step match tactic')
            parts.append(helper)
        for i in indices:
            name, form, quote = matches[i].groups()
            end = (matches[i+1].start() if i+1 < len(matches)
                   else text.index(f'let {unit.lower()}_theorems='))
            chunk = text[matches[i].start():end]
            if not form.startswith('prove') or not chunk.rstrip().endswith(';;'):
                raise ValueError('unexpected bulk proof ' + name)
            names.append(name)
            parts.append(f'let () = print_endline "BULK_TRY {name}";;\n' + chunk +
                         f'let () = bulk_check "{name}" `{quote}` {name};;\n')
    parts.append('let () = print_endline "BULK_END";;\n')
    return names, '\n'.join(parts).encode()


def prepare(root, trace=False, steps_only=False, mirrors=False):
    pins, helper, _ = arithmetic.prepare(root, False)
    for path in (Path(__file__).resolve(), Path(sources.__file__).resolve(), Path(reads.__file__).resolve()):
        pins[str(path)] = sha(path)
    plan_path = root / 'hol-linux-knot-65-110-v2/knot-plan.json'
    plan = json.loads(sources.read(plan_path, pins[str(plan_path)], pins))
    names, script = trial(plan, pins, trace, steps_only, mirrors)
    return names, pins, {'hol_knot_arithmetic': helper, 'diagnose': script}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root', type=Path, default=sources.ROOT.parent / '.proof-native')
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--steps-only', action='store_true')
    parser.add_argument('--mirrors', action='store_true')
    parser.add_argument('--trace', action='store_true')
    args = parser.parse_args()
    root = args.proof_root.resolve(strict=True)
    names, pins, units = prepare(root, args.trace, args.steps_only, args.mirrors)
    print(f'Prepared {len(names)} archived statements and current proofs.', flush=True)
    if not args.execute:
        return
    directory = root / 'hol-cached-bulk-diagnostics'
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
        trace=args.trace, steps_only=args.steps_only, proofs=names, source_ranges=SLICES,
        mirror_ranges=MIRROR_SLICES if args.mirrors else {},
        trial_sha256=pins[str(build / 'diagnose.ml')], proof_acceptance=False,
        full_port_complete=False))
    lines = arithmetic.run_trial(root, build, pins, list(units))
    expected = [f'BULK_{tag} {name}' for name in names for tag in ('TRY', 'OK')]
    if [line for line in lines if line.startswith('BULK_')] != expected + ['BULK_END']:
        raise SystemExit('incomplete or out-of-order cached binder trace')
    print(f'{len(names)} isolated proofs passed. Full knot replay remains required.')


if __name__ == '__main__':
    main()
