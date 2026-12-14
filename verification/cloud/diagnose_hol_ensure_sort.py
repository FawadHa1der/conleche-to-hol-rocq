#!/usr/bin/env python3
"""Validate row 73 and optionally replay its four original statements in isolation.

Use --repair for the current tactic or --original (default) for the archived one.
Neither variant advances the registration or completion audit.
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

UNIT = 'Source_cached_inference_operations'
# Inclusive provider ranges. Use the real monad, call table, instantiation
# and abstraction algorithms, including the reviewed row 72 correction.
SLICES = {
    'Con_leche': [(211, 214), (244, 249), (453, 467)],
    'Source_syntax': [(5, 26)],
    'Source_list_inst': [(4, 27)],
    'Source_abstract_range': [(5, 22)],
    'Source_inference': [(15, 30), (60, 60), (62, 63), (139, 139)],
    'Source_lambda': [(123, 126)],
    'Source_cached_control': [(6, 7), (10, 11)],
    'Source_cached_calls': [(8, 15), (18, 25), (36, 54)],
}
OPEN = r"""open Hol_fast;;
open Hol_knot_arithmetic;;
let sort_check name tm th =
  if hyp th <> [] || frees (concl th) <> [] || not (aconv tm (concl th))
  then failwith ("wrong inference operation " ^ name);
  Printf.printf "\nSORT_OK %s\n%!" name;;
"""


def trial(plan, pins, trace, repair):
    parts = [OPEN]
    if trace:
        parts.append(arithmetic.TRACE)
    providers = sources.catalogs(json.loads(sources.read(sources.PLAN, sources.PLAN_SHA256, pins)), pins)
    for unit, ranges in SLICES.items():
        path, digest, _ = providers[unit]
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

    text = reads.row_source(plan, pins, 73, UNIT)
    # row_source verifies the inverse edits against the archived digest.
    if not repair:
        for revised, old, _ in sources.SOURCE_EDITS[UNIT][1]:
            text = text.replace(revised.decode(), old.decode())
    matches = list(sources.QUOTED.finditer(text))
    decls = [r for r in plan['expected_exact_declaration_bindings'] if r['unit'] == UNIT]
    exports = [r for r in plan['expected_exact_exports'] if r['unit'] == UNIT]
    if (len(decls) != 8 or len(exports) != 4 or matches[-1][1] != 'SOURCE_CACHED_ENSURE_SORT_RUN' or
            [(m[1], m[3]) for m in matches] != [(r['local_name'], r['quotation']) for r in decls + exports]):
        raise ValueError('wrong row 73 declarations or exports')
    proofs = matches[len(decls):]
    parts.append(text[matches[0].start():proofs[0].start()])
    tail = text.index('let source_cached_inference_operations_theorems=')
    names = []
    for proof, end in zip(proofs, [m.start() for m in proofs[1:]] + [tail], strict=True):
        name, form, quote = proof.groups()
        chunk = text[proof.start():end]
        if not form.startswith('prove') or not chunk.rstrip().endswith(';;'):
            raise ValueError('incomplete row 73 proof ' + name)
        if trace:
            line = 1 + text.count('\n', 0, proof.start())
            parts.append(f'let () = print_endline "SOURCE {UNIT.lower()}.ml:{line}";;\n')
            chunk = chunk.replace('THEN ASM_MESON_TAC[]', 'THEN PRINT_GOAL_TAC THEN ASM_MESON_TAC[]')
            chunk = chunk.replace('THEN\n    ASM_MESON_TAC[]', 'THEN PRINT_GOAL_TAC THEN ASM_MESON_TAC[]')
        parts.append(f'let () = print_endline "SORT_TRY {name}";;\n' + chunk +
                     f'let () = sort_check "{name}" `{quote}` {name};;\n')
        names.append(name)
    parts.append(text[tail:])
    parts.append('let () = print_endline "SORT_END";;\n')
    return names, '\n'.join(parts).encode()


def prepare(root, trace=False, repair=False):
    pins, helper, _ = arithmetic.prepare(root, False)
    for path in (Path(__file__).resolve(), Path(reads.__file__).resolve(), Path(sources.__file__).resolve()):
        pins[str(path)] = sha(path)
    plan_path = root / 'hol-linux-knot-65-110-v2/knot-plan.json'
    plan = json.loads(sources.read(plan_path, pins[str(plan_path)], pins))
    names, script = trial(plan, pins, trace, repair)
    return names, pins, {'hol_knot_arithmetic': helper, 'diagnose': script}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root', type=Path, default=sources.ROOT.parent / '.proof-native')
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--trace', action='store_true')
    variant = parser.add_mutually_exclusive_group()
    variant.add_argument('--repair', action='store_true', help='use the current source tactic')
    variant.add_argument('--original', dest='repair', action='store_false', help='restore the archived tactic')
    parser.set_defaults(repair=False)
    args = parser.parse_args()
    root = args.proof_root.resolve(strict=True)
    names, pins, units = prepare(root, args.trace, args.repair)
    print(f'Prepared {len(names)} archived row 73 statements. Trial repair: {args.repair}', flush=True)
    if not args.execute:
        return
    directory = root / 'hol-ensure-sort-diagnostics'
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
        trace=args.trace, row=73, proofs=names, repair=args.repair, source_ranges=SLICES,
        trial_sha256=pins[str(build / 'diagnose.ml')], proof_acceptance=False,
        full_port_complete=False))
    lines = arithmetic.run_trial(root, build, pins, list(units))
    expected = [f'SORT_{tag} {name}' for name in names for tag in ('TRY', 'OK')]
    if [line for line in lines if line.startswith('SORT_')] != expected + ['SORT_END']:
        raise SystemExit('incomplete or out-of-order row 73 trace')
    print('Four isolated proofs passed. Full replay remains required.')


if __name__ == '__main__':
    main()
