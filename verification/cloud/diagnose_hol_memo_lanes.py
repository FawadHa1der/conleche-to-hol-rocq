#!/usr/bin/env python3
"""Isolate five row 70 memo-lane proofs using the original pure knot.

All eight theorem quotations are checked. The uniformity and frame theorems
require the preceding structural development and are left to full replay.
Use --repair for the current tactic or --original (default) for the archived one.
Without --execute, only check sources and assemble the diagnostic in memory.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import tempfile

import diagnose_hol_cached_reads as reads
import diagnose_hol_knot_arithmetic as arithmetic
import hol_knot_sources as sources
from linux_job import exclusive_json, sha

UNIT = 'Source_cached_memo_lanes'
TARGET = 'SOURCE_CACHED_MODE_LANES'
SKIPPED = ['SOURCE_CACHED_UNARY_UNIFORM', 'SOURCE_CACHED_BINARY_UNIFORM',
           'SOURCE_CACHED_UNARY_FRAMES']
STATE = {k: v for k, v in reads.STATE.items() if k not in ('Source_table_records', 'Source_indexed_env')}
EXTRA = {'Source_knot': [(31, 46)]}
OPEN = r"""open Hol_fast;;
open Hol_knot_arithmetic;;
let lane_check name tm th =
  if hyp th <> [] || frees (concl th) <> [] || not (aconv tm (concl th))
  then failwith ("memo lane theorem mismatch " ^ name);
  Printf.printf "\nLANE_OK %s\n%!" name;;
"""
TRACE = r"""
let lane_search name tac ths goal =
  Printf.printf "\nSEARCH %s\n%!" name;
  print_goal goal;
  Format.pp_print_flush Format.std_formatter ();
  let result = tac ths goal in
  Printf.printf "\nSOLVED %s\n%!" name;
  result;;
"""


def instrument(text, filename, first_line):
    """Trace individual MESON applications, leaving literal quotations alone."""
    literals = list(sources.LITERAL.finditer(text))

    def marker(m):
        if any(t.start() <= m.start() < t.end() for t in literals):
            return m[0]
        line = first_line + text.count('\n', 0, m.start())
        return f'(lane_search "{filename}:{line} {m[0]}" {m[0]})'

    return re.sub(r'\b(?:ASM_)?MESON_TAC\b', marker, text)


def trial(plan, pins, trace, repair):
    parts = [OPEN]
    if trace:
        parts.extend([arithmetic.TRACE, TRACE])
    providers = sources.catalogs(json.loads(sources.read(sources.PLAN, sources.PLAN_SHA256, pins)), pins)
    for section in (STATE, reads.INVARIANT, EXTRA):
        for unit, ranges in section.items():
            path, digest, _ = providers[unit]
            lines = sources.read(path, digest, pins).decode().splitlines(keepends=True)
            for start, end in ranges:
                chunk = ''.join(lines[start-1:end])
                if not chunk.startswith('let ') or not chunk.rstrip().endswith(';;'):
                    raise ValueError(f'incomplete slice {path.name} lines {start}-{end}')
                if trace:
                    body = lines[start-1:end]
                    for i, code in reversed(list(enumerate(body))):
                        if re.match(r'^let \w+ = prove\b', code):
                            label = f'{path.name}:{start+i} {code.split()[1]}'
                            body.insert(i, f'let () = print_endline "PREREQUISITE {label}";;\n')
                    chunk = ''.join(body)
                parts.append(f'(* {path.name} lines {start}-{end} *)\n' + chunk)

    text = reads.row_source(plan, pins, 70, UNIT)
    # row_source verifies the inverse edits against the archived digest.
    if not repair:
        for revised, old, _ in sources.SOURCE_EDITS[UNIT][1]:
            text = text.replace(revised.decode(), old.decode())
    row, = (r for r in plan['ordered_sources'] if r['unit'] == UNIT)
    filename = Path(row['source']['path']).name
    proofs = [m for m in sources.QUOTED.finditer(text) if m[2].startswith('prove')]
    exports = [r for r in plan['expected_exact_exports'] if r['unit'] == UNIT]
    if (len(proofs) != 8 or [m[1] for m in proofs[1:4]] != SKIPPED or proofs[4][1] != TARGET
            or [(m[1], m[3]) for m in proofs] != [(r['local_name'], r['quotation']) for r in exports]):
        raise ValueError('unexpected memo-lane proofs')
    start = text.index('let source_memo_lane_INDUCT,')
    parts.append(text[start:proofs[0].start()])
    tail = text.index('let source_cached_memo_lanes_theorems=')
    names = []
    for proof, end in zip(proofs, [m.start() for m in proofs[1:]] + [tail], strict=True):
        name, _, quote = proof.groups()
        if name in SKIPPED:
            continue
        line = 1 + text.count('\n', 0, proof.start())
        chunk = text[proof.start():end]
        if not chunk.rstrip().endswith(';;'):
            raise ValueError('incomplete proof ' + name)
        if trace:
            chunk = instrument(chunk, filename, line)
            parts.append(f'let () = print_endline "SOURCE {filename}:{line}";;\n')
        parts.append(f'let () = print_endline "LANE_TRY {name}";;\n' + chunk +
                     f'let () = lane_check "{name}" `{quote}` {name};;\n')
        names.append(name)
    parts.append('let () = print_endline "LANE_END";;\n')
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
    parser.add_argument('--trace', action='store_true', help='trace proof locations and MESON subgoals')
    variant = parser.add_mutually_exclusive_group()
    variant.add_argument('--repair', action='store_true', help='use the current source tactic')
    variant.add_argument('--original', dest='repair', action='store_false', help='restore the archived tactic')
    parser.set_defaults(repair=False)
    args = parser.parse_args()
    root = args.proof_root.resolve(strict=True)
    names, pins, units = prepare(root, args.trace, args.repair)
    print(f'Prepared {len(names)} of 8 memo-lane proofs. Three require full replay.', flush=True)
    if not args.execute:
        return
    directory = root / 'hol-memo-lanes-diagnostics'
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
        trace=args.trace, row=70, proofs=names, skipped=SKIPPED, repair=args.repair,
        state_ranges=STATE, invariant_ranges=reads.INVARIANT, extra_ranges=EXTRA,
        trial_sha256=pins[str(build / 'diagnose.ml')], proof_acceptance=False,
        full_port_complete=False))
    lines = arithmetic.run_trial(root, build, pins, list(units))
    expected = [f'LANE_{tag} {name}' for name in names for tag in ('TRY', 'OK')]
    if [line for line in lines if line.startswith('LANE_')] != expected + ['LANE_END']:
        raise SystemExit('incomplete or out-of-order memo lane trace')
    print('Five isolated proofs passed. Full knot replay remains required.')


if __name__ == '__main__':
    main()
