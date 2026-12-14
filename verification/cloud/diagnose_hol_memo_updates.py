#!/usr/bin/env python3
"""Isolate the row 88 unary and binary cache update proofs.

Check all six archived statements. The four body theorems need structural
uniformity and remain for the full replay. --repair selects the revised
proofs from the source tree. Without --execute no OCaml or HOL process is launched.
"""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile

import diagnose_hol_cached_reads as reads
import diagnose_hol_knot_arithmetic as arithmetic
import diagnose_hol_memo_lanes as lanes
import hol_knot_sources as sources
from linux_job import exclusive_json, sha


UNIT = 'Source_cached_memo_updates'
TARGETS = ['SOURCE_CACHED_MODE_STORE_UNARY_BACKED', 'SOURCE_CACHED_MODE_STORE_BINARY_BACKED']
OPEN = r"""open Hol_fast;;
open Hol_knot_arithmetic;;
let update_check name tm th =
  if hyp th <> [] || frees (concl th) <> [] || not (aconv tm (concl th))
  then failwith ("unexpected memo update theorem " ^ name);
  Printf.printf "\nUPDATE_OK %s\n%!" name;;
"""


def trial(plan, pins, trace, repair):
    parts = [OPEN]
    if trace:
        parts.extend([arithmetic.TRACE, lanes.TRACE])
    providers = sources.catalogs(json.loads(sources.read(sources.PLAN, sources.PLAN_SHA256, pins)), pins)
    for section in (lanes.STATE, reads.INVARIANT):
        for unit, ranges in section.items():
            path, digest, _ = providers[unit]
            lines = sources.read(path, digest, pins).decode().splitlines(keepends=True)
            for start, end in ranges:
                chunk = ''.join(lines[start-1:end])
                if not chunk.startswith('let ') or not chunk.rstrip().endswith(';;'):
                    raise ValueError(f'incomplete slice {path.name} lines {start}-{end}')
                parts.append(f'(* {path.name} lines {start}-{end} *)\n' + chunk)

    # Include row 70's actual lane type and definitions, no proof assumptions.
    provider = reads.row_source(plan, pins, 70, lanes.UNIT)
    parts.append(provider[provider.index('let source_memo_lane_INDUCT,'):
                          provider.index('let SOURCE_CACHED_UNARY_KNOT_SUC = prove')])
    text = reads.row_source(plan, pins, 88, UNIT)
    # row_source verifies all inverse edits against the archived hash.
    if not repair:
        for revised, old, _ in sources.SOURCE_EDITS[UNIT][1]:
            text = text.replace(revised.decode(), old.decode())
    proofs = list(sources.QUOTED.finditer(text))
    exports = [r for r in plan['expected_exact_exports'] if r['unit'] == UNIT]
    if (len(proofs) != 6 or [m[1] for m in proofs[:2]] != TARGETS or
            [(m[1], m[3]) for m in proofs] != [(r['local_name'], r['quotation']) for r in exports]):
        raise ValueError('unexpected row 88 proof sequence')
    for i, proof in enumerate(proofs[:2]):
        name, form, quote = proof.groups()
        line = 1 + text.count('\n', 0, proof.start())
        tactics = text[proof.end():proofs[i+1].start()]
        if not form.startswith('prove') or not tactics.rstrip().endswith(';;'):
            raise ValueError('incomplete proof ' + name)
        chunk = proof[0] + tactics
        if trace:
            chunk = lanes.instrument(chunk, UNIT.lower() + '.ml', line)
            parts.append(f'let () = print_endline "SOURCE {UNIT.lower()}.ml:{line}";;\n')
        parts.append(f'let () = print_endline "UPDATE_TRY {name}";;\n' + chunk +
                     f'let () = update_check "{name}" `{quote}` {name};;\n')
    parts.append('let () = print_endline "UPDATE_END";;\n')
    return [m[1] for m in proofs[2:]], '\n'.join(parts).encode()


def prepare(root, trace=False, repair=False):
    pins, helper, _ = arithmetic.prepare(root, False)
    for path in (Path(__file__), Path(reads.__file__), Path(lanes.__file__), Path(sources.__file__)):
        pins[str(path.resolve())] = sha(path)
    plan_path = root / 'hol-linux-knot-65-110-v2/knot-plan.json'
    plan = json.loads(sources.read(plan_path, pins[str(plan_path)], pins))
    skipped, script = trial(plan, pins, trace, repair)
    return skipped, pins, {'hol_knot_arithmetic': helper, 'diagnose': script}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root', type=Path, default=sources.ROOT.parent / '.proof-native')
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--trace', action='store_true', help='print source locations and MESON goals')
    parser.add_argument('--repair', action='store_true', help='check each memo field separately')
    args = parser.parse_args()
    root = args.proof_root.resolve(strict=True)
    skipped, pins, units = prepare(root, args.trace, args.repair)
    print(f'Prepared {len(TARGETS)} memo updates. {len(skipped)} body proofs require full replay.', flush=True)
    if not args.execute:
        return
    directory = root / 'hol-memo-updates-diagnostics'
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
        trace=args.trace, row=88, proofs=TARGETS, skipped=skipped, repair=args.repair,
        state_ranges=lanes.STATE, invariant_ranges=reads.INVARIANT,
        trial_sha256=pins[str(build / 'diagnose.ml')], proof_acceptance=False,
        full_port_complete=False))
    lines = arithmetic.run_trial(root, build, pins, list(units))
    expected = [f'UPDATE_{tag} {name}' for name in TARGETS for tag in ('TRY', 'OK')]
    if [line for line in lines if line.startswith('UPDATE_')] != expected + ['UPDATE_END']:
        raise SystemExit('incomplete or out-of-order row 88 trace')
    print('Two isolated proofs passed. Full replay remains required.')


if __name__ == '__main__':
    main()
