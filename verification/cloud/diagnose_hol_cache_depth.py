#!/usr/bin/env python3
"""Isolate the first nine cached depth proofs with their original prerequisites.

Without --execute, validate and assemble the source only. The final two
theorems depend on the full structural knot and require the project replay.
"""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile

import diagnose_hol_knot_arithmetic as arithmetic
import hol_knot_sources as sources
from linux_job import exclusive_json, sha

ROW = 'Source_cached_key_depth'
# level_compare precedes the knot plan. Its pin comes from
# verification/logs/hol-native-base32-metadata-v1.json.
LEVEL_SHA = 'b01254afe5690edc8facefee575a91c051a9cbb4de29bd7488cf1f8948e9ed57'
# Inclusive line ranges. No substitute types, axioms or assumptions.
SLICES = {
    'con_leche': [(211, 214), (244, 249), (453, 467)],
    'level_compare': [(168, 170)],
    'source_syntax': [(38, 81), (107, 108), (120, 127)],
    'source_depth_shift': [(6, 16), (28, 36), (51, 55)],
    'source_inference': [(15, 28)],
    'source_depth_gap': [(46, 48)],
    'source_shift_calls': [(26, 35)],
}
OPEN = r"""open Hol_fast;;
open Hol_knot_arithmetic;;
let depth_check name tm th =
  if hyp th <> [] || frees (concl th) <> [] || not (aconv tm (concl th))
  then failwith ("cached depth theorem mismatch " ^ name);
  Printf.printf "\nDEPTH_OK %s\n%!" name;;
"""


def trial(plan, pins, trace):
    parts = [OPEN]
    if trace:
        parts.append(arithmetic.TRACE)
    for unit, ranges in SLICES.items():
        path = sources.ROOT / 'hol-light' / (unit + '.ml')
        digest = LEVEL_SHA
        if unit != 'level_compare':
            digest, = (h for p, h in plan['inputs'].items() if p.endswith('/hol-light/' + path.name))
        lines = sources.read(path, digest, pins).decode().splitlines(keepends=True)
        for start, end in ranges:
            chunk = ''.join(lines[start-1:end])
            if not chunk.startswith('let ') or not chunk.rstrip().endswith(';;'):
                raise ValueError(f'incomplete slice {path.name} lines {start}-{end}')
            parts.append(f'(* {path.name} lines {start}-{end} *)\n' + chunk)

    row, = (r for r in plan['ordered_sources'] if r['order'] == 69 and r['unit'] == ROW)
    digest, edits = sources.SOURCE_EDITS[ROW]
    path = sources.local(row['source']['path'])
    data = original = sources.read(path, digest, pins)
    for revised, old, count in edits:
        if original.count(revised) != count:
            raise ValueError('wrong cached depth proof edit count')
        original = original.replace(revised, old)
    if hashlib.sha256(original).hexdigest() != row['source']['sha256']:
        raise ValueError('cached depth edits do not restore the archived source')

    text = data.decode()
    matches = list(sources.QUOTED.finditer(text))
    exports = [r for r in plan['expected_exact_exports'] if r['unit'] == ROW]
    if len(matches) != 11 or len(exports) != 11 or matches[9][1] != 'SOURCE_CACHED_KNOT_UNARY_DEPTH':
        raise ValueError('unexpected cached depth proof boundary')
    names = []
    for i, match in enumerate(matches[:9]):
        name, form, quote = match.groups()
        chunk = text[match.start():matches[i+1].start()]
        if (not form.startswith('prove') or not chunk.rstrip().endswith(';;')
                or name != exports[i]['local_name'] or quote != exports[i]['quotation']):
            raise ValueError('unexpected cached depth binding ' + name)
        names.append(name)
        parts.append(f'let () = print_endline "DEPTH_TRY {name}";;\n' + chunk +
                     f'let () = depth_check "{name}" `{quote}` {name};;\n')
    parts.append('let () = print_endline "DEPTH_END";;\n')
    return names, '\n'.join(parts).encode()


def prepare(root, trace=False):
    pins, helper, _ = arithmetic.prepare(root, False)
    for path in (Path(__file__).resolve(), Path(sources.__file__).resolve()):
        pins[str(path)] = sha(path)
    plan_path = root / 'hol-linux-knot-65-110-v2/knot-plan.json'
    plan = json.loads(sources.read(plan_path, pins[str(plan_path)], pins))
    names, script = trial(plan, pins, trace)
    return names, pins, {'hol_knot_arithmetic': helper, 'diagnose': script}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root', type=Path, default=sources.ROOT.parent / '.proof-native')
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--trace', action='store_true', help='print proof goals in the diagnostic')
    args = parser.parse_args()
    root = args.proof_root.resolve(strict=True)
    names, pins, units = prepare(root, args.trace)
    print(f'Prepared {len(names)} archived statements and current proofs from row 69.', flush=True)
    if not args.execute:
        return
    directory = root / 'hol-cache-depth-diagnostics'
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
        trace=args.trace, row=69, proofs=names, prerequisites=SLICES,
        trial_sha256=pins[str(build / 'diagnose.ml')], proof_acceptance=False,
        full_port_complete=False))
    lines = arithmetic.run_trial(root, build, pins, list(units))
    expected = [f'DEPTH_{tag} {name}' for name in names for tag in ('TRY', 'OK')]
    if [line for line in lines if line.startswith('DEPTH_')] != expected + ['DEPTH_END']:
        raise SystemExit('incomplete or out-of-order cached depth trace')
    print('Nine isolated proofs passed. Full knot replay remains required.')


if __name__ == '__main__':
    main()
