#!/usr/bin/env python3
"""Isolate the cached readback and state proofs from HOL rows 92 and 97.

Default to source validation only. --state-only avoids the pure knot, which
the three state proofs do not use. Neither mode updates proof acceptance.
"""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile

import diagnose_hol_knot_arithmetic as arithmetic
import hol_knot_sources as sources
from linux_job import exclusive_json, sha


READS = 'Source_cached_constant_reads'
EFFECTS = 'Source_cached_constant_effects'
# One-based inclusive ranges in the pinned provider sources. Take just the
# types and definitions, without running unrelated proofs or module audits.
STATE = {
    'Con_leche': [(211, 214), (244, 249), (453, 467), (566, 577), (585, 588),
                  (591, 592), (603, 604), (614, 615), (640, 646), (658, 664),
                  (667, 667), (711, 714)],
    'Level_compare': [(5, 16)],
    'Source_syntax': [(93, 103)],
    'Source_inference': [(15, 28), (31, 31)],
    'Source_cached_control': [(6, 7), (10, 17)],
    'Source_iota': [(66, 68)],
    'Source_cached_level_operation': [(11, 12)],
    'Source_table_records': [(7, 8), (33, 34)],
    'Source_indexed_env': [(9, 16), (28, 29), (32, 39), (56, 62)],
}
# source_cachedOK refers to source_cachedModeOK, which uses all six call
# slots of source_pureKnot. Keep the actual worker bodies and recursion.
INVARIANT = {
    'Con_leche': [(216, 239), (469, 484), (594, 595), (597, 598), (600, 601),
                  (606, 607), (609, 610), (618, 629), (632, 633), (691, 708),
                  (716, 726), (737, 739), (746, 768)],
    'Level_compare': [(17, 87)],
    'Source_syntax': [(5, 26), (38, 92)],
    'Source_list_inst': [(4, 27)],
    'Source_literals': [(4, 61)],
    'Source_inference': [(29, 30), (32, 138)],
    'Source_lambda': [(93, 122)],
    'Source_cached_control': [(18, 29)],
    'Source_literal_ops': [(7, 23)],
    'Level_zeroness': [(7, 18), (21, 24)],
    'Source_quick': [(9, 20), (47, 58)],
    'Plain_rule': [(6, 11)],
    'Source_iota': [(12, 65), (69, 91)],
    'Source_proof_irrel': [(11, 21)],
    'Source_major': [(12, 80)],
    'Source_whnf_core': [(11, 48)],
    'Source_nat_arithmetic': [(3, 7), (36, 44)],
    'Source_native': [(8, 62)],
    'Source_delta': [(9, 39)],
    'Source_whnf_loop': [(7, 15), (17, 18)],
    'Source_eta': [(165, 176)],
    'Source_prop_read': [(7, 97)],
    'Source_certificates': [(9, 44)],
    'Source_defeq_body': [(23, 132)],
    'Source_knot': [(9, 24)],
    'Source_cached_invariant': [(13, 49)],
}
OPEN = r"""open Hol_fast;;
open Hol_knot_arithmetic;;
let reads_check name tm th =
  if hyp th <> [] || frees (concl th) <> [] || not (aconv tm (concl th))
  then failwith ("cached read theorem mismatch " ^ name);
  Printf.printf "\nREADS_OK %s\n%!" name;;
"""


def row_source(plan, pins, order, unit):
    row, = (r for r in plan['ordered_sources'] if r['order'] == order and r['unit'] == unit)
    path = sources.local(row['source']['path'])
    archived = row['source']['sha256']
    digest, edits = sources.SOURCE_EDITS.get(unit, (archived, []))
    data = original = sources.read(path, digest, pins)
    for revised, old, count in edits:
        if original.count(revised) != count:
            raise ValueError('wrong proof edit count for ' + unit)
        original = original.replace(revised, old)
    if hashlib.sha256(original).hexdigest() != archived:
        raise ValueError('proof edits do not restore archived ' + unit)
    return data.decode()


def trial(plan, pins, trace, state_only):
    parts = [OPEN]
    if trace:
        parts.append(arithmetic.TRACE)
    providers = sources.catalogs(json.loads(sources.read(sources.PLAN, sources.PLAN_SHA256, pins)), pins)
    sections = [STATE] if state_only else [STATE, INVARIANT]
    for section in sections:
        for unit, ranges in section.items():
            path, digest, _ = providers[unit]
            lines = sources.read(path, digest, pins).decode().splitlines(keepends=True)
            for start, end in ranges:
                chunk = ''.join(lines[start-1:end])
                if not chunk.startswith('let ') or not chunk.rstrip().endswith(';;'):
                    raise ValueError(f'incomplete slice {path.name} lines {start}-{end}')
                parts.append(f'(* {path.name} lines {start}-{end} *)\n' + chunk)

    names = []
    for order, unit, boundary in [(92, READS, 'SOURCE_CACHED_READ_UPDATES_RESIDUE'),
                                  (97, EFFECTS, 'SOURCE_CACHED_TYPE_AT_CORRECT')]:
        text = row_source(plan, pins, order, unit)
        matches = list(sources.QUOTED.finditer(text))
        if unit == READS:
            decls = [r for r in plan['expected_exact_declaration_bindings'] if r['unit'] == unit]
            if (len(decls) != 6 or [(m[1], m[3]) for m in matches[:6]] !=
                    [(r['local_name'], r['quotation']) for r in decls]):
                raise ValueError('unexpected cached read definitions')
            parts.append(text[matches[0].start():matches[6].start()])
            matches = matches[6:]
            if state_only:
                continue
        exports = [r for r in plan['expected_exact_exports'] if r['unit'] == unit]
        if len(matches) != len(exports) or matches[3][1] != boundary:
            raise ValueError('unexpected proof boundary for ' + unit)
        for i, match in enumerate(matches[:3]):
            name, form, quote = match.groups()
            chunk = text[match.start():matches[i+1].start()]
            if (not form.startswith('prove') or not chunk.rstrip().endswith(';;')
                    or name != exports[i]['local_name'] or quote != exports[i]['quotation']):
                raise ValueError('unexpected cached proof ' + name)
            names.append(name)
            parts.append(f'let () = print_endline "READS_TRY {name}";;\n' + chunk +
                         f'let () = reads_check "{name}" `{quote}` {name};;\n')
    parts.append('let () = print_endline "READS_END";;\n')
    return names, '\n'.join(parts).encode()


def prepare(root, trace=False, state_only=False):
    pins, helper, _ = arithmetic.prepare(root, False)
    for path in (Path(__file__).resolve(), Path(sources.__file__).resolve()):
        pins[str(path)] = sha(path)
    plan_path = root / 'hol-linux-knot-65-110-v2/knot-plan.json'
    plan = json.loads(sources.read(plan_path, pins[str(plan_path)], pins))
    names, script = trial(plan, pins, trace, state_only)
    return names, pins, {'hol_knot_arithmetic': helper, 'diagnose': script}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root', type=Path, default=sources.ROOT.parent / '.proof-native')
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--state-only', action='store_true', help='only check the row 97 state proofs')
    parser.add_argument('--trace', action='store_true', help='print proof goals in the diagnostic')
    args = parser.parse_args()
    root = args.proof_root.resolve(strict=True)
    names, pins, units = prepare(root, args.trace, args.state_only)
    print(f'Prepared {len(names)} archived statements and current proofs.', flush=True)
    if not args.execute:
        return
    directory = root / 'hol-cached-reads-diagnostics'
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
        trace=args.trace, state_only=args.state_only, proofs=names, state_ranges=STATE,
        invariant_ranges={} if args.state_only else INVARIANT,
        trial_sha256=pins[str(build / 'diagnose.ml')], proof_acceptance=False,
        full_port_complete=False))
    lines = arithmetic.run_trial(root, build, pins, list(units))
    expected = [f'READS_{tag} {name}' for name in names for tag in ('TRY', 'OK')]
    if [line for line in lines if line.startswith('READS_')] != expected + ['READS_END']:
        raise SystemExit('incomplete or out-of-order cached read trace')
    print(f'{len(names)} isolated proofs passed. Full knot replay remains required.')


if __name__ == '__main__':
    main()
