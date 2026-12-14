#!/usr/bin/env python3
"""Try the current knot arithmetic helper against all 53 staged ARITH_RULE sites.

Only the pinned Hol_fast core is linked. Optionally include isolated proofs
from rows 72, 74 and 75. No project proof credit or registry updates.
Without --execute, validate inputs and generate the trial in memory.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shlex
import tempfile

from linux_job import GIB, exclusive_json, run, sha


CLOUD = Path(__file__).resolve().parent
# First successful helper compilation, before the interrupted live replay.
RECEIPT = 'evidence/20261214T181639-b07ce91f830b446796ad0a9919328fda/receipt.json'
RECEIPT_SHA = '9bb7cee22aa71a30f4212c28d588c20f8d95a9c08ac2a072d6621c747416c409'
TRACE = r"""
let prove (tm,tac) =
  Printf.printf "TRY %s\n%!" (string_of_term tm);
  Hol_fast.prove(tm,tac THEN PRINT_GOAL_TAC);;
"""
TEST = r"""
open Hol_fast;;
open Hol_knot_arithmetic;;
let check site row tm =
  Printf.printf "SITE %d ROW %d %s\n%!" site row (string_of_term tm);
  let th = ARITH_RULE tm in
  if hyp th <> [] || not (aconv (concl th) tm) then failwith "wrong arithmetic theorem";;
"""


# Original definitions needed to run the three proof scripts with no stubs.
# Ranges are one-based and inclusive. None includes the whole file after its
# ML opens, since all of these definitions share a single diagnostic module.
WORKER_SLICES = [
    ('con_leche', [(211, 214), (244, 249), (453, 467)]),
    ('source_syntax', [(16, 26)]),
    ('source_abstract_range', [(5, None)]),
    ('con_leche', [(566, 570), (576, 577), (585, 588), (614, 615), (640, 646),
                   (658, 664), (667, 667), (691, 692), (711, 714)]),
    ('source_nest_syntax', [(7, 9)]),
    ('source_nest_context', [(12, 13)]),
    ('source_table_records', [(7, 28), (33, 38), (41, 41), (50, 53)]),
    ('source_indexed_env', [(9, None)]),
    ('source_indexed_worker_twins', [(7, None)]),
]


def worker_trial(plan, pins):
    chunks = []
    for unit, ranges in WORKER_SLICES:
        path = CLOUD.parents[1] / 'hol-light' / (unit + '.ml')
        digest, = (h for p, h in plan['inputs'].items() if p.endswith('/hol-light/' + path.name))
        data = path.read_bytes()
        if unit == 'source_indexed_worker_twins':
            import hol_knot_sources as sources
            pins[str(Path(sources.__file__).resolve())] = sha(sources.__file__)
            current, edits = sources.SOURCE_EDITS['Source_indexed_worker_twins']
            original = data
            for revised, old, count in edits:
                if original.count(revised) != count:
                    raise ValueError('wrong worker proof edit count')
                original = original.replace(revised, old)
            if hashlib.sha256(original).hexdigest() != digest:
                raise ValueError('worker proof does not restore the archived source')
            digest = current
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f'changed diagnostic source {path}')
        pins[str(path)] = digest
        lines = data.decode().splitlines(keepends=True)
        for first, last in ranges:
            code = ''.join(lines[first-1:last])
            if not code.startswith('let ') or not code.rstrip().endswith(';;'):
                raise ValueError(f'incomplete declaration in {unit} at line {first}')
            chunks.append(f'\n(* {path.name} from line {first} *)\n' + code)
    return '\n'.join(chunks) + '\n'


def prepare(root, trace, through_worker_twins=False):
    stage = root / 'hol-linux-knot-65-110-v2'
    receipt = stage / RECEIPT
    if sha(receipt) != RECEIPT_SHA:
        raise ValueError('changed arithmetic compiler receipt')
    prior = json.loads(receipt.read_bytes())
    original_stage = Path(prior['cwd'])
    original = original_stage.parent
    pins = {str(receipt): RECEIPT_SHA, str(Path(__file__).resolve()): sha(__file__)}
    for key, digest in prior['inputs'].items():
        path = Path(key)
        selected = path.parent == original_stage and (
            path.name == 'knot-plan.json' or path.match('source_*.ml'))
        if (selected or path.is_relative_to(original / 'hol-linux-core-build-v3')
                or path.is_relative_to(original / 'opam/conleche-linux')):
            local = root / path.relative_to(original)
            if sha(local) != digest:
                raise ValueError(f'changed staging or toolchain input {local}')
            pins[str(local)] = digest
    plan_path = stage / 'knot-plan.json'
    plan = json.loads(plan_path.read_bytes())
    rows = plan['ordered_sources']
    if str(plan_path) not in pins or [row['order'] for row in rows] != list(range(65, 111)):
        raise ValueError('unexpected selection')
    sites = []
    for row in rows:
        path = stage / (row['unit'].lower() + '.ml')
        if pins.get(str(path)) != row['source']['sha256']:
            raise ValueError(f'wrong staged source {path}')
        for term in re.findall(r'\bARITH_RULE\s*`([^`]+)`', path.read_text()):
            sites.append((row['order'], term))
    if len(sites) != 53 or len({q for _, q in sites}) != 36:
        raise ValueError('wrong arithmetic quotation count')
    trial = TEST + ''.join(f'let () = check {i} {row} `{q}`;;\n'
                           for i, (row, q) in enumerate(sites, 1))
    if through_worker_twins:
        trial += worker_trial(plan, pins)
    trial += 'let () = print_endline "ARITHMETIC_END";;\n'
    source = CLOUD / 'hol_knot_arithmetic.ml'
    helper = source.read_bytes()
    pins[str(source)] = hashlib.sha256(helper).hexdigest()
    if trace:
        marker = b'open Hol_fast;;'
        if helper.count(marker) != 1:
            raise ValueError('cannot locate the helper opening for tracing')
        helper = helper.replace(marker, marker + TRACE.encode())
    return pins, helper, trial


def diagnose(root, trace, pins, helper, trial, through_worker_twins=False):
    directory = root / 'hol-knot-arithmetic-diagnostics'
    directory.mkdir(exist_ok=True)
    build = Path(tempfile.mkdtemp(dir=directory))
    print(build, flush=True)
    for name in ('home', 'tmp'):
        (build / name).mkdir()
    for name, data in [('hol_knot_arithmetic.ml', helper), ('diagnose.ml', trial.encode())]:
        (build / name).write_bytes(data)
        pins[str(build / name)] = hashlib.sha256(data).hexdigest()
    metadata = dict(trace=trace, sites=53, proof_acceptance=False, full_port_complete=False)
    if through_worker_twins:
        metadata.update(isolated_rows=[72, 74, 75], source_ranges=WORKER_SLICES,
                        trial_sha256=pins[str(build / 'diagnose.ml')])
    exclusive_json(build / 'trial.json', metadata)
    lines = run_trial(root, build, pins, ['hol_knot_arithmetic', 'diagnose'])
    if not lines or lines[-1] != 'ARITHMETIC_END' or sum(s.startswith('SITE ') for s in lines) != 53:
        raise SystemExit('incomplete arithmetic trace')
    if through_worker_twins:
        for section, count in [('ABSTRACT RANGE', 3), ('INDEXED ENV', 8), ('INDEXED WORKER TWINS', 15)]:
            if sum(s.startswith(f'[SOURCE {section} VERIFIED] ') for s in lines) != count:
                raise SystemExit('incomplete isolated trace for ' + section)
        print('Rows 72, 74 and 75 ran in isolation.')
    print('All 53 sites passed this diagnostic. Full project replay remains required.')


def run_trial(root, build, pins, units):
    """Compile and run a bounded diagnostic against the same prepared HOL core."""
    core = root / 'hol-linux-core-build-v3'
    prefix = root / 'opam/conleche-linux'
    lib = prefix / 'lib'
    env = ['/usr/bin/env', '-i', f'CAML_LD_LIBRARY_PATH={lib}/stublibs', f'HOLLIGHT_DIR={core}',
           f'HOME={build}/home', 'LANG=C', 'LC_ALL=C', f'OCAMLLIB={lib}/ocaml', f'OCAMLPATH={lib}',
           f'PATH={prefix}/bin:/usr/bin:/bin', f'TMPDIR={build}/tmp', 'TZ=UTC']
    pp = shlex.join([f'{prefix}/bin/camlp5r', '-I', f'{lib}/camlp5', 'pa_lexer.cmo',
                     'pa_extend.cmo', 'q_MLast.cmo', '-I', str(core), 'pa_j.cmo'])
    compile_link = [f'{prefix}/bin/ocamlc', '-g', '-w', '-a', '-I', f'{lib}/ocaml',
                    '-I', f'{lib}/ocaml/unix', '-I', f'{lib}/zarith', '-I', str(core), '-pp', pp,
                    'unix.cma', 'zarith.cma', 'bignum.cmo', 'hol_loader.cmo', 'hol_fast.cmo',
                    *(name + '.ml' for name in units), '-o', 'diagnose.byte']
    outputs = [build / (unit + ext) for unit in units
               for ext in ('.cmi', '.cmo')] + [build / 'diagnose.byte']
    execute = [f'{prefix}/bin/ocamlrun', '-b', str(build / 'diagnose.byte')]
    for command, products in ((compile_link, outputs), (execute, [])):
        attempt, result = run(env + command, build, build / 'evidence', list(pins), products,
                              120, GIB, 7 * GIB)
        print(result['status'], attempt, flush=True)
        if result['status'] != 'command_passed_not_proof_accepted' or result['inputs'] != pins:
            raise SystemExit(result['failure'] or 'diagnostic input changed')
        pins.update(result['outputs'])
    lines = (attempt / 'command.log').read_text().splitlines()
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root', type=Path, default=CLOUD.parents[2] / '.proof-native')
    parser.add_argument('--trace', action='store_true', help='trace helper prove goals in the trial copy')
    parser.add_argument('--through-worker-twins', action='store_true',
                        help='also exercise abstract range and indexed environment proofs in isolation')
    parser.add_argument('--execute', action='store_true')
    args = parser.parse_args()
    root = args.proof_root.resolve(strict=True)
    pins, helper, trial = prepare(root, args.trace, args.through_worker_twins)
    print('Validated 46 source rows and 53 arithmetic sites (36 distinct quotations).', flush=True)
    if args.through_worker_twins:
        print('Prepared isolated trials for rows 72, 74 and 75.', flush=True)
    if args.execute:
        diagnose(root, args.trace, pins, helper, trial, args.through_worker_twins)


if __name__ == '__main__':
    main()
