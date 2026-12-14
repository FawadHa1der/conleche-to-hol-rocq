#!/usr/bin/env python3
"""Trial the exact sets.ml prerequisite and row 111 arithmetic in isolation.

No mathematical prefix credit. The full replay still needs to bind the new
definitions in order and check the inductive and recursive registrations.
"""
import argparse
import json
from pathlib import Path
import re
import tempfile

import diagnose_hol_knot_arithmetic as arithmetic
import hol_set_sources as sets
from linux_job import exclusive_json, sha

CLOUD = Path(__file__).resolve().parent
ROW = CLOUD.parents[1] / 'hol-light/source_cached_instantiation_cache.ml'
ROW_SHA = 'd7cd669e153e24e7e6399d55ca1b87b9007d40587c0a1e23c3f0ab3c84fabced'
BEFORE = """open Hol_fast;;
let ax = axioms() and rw = basic_rewrites() and ty = types();;
let defs = definitions() and consts = constants();;
"""
TEST = """open Hol_fast;;
open Hol_knot_sets;;
open Hol_knot_cache_arithmetic;;
open Sets_before;;
let () =
  if ax <> axioms() || rw <> basic_rewrites() || ty <> types()
  then failwith "changed axioms, rewrites or type constructors";;
let check name th =
  if hyp th <> [] || frees(concl th) <> [] then failwith name;
  Printf.printf "CHECKED %s\\n%!" name;;
"""


def prepare(root):
    pins, helper, _ = arithmetic.prepare(root, False)
    pins[str(Path(__file__).resolve())] = sha(__file__)
    manifest, source = sets.prepare(pins)
    extra = CLOUD / 'hol_knot_cache_arithmetic.ml'
    cache = extra.read_bytes()
    pins[str(extra)] = sets.digest(cache)
    row = ROW.read_bytes()
    if sets.digest(row) != ROW_SHA:
        raise ValueError('changed cache source')
    pins[str(ROW)] = ROW_SHA
    sites = re.findall(r'\bARITH_RULE\s*`([^`]+)`', row.decode())
    if len(sites) != 5:
        raise ValueError('unexpected row 111 arithmetic sites')
    test = TEST
    names = [r['local_name'] for r in manifest['expected_exact_exports']] + ['MAX_LE']
    for name in names:
        test += f'let () = check "{name}" {name};;\n'
    for i, term in enumerate(sites):
        test += f'let () = check "SITE_{i}" (GEN_ALL (ARITH_RULE `{term}`));;\n'
    heads = ';'.join(map(json.dumps, manifest['expected_new_constants']))
    test += f"""let () =
  if rev (map fst (subtract (constants()) consts)) <> [{heads}] ||
     length (definitions()) <> length defs + 27
  then failwith "unexpected set registrations";;
let () = print_endline "SETS_END";;
"""
    units = dict(hol_knot_arithmetic=helper, sets_before=BEFORE.encode(),
                 hol_knot_sets=source, hol_knot_cache_arithmetic=cache, diagnose=test.encode())
    return manifest, pins, units


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root', type=Path, default=CLOUD.parents[2] / '.proof-native')
    parser.add_argument('--execute', action='store_true')
    args = parser.parse_args()
    root = args.proof_root.resolve(strict=True)
    manifest, pins, units = prepare(root)
    print('Prepared sets.ml, 7 set lemmas, MAX_LE and 5 arithmetic sites.', flush=True)
    if not args.execute:
        return
    directory = root / 'hol-sets-diagnostics'
    directory.mkdir(exist_ok=True)
    build = Path(tempfile.mkdtemp(dir=directory))
    print(build, flush=True)
    for name in ('home', 'tmp'):
        (build / name).mkdir()
    for name, data in units.items():
        path = build / (name + '.ml')
        path.write_bytes(data)
        pins[str(path)] = sets.digest(data)
    exclusive_json(build / 'trial.json', manifest)
    lines = arithmetic.run_trial(root, build, pins, list(units))
    if lines[-1:] != ['SETS_END'] or sum(s.startswith('CHECKED ') for s in lines) != 13:
        raise SystemExit('incomplete set or arithmetic diagnostic')
    print('Isolated trial passed. The extension needs a full replay and registration audit.')


if __name__ == '__main__':
    main()
