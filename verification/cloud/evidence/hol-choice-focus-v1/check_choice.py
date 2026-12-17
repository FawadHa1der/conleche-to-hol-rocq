#!/usr/bin/env python3
"""Private fast v5 diagnostic. Default to source checks only. Run or check NAME locally.

By default replay through the 416-export foundation and try 153. With --all,
link and replay through remaining100_ledger and diagnose 153-156. No dynamic
module initialization, checkpoint, theorem serialization, or registration.
"""
import argparse
import json
from pathlib import Path
import re
import shutil
import sys
import traceback
sys.dont_write_bytecode = True
from diagnose_tail import (HERE, PRIOR, V5, PLAN_SHA, FLAGS, ext, src, s2, knot, rewrite,
                           slot, require, trace, digest, encode)

# Trace the immediate output of each THENL left operand without applying any
# tactic twice. pa_j maps THENL to thenl_. Use the kernel's normal combinator.
TRACE = r'''
let thenl_ tac branches goal =
  let observed g =
    let (_,goals,_) as result = tac g in
    Printf.printf "\nCHOICE_THENL goals=%d branches=%d\n%!" (List.length goals) (List.length branches);
    if goals <> [] && List.length goals <> List.length branches then
      (List.iter print_goal goals; Format.pp_print_flush Format.std_formatter ());
    result in
  Hol_fast.thenl_ observed branches goal;;
'''
START = r'''
let diagnostic_axioms = axioms ();;
let diagnostic_rules = basic_rewrites ();;
let diagnostic_types = types ();;
let diagnostic_constants = constants ();;
let diagnostic_definitions = definitions ();;
let diagnostic_check k tm result =
  match result with
  | None -> ()
  | Some th ->
      if hyp th <> [] || frees (concl th) <> [] || not (aconv tm (concl th))
      then failwith ("unexpected conclusion " ^ k);
      Printf.printf "\nCHOICE_CHECK %s\n%!" k;;
'''
FIX = [('CONJ_TAC THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN',
        'CONJ_TAC THEN (X_GEN_TAC `a:V` THEN DISCH_TAC THEN'),
       ('ASM_SIMP_TAC[SOURCE_TRUTH_ISTY; ST_MEM_TRUTHVAL] THEN EXISTS_TAC `a:V` THEN ASM_REWRITE_TAC[];',
        'ASM_SIMP_TAC[SOURCE_TRUTH_ISTY; ST_MEM_TRUTHVAL] THEN EXISTS_TAC `a:V` THEN ASM_REWRITE_TAC[]);')]


def assemble(all_rows, repair):
    plan = json.loads(ext.checked_bytes(V5 / 'knot-plan.json', PLAN_SHA))
    files = {r['unit'].lower() + '.ml': (V5 / (r['unit'].lower()+'.ml')).read_bytes()
             for r in plan['ordered_sources'][34:]}
    files[ext.AUDITOR.lower() + '.ml'] = knot.render(plan, 'NEXT_')
    names = rewrite(plan, files)
    rows = plan['ordered_sources'][42:46 if all_rows else 43]
    owners = [r['unit'] for r in rows]
    names = {k:n for k,n in names.items() if n.split('.')[0] in owners}
    require(len(names) == (24 if all_rows else 3), 'wrong focus')
    pins = {str(V5 / 'knot-plan.json'): PLAN_SHA}
    for f in [Path(__file__).resolve(), HERE / 'diagnose_tail.py', Path(ext.__file__),
              Path(src.__file__), Path(knot.__file__), Path(s2.__file__), Path(ext.predecessor.__file__)]:
        pins[str(f)] = ext.sha(f)
    units = {}
    quotes = {e['name']:e['quotation'] for e in plan['expected_exact_exports']}
    for row in rows:
        u = row['unit']
        filename = u.lower() + '.ml'
        source = row['source']
        pins[str(V5 / filename)] = source.get('staged_sha256', source['sha256'])
        text = files[filename].decode()
        if u == owners[0] and repair:
            for old, new in FIX:
                require(text.count(old) == 1, 'ambiguous 153 repair')
                text = text.replace(old, new)
            require(src.QUOTED.findall(text) == src.QUOTED.findall(files[filename].decode()),
                    'changed 153 quotes')
        pre = 'open Hol_fast;;\n'
        if not all_rows:
            pre += 'open Checker_foundation;;\n'
            for file, a, b in [('source_logic_values.ml',25,30), ('source_propext_values.ml',22,22)]:
                path = src.ROOT / 'hol-light' / file
                data = src.read(path, plan['inputs'][str(path)], pins).decode()
                pre += ''.join(data.splitlines(True)[a-1:b])
            require([q[0] for q in src.QUOTED.findall(pre)] ==
                    ['SOURCE_TRUTH_TYPEU', 'SOURCE_TRUTH_ISTY'] and 'let sp_apply ' in pre,
                    'unexpected prerequisite slice')
            opens = 'open Con_leche;;\nopen Source_logic_values;;\nopen Source_propext_values;;\n'
            require(text.count(opens) == 1, 'changed 153 provider list')
            text = text.replace(opens, '')
        pre += TRACE
        if u == owners[0]:
            pre += START
        else:
            pre += 'open ' + owners[0] + ';;\n'
        pre += f'let () = Printf.printf "\\nCHOICE_OPEN {u}\\n%!";;\n'
        post = '\n'
        for k, fq in names.items():
            if fq.split('.')[0] == u:
                post += 'let () = diagnostic_check "' + k + '" ' + chr(96) + quotes[fq] + chr(96) + ' ' + slot(k) + ';;\n'
        post += f'let () = Printf.printf "\\nCHOICE_CLOSE {u}\\n%!";;\n'
        if u == owners[-1]:
            n = sum(len(r['declaration_bindings']) for r in rows)
            post += f'''
let () =
  if axioms () <> diagnostic_axioms || basic_rewrites () <> diagnostic_rules
     || types () <> diagnostic_types || List.length (constants ()) <> List.length diagnostic_constants + {n}
     || List.length (definitions ()) <> List.length diagnostic_definitions + {n}
  then failwith "unexpected diagnostic registry delta";
  Printf.printf "\\nCHOICE_DONE\\n%!";;
'''
        units[filename] = (pre + text + post).encode()
    return pins, units, names


def recipe(build, all_rows, pins, files):
    """Reuse only pinned .cmo/.cmi inputs. All original initializers run from scratch."""
    root, sha = PRIOR
    prior = root / 'knot-result.json'
    accepted = json.loads(ext.checked_bytes(prior, sha))
    pins[str(prior)] = sha
    link, = [j['command'] for j in accepted['commands'] if j['label'] == 'link']
    arith, = [j['command'] for j in accepted['commands'] if j['label'] == 'compile_Hol_knot_arithmetic']
    env = [arg.replace(str(root), str(build)) for arg in link[:12]]
    ocaml = Path(link[12])
    lib = ocaml.parents[1] / 'lib'
    objects = [Path(x) for x in link if x.endswith('.cmo')]
    end = 'remaining100_ledger' if all_rows else 'foundation_ledger'
    last, = [i for i, x in enumerate(objects) if x.stem == end]
    objects = objects[:last+1]
    require(len(objects) == (375 if all_rows else 24), 'unexpected object count ' + str(len(objects)))
    dirs = [lib / 'ocaml', lib / 'ocaml/unix', lib / 'zarith', lib / 'ocaml/dynlink',
            *dict.fromkeys(p.parent for p in objects)]
    search = {*dirs, lib / 'camlp5', lib / 'stublibs', lib / 'ocaml/stublibs', build}
    tools = [Path('/usr/bin/env'), Path('/bin/sh'), ocaml, ocaml.parent / 'camlp5r',
             ocaml.parent / 'ocamlrun']
    aliases = {p:p.resolve(strict=True) for p in tools}
    allowed = accepted['inputs']
    for p, h in allowed.items():
        path = Path(p)
        if path.parent in search and (path.suffix in ('.cmi','.cmo','.so','.cma') or path.name == 'ld.conf'):
            pins[p] = h
    for path in [*aliases.values(), *objects, *(x.with_suffix('.cmi') for x in objects)]:
        pins[str(path)] = allowed[str(path)]
    ext.bind(pins, {Path(k):v for k,v in pins.items()})
    for path in (s2.CLOUD / 'linux_job.py', s2.CLOUD / 'hol_evidence.py'):
        ext.bind(pins, {path:s2.PINS[path]})
    command = env + [str(ocaml), '-g', '-w', '-a']
    for directory in dirs:
        command += ['-I', str(directory)]
    command += ['-pp', arith[arith.index('-pp') + 1], 'unix.cma', 'zarith.cma',
                str(lib / 'ocaml/dynlink/dynlink.cma'), *map(str, objects),
                *files, '-o', 'focus.byte']
    outputs = [str(build / (name[:-3] + suffix)) for name in files for suffix in ('.cmi','.cmo')]
    binary = str(build / 'focus.byte')
    execute = env + [str(ocaml.parent / 'ocamlrun'), '-b', binary]
    return [dict(label='compile_link', command=command, outputs=outputs+[binary], seconds=120),
            dict(label='focus', command=execute, outputs=[], seconds=1200 if all_rows else 240)], search, aliases


def verify(lines, names, all_rows):
    mark = 'CLOUD_REMAINING100_PASS ' if all_rows else 'CLOUD_FOUNDATION_PASS exports=416 '
    observed = [x for x in lines if x.startswith(('TAIL_', 'CHOICE_', mark))]
    require(observed and observed[0].startswith(mark) and observed[-1] == 'CHOICE_DONE'
            and sum(x.startswith(mark) for x in observed) == 1 and observed.count('CHOICE_DONE') == 1,
            'missing predecessor or incomplete diagnostic')
    converted = [x.replace('CHOICE_OPEN ', 'NEXT_LOADING\t').replace('CHOICE_CLOSE ', 'NEXT_UNITS\t')
                 for x in observed]
    status, errors = trace(names, converted)
    require([x for x in observed if x.startswith('CHOICE_CHECK ')] ==
            ['CHOICE_CHECK ' + k for k, v in status.items() if v == 'ok'],
            'missing conclusion checks')
    return {'states': status, 'failures': errors}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all', action='store_true')
    parser.add_argument('--repair', action='store_true')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--execute', metavar='NAME')
    group.add_argument('--check', metavar='NAME')
    args = parser.parse_args()
    pins, files, names = assemble(args.all, args.repair)
    summary = {**FLAGS, 'all': args.all, 'repair': args.repair, 'slots':names}
    print(json.dumps({**FLAGS, 'rows':len(files), 'repair':args.repair, 'targets':len(names)}), flush=True)
    if args.check is None and args.execute is None:
        return 0
    name = args.check if args.check is not None else args.execute
    require(re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_-]*',name), 'simple name required')
    build = HERE / name
    require(build.resolve() == build and build.exists() == bool(args.check), 'wrong build path')
    jobs, search, aliases = recipe(build, args.all, pins, files)
    result_path = build / 'focus-result.json'
    manifest = {**summary, 'status':'incomplete', 'inputs':pins, 'commands':[]}
    if args.check:
        manifest = json.loads(result_path.read_bytes())
        require(all(manifest[k] == v for k, v in summary.items()) and manifest['status'] == 'diagnostic_only',
                'wrong focus request')
    else:
        build.mkdir()
    try:
        if not args.check:
            for d in ('runtime-home','runtime-tmp'):
                (build / d).mkdir()
        for filename, content in {**files, 'focus-plan.json':encode(summary)}.items():
            path = build / filename
            if not args.check:
                with path.open('xb') as out:
                    out.write(content)
            require(not path.is_symlink() and path.read_bytes() == content, 'wrong source ' + filename)
            pins[str(path)] = digest(content)
        initial = pins.copy()
        if not args.check:
            for job in jobs:
                s2.check_search(search, aliases, pins)
                # Only the 24-object diagnostic uses the small output budget.
                # The 375-object run and all full replays keep the larger reserve.
                require(shutil.disk_usage(build).free >= (8 if args.all else 2) * knot.GIB, 'disk headroom')
                attempt, receipt = knot.run(job['command'],build,build/'evidence',list(pins),
                                            job['outputs'],job['seconds'],knot.GIB,7*knot.GIB)
                manifest['commands'].append(knot.hol_evidence.command_record(job['label'],attempt,receipt))
                print(job['label'], attempt, receipt['status'], flush=True)
                require(receipt['status'] == 'command_passed_not_proof_accepted'
                        and receipt['inputs'] == pins, 'failed command or changed inputs')
                pins.update(receipt['outputs'])
        logs = ext.predecessor.check_commands(build, jobs, manifest['commands'], initial)
        require(initial == manifest['inputs'], 'changed input map')
        s2.check_search(search, aliases, initial)
        report = verify(logs[-1].read_text().splitlines(), names, args.all)
        if args.check:
            require(manifest['observations'] == report, 'different diagnosis')
        else:
            manifest.update(status='diagnostic_only', observations=report)
        print(json.dumps(report, indent=2), flush=True)
        return 2 if report['failures'] else 0
    except BaseException:
        manifest['exception'] = traceback.format_exc()
        raise
    finally:
        if not args.check:
            knot.exclusive_json(result_path, manifest)


if __name__ == '__main__':
    sys.exit(main())

