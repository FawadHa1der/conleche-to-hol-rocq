#!/usr/bin/env python3
"""Diagnostic only. Reinitialize the reviewed 375 static objects, then try 153-166.

No arguments check only pinned sources, object names and dependency coverage.
--execute NAME uses a fresh local build, --check NAME audits its command chain.
Both return 2 for a complete trace with failures. There is no acceptance mode.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import traceback

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
HELPERS = {
    HERE / 'check_choice.py': 'e51362e2e30c949f134014e1746010fecf9d082f508c280c123033a078371755',
    HERE / 'diagnose_tail.py': '31eaa83a52f144abca5ec6104557bbec1a3edd8dde438563463d4d234243cd2e',
}
for path, expected in HELPERS.items():
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError('changed diagnostic helper ' + str(path))
import check_choice as choice
from diagnose_tail import (EDGES, FLAGS, PLAN_SHA, PRIOR, V5, digest, encode, ext, knot,
                           require, rewrite, s2, slot, src)

EXTRA = {157: ['Source_context'], 165: ['Source_context']}
COUNTS = [3, 7, 9, 5, 7, 6, 6, 2, 3, 2, 1, 1, 4, 2]
GROUPED_SHA = 'fa92de963eba53388add71a81f1522e092c58477cccd0072cc46f993de7b7715'


def base_units(pins):
    root, expected = PRIOR
    prior = json.loads(src.read(root / 'knot-result.json', expected, pins))
    link, = [j['command'] for j in prior['commands'] if j['label'] == 'link']
    order = [Path(x).stem.capitalize() for x in link if x.endswith('.cmo')][:375]
    require(len(order) == len(set(order)) == 375 and order[-1] == 'Remaining100_ledger',
            'wrong static prefix')
    return set(order)


def grouped(text):
    """Exactly the previously tested two-parenthesis change inside 153.2."""
    original = text
    for old, new in choice.FIX:
        require(text.count(old) == 1 and new not in text, 'unexpected 153.2 tactic')
        text = text.replace(old, new)
    require(src.QUOTED.findall(text) == src.QUOTED.findall(original), 'changed grouped quotations')
    return text


def assemble():
    require(Path(choice.__file__).resolve() == HERE / 'check_choice.py'
            and Path(sys.modules['diagnose_tail'].__file__).resolve() == HERE / 'diagnose_tail.py',
            'wrong diagnostic modules')
    pins = {str(p):h for p,h in HELPERS.items()}
    for p in map(Path, (__file__, ext.__file__, src.__file__, knot.__file__,
                        s2.__file__, ext.predecessor.__file__)):
        pins[str(p.resolve())] = ext.sha(p)
    plan = json.loads(src.read(V5 / 'knot-plan.json', PLAN_SHA, pins))
    available = base_units(pins)
    files = {}
    for row in plan['ordered_sources'][34:]:
        f = row['unit'].lower() + '.ml'
        source = row['source']
        files[f] = src.read(V5 / f, source.get('staged_sha256', source['sha256']), pins)
    f = 'source_choice_values.ml'
    require(digest(grouped(files[f].decode()).encode()) == GROUPED_SHA, 'wrong staged 153 body')
    files[ext.AUDITOR.lower() + '.ml'] = knot.render(plan, 'NEXT_')
    pins[str(knot.TEMPLATE)] = knot.PINS[knot.TEMPLATE]
    all_names = rewrite(plan, files)
    rows = plan['ordered_sources'][42:]
    require([r['order'] for r in rows] == list(range(153,167))
            and [len(r['expected_exports']) for r in rows] == COUNTS, 'wrong row or proof counts')
    names = {k:n for k,n in all_names.items() if int(k[:3]) >= 153}
    require(len(names) == 58 and list(names.values()) == [n for r in rows for n in r['expected_exports']],
            'wrong proof order')
    edges = {k:EDGES[k] for k in names if k in EDGES}
    require(len(edges) == 29 and sum(map(len, edges.values())) == 67
            and all(p in names for xs in edges.values() for p in xs), 'incomplete diagnostic DAG')
    decls = [d for r in rows for d in r['declaration_bindings']]
    registrations = [e for e in plan['expected_exact_declaration_bindings'] if e['name'] in decls]
    heads = [e['head'] for e in registrations]
    require([e['name'] for e in registrations] == decls and len(set(heads)) == len(heads) == 10
            and all(e['kind'] == 'new_definition' for e in registrations), 'wrong declarations')
    quotes = {e['name']:e['quotation'] for e in plan['expected_exact_exports']}
    units, visibility = {}, {}
    for row in rows:
        u, i = row['unit'], row['order']
        filename = u.lower() + '.ml'
        body = files[filename].decode()
        deps = row['dependencies']
        extra = plan['interface_plan']['source_visibility_candidates'][u]['candidate_additional_opens']
        implicit = deps['compiler_implicit_opens']
        explicit = re.findall(r'^open (\w+);;', body, re.M)
        require(implicit == ['Hol_fast','Con_leche'] and extra == EXTRA.get(i, [])
                and explicit == deps['current_source_open_order'], 'unexpected opens ' + u)
        needed = set(implicit + extra + explicit + row['dependency_units'] + deps['required_initializers'])
        missing = {x for x in needed if not x.startswith('Stdlib')} - available
        require(not missing and u not in available, 'missing or duplicate provider ' + u + str(missing))
        visibility[u] = implicit + extra + explicit
        available.add(u)
        # Use the same implicit opens as the production compiler, followed by
        # the untouched original source opens. No extra theorem imports.
        pre = ''.join('open ' + unit + ';;\n' for unit in implicit + extra)
        pre += choice.TRACE
        if i == 153:
            body = grouped(body)
            pre += choice.START
        pre += f'let () = Printf.printf "\\nCHOICE_OPEN {u}\\n%!";;\n'
        ref = '' if i == 153 else 'Source_choice_values.'
        post = '\n'
        for k, fq in names.items():
            if fq.split('.')[0] == u:
                post += ('let () = ' + ref + 'diagnostic_check "' + k + '" ' +
                         chr(96) + quotes[fq] + chr(96) + ' ' + slot(k) + ';;\n')
        post += f'let () = Printf.printf "\\nCHOICE_CLOSE {u}\\n%!";;\n'
        if i == 166:
            # New definitions and constants are prepended by the HOL kernel.
            reverse_heads = ';'.join(json.dumps(h) for h in reversed(heads))
            post += f'''
let () =
  let rec split_focus n xs =
    if n = 0 then [],xs else
    match xs with
      | [] -> failwith "truncated registry"
      | x::tail -> let front,back = split_focus (n-1) tail in x::front,back in
  let cs,oldcs = split_focus 10 (constants ()) in
  let ds,oldds = split_focus 10 (definitions ()) in
  if axioms () <> Source_choice_values.diagnostic_axioms ||
     basic_rewrites () <> Source_choice_values.diagnostic_rules ||
     types () <> Source_choice_values.diagnostic_types ||
     oldcs <> Source_choice_values.diagnostic_constants ||
     oldds <> Source_choice_values.diagnostic_definitions ||
     List.map fst cs <> [{reverse_heads}] ||
     List.map (fun th -> dest_const (lhs (concl th))) ds <> cs ||
     List.exists (fun th -> hyp th <> [] || frees (concl th) <> []) ds
  then failwith "unexpected diagnostic registry delta";
  Printf.printf "\\nCHOICE_DONE\\n%!";;
'''
        require(body.count('TAIL_TRY ') == post.count('diagnostic_check "') == COUNTS[i-153],
                'incomplete instrumentation ' + u)
        units[filename] = (pre + body + post).encode()
    summary = {**FLAGS, 'slots': names, 'dependencies': edges, 'declarations': decls,
               'visibility':visibility, 'repair': True, 'staged_153_sha256':GROUPED_SHA,
               'v5_plan_sha256':PLAN_SHA, 'prefix_objects':375, 'first':153, 'last':166}
    return pins, units, summary


def audit(lines, names):
    report = choice.verify(lines, names, True)
    require(len(report['states']) == 58 and list(report['states']) == list(names),
            'incomplete 58-proof trace')
    require(not any('Fatal error:' in x or 'Error in included file' in x or 'Exception:' in x
                    for x in lines), 'unexpected runtime failure')
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--execute', metavar='NAME')
    group.add_argument('--check', metavar='NAME')
    args = parser.parse_args()
    pins, files, summary = assemble()
    names = summary['slots']
    print(json.dumps({**FLAGS, 'rows':len(files), 'repair':True, 'targets':len(names),
                      'declarations':len(summary['declarations']), 'prefix_objects':375}), flush=True)
    if args.check is None and args.execute is None:
        return 0
    name = args.check if args.check is not None else args.execute
    require(re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_-]*',name), 'simple name required')
    build = HERE / name
    require(build.resolve() == build and build.exists() == bool(args.check), 'wrong build path')
    jobs, search, aliases = choice.recipe(build, True, pins, files)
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
                require(shutil.disk_usage(build).free >= 8 * knot.GIB, 'disk headroom')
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
        report = audit(logs[-1].read_text().splitlines(), names)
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


