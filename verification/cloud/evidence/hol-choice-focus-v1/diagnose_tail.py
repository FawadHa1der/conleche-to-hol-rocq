#!/usr/bin/env python3
"""Strictly diagnostic v5 HOL suffix. Never generates a knot result or component review.

Without flags check the pinned 22 sources and synthetic traces only. With --execute NAME,
rebuild through row 144 once, then independently try 95 v5 proofs in dependency order.
With --check NAME, regenerate inputs and audit an existing run. Both operate here only.
Exit 2 after a fully audited diagnostic containing any failed/blocked proofs.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import time
import traceback

sys.dont_write_bytecode = True
sys.setrecursionlimit(10000)
HERE = Path(__file__).resolve().parent
sys.path.insert(0, '/workspace/conleche-to-hol-rocq/verification/cloud')
import hol_knot_extension as ext
from hol_knot_extension import knot, require, s2

src = knot.sources
V5 = HERE.parent / 'hol-rows-111-166-v5'
PLAN_SHA = '4bd40dad84ed174791a5039ba05526fcf04ca8856f1934c8d40a54ab6e28c0ba'
PRIOR = (HERE.parent / 'hol-linux-knot-65-110-v9',
         'a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9')
FLAGS = dict(diagnostic_only=True, proof_acceptance=False, full_port_complete=False,
             eligible_for_registration=False)
BIND_HELPER = 'source_actual_constant_fuel_bind_tac'
HELPERS = {147: 'source_actual_sum_tele_cases_tac', 152: BIND_HELPER,
           154: 'source_axiom_read_rewrites'}
# Nonempty dependency lists, in source order. All other v5 proof slots are roots.
EDGES = {k: xs for k, *xs in [line.split() for line in """
145.3 145.1
145.4 145.2
145.5 145.4
145.6 145.4
146.4 146.1 146.2 146.3
147.4 145.3 146.1 146.4 147.1
147.5 147.2 147.3 147.4
147.6 146.1 147.1 147.2
147.7 145.3 147.1 147.5 147.6
149.2 149.1
149.3 149.1
149.4 149.3
150.2 150.1
150.3 149.2 149.4 150.2
151.3 150.2 151.1 151.2
151.4 149.2 149.4 151.3
152.2 147.1 147.6 152.1
152.3 152.2
152.4 147.7 152.2 152.3
152.5 152.1
152.6 151.1 152.5
152.7 152.1 152.5
152.8 148.1 152.5 152.6 152.7
153.2 153.1
153.3 153.2
155.2 154.1 154.2 154.3 155.1
155.3 154.1 154.4 155.1
155.4 154.1 154.5 155.1
155.5 154.1 154.6 155.1
155.7 154.1 155.6
155.8 155.2 155.3 155.7
155.9 153.3 154.7 155.4 155.5
156.5 156.1 156.2 156.3 156.4
157.4 157.2
157.5 157.3 157.4
157.6 156.5 157.1 157.5
157.7 157.6
158.3 158.2
158.4 154.1 155.6 157.1 158.1
158.5 158.3 158.4
158.6 158.5
159.3 159.2
159.6 157.1 157.3 157.7 159.1 159.3 159.4 159.5
160.2 159.1
161.2 159.1 161.1
161.3 161.2
162.2 161.3 162.1
163.1 160.1 160.2 161.3 162.2
164.1 163.1
165.3 165.2
165.4 165.3
166.2 164.1 165.3 166.1
""".strip().splitlines()]}


def encode(data):
    return (json.dumps(data, indent=2, sort_keys=True) + '\n').encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def slot(key):
    return 'tail_result_' + key.replace('.', '_')


def guarded_proof(key, block, deps, helper, names):
    """Adapt diagnose_core.guarded_proof. Only the exact pinned prove RHS may fail."""
    unit, name = names[key].split('.')
    out = ['let ' + slot(key) + ' =']
    if deps:
        refs, pats = [], []
        for parent in deps:
            owner, local = names[parent].split('.')
            refs.append(('' if unit == owner else owner + '.') + slot(parent))
            pats.append('Some ' + local)
        out.extend(['  match (' + ', '.join(refs) + ') with',
                    '  | (' + ', '.join(pats) + ') ->'])
    out.append('    (')
    if helper:
        out.append(helper[:-2] + ' in')
    out.extend([f'    Printf.printf "\\nTAIL_TRY {key}\\n%!";',
                '    let answer_tail = try',
                block[:-2] + ' in Some ' + name,
                '    with Failure message ->',
                f'      Printf.printf "\\nTAIL_FAIL {key} %S\\n%!" message; None in',
                '    match answer_tail with',
                '    | None -> None',
                '    | Some th ->',
                '      if hyp th <> [] || frees (concl th) <> [] then',
                f'        failwith "nonclosed diagnostic proof {key}";',
                f'      Printf.printf "\\nTAIL_OK {key}\\n%!"; Some th)'])
    if deps:
        out.append(f'  | _ -> Printf.printf "\\nTAIL_BLOCKED {key}\\n%!"; None')
    return '\n'.join(out) + ';;'


def rewrite(plan, files):
    """Pinned bytes only. Preserve declarations, opens, helpers and closedness checks."""
    require(digest(encode(plan)) == PLAN_SHA, 'expected precisely the v5 source plan')
    rows = plan['ordered_sources'][34:]
    require([r['order'] for r in rows] == list(range(145, 167)), 'wrong scope')
    names = {f"{r['order']}.{i}": n for r in rows for i, n in enumerate(r['expected_exports'], 1)}
    local = {n.split('.')[1]: key for key, n in names.items()}
    exports = {e['name']: e['quotation'] for e in plan['expected_exact_exports']}
    decls = {e['name']: e['quotation'] for e in plan['expected_exact_declaration_bindings']}
    require(len(local) == len(names) == 95 and len(exports) == 320 and len(decls) == 154
            and list(names.values()) == list(exports)[-95:], 'wrong v5 exports or aliases')
    active, declarations, seen_helpers, helper_users = [], [], {}, []
    arrays = {a['array'] for r in rows for a in r['original_export_arrays']}
    for row in rows:
        order, u, source = row['order'], row['unit'], row['source']
        filename = u.lower() + '.ml'
        data = files[filename]
        require(not row['type_bindings'] and digest(data) == source.get('staged_sha256', source['sha256']),
                'unreviewed v5 source ' + u)
        text = data.decode()
        _, plain = src.source_text(data, u)
        array, = row['original_export_arrays']
        header, after = text.split('let ' + array['array'] + '=' if 'let ' + array['array'] + '=' in text
                                   else 'let ' + array['array'] + ' =')
        _, check, end = after.split(';;')
        require(not end.strip() and re.match(r'\s*let\s*\(\)\s*=\s*List.iter', check)
                and text.count(';;') == plain.count(';;'), 'unexpected trailer ' + u)
        proofs, defs, parts, pos, helper = [], [], [], 0, None
        for m in re.finditer('^let ', header, re.M):
            start = m.start()
            require(start >= pos, 'nested top-level binding ' + u)
            parts.append(header[pos:start])
            pos = header.index(';;', start) + 2
            block = header[start:pos]
            q = src.QUOTED.match(block)
            actual = src.LITERAL.sub(' ', block)
            refs = set(re.findall(src.IDENT, actual))
            require(not arrays.intersection(refs), 'unexpected export array dependency')
            if not q:
                name = src.BINDING.match(block)[1]
                require(name == HELPERS.get(order) and order not in seen_helpers
                        and {local[n] for n in refs if n in local} ==
                        ({'152.1'} if order == 152 else set()), 'unexpected helper ' + name)
                seen_helpers[order] = name
                if name == BIND_HELPER:
                    helper = block
                else:
                    parts.append(block)
                continue
            fq = u + '.' + q[1]
            if not q[2].startswith('prove'):
                require(q[2].split()[0] in ('new_definition', 'new_recursive_definition')
                        and decls[fq] == q[3] and not refs.intersection(local), 'changed declaration ' + fq)
                defs.append(fq)
                parts.append(block)
                continue
            key = local[q[1]]
            body = src.LITERAL.sub(' ', block[q.end():])
            require(names[key] == fq and exports[fq] == q[3] and key not in active
                    and not re.search(r'\b(?:new_\w+|define\w*|set_\w+|mk_thm|override\w*|ref|'
                                      r'print\w*|load\w*|prove|Sys|Obj|Dynlink)\b|:=|<-', body)
                    and set(re.findall(r'\b\w+\.\w+', body)) <= {'List.fold_left', 'List.nth'},
                    'unreviewed proof form ' + fq)
            refs = set(re.findall(src.IDENT, body))
            needs_helper = BIND_HELPER in refs
            if needs_helper:
                require(helper is not None, 'missing helper ' + fq)
                helper_users.append(key)
                refs.add(names['152.1'].split('.')[1])
            deps = [k for n, k in local.items() if n in refs]
            require(deps == EDGES.get(key, []) and all(
                k in active and names[k].split('.')[0] in [u, *row['dependency_units']]
                for k in deps), 'wrong dependencies ' + fq + ' ' + str(deps))
            parts.append(guarded_proof(key, block, deps, helper if needs_helper else None, names))
            active.append(key)
            proofs.append(q[1])
        require(proofs == array['named_exports'] and defs == row['declaration_bindings'], 'coverage ' + u)
        declarations.extend(defs)
        parts.append(header[pos:])
        parts.append('let ' + array['array'] + ' = List.filter_map (fun (n,r) -> '
                     'match r with Some th -> Some (n,th) | None -> None) [\n')
        parts.append(';\n'.join(f'  ("{name}",{slot(local[name])})' for name in proofs))
        parts.append('];;' + check + ';;' + end)
        new = ''.join(parts)
        require(src.QUOTED.findall(new) == src.QUOTED.findall(text)
                and new.count('TAIL_TRY ') == len(proofs)
                and len(re.findall(r'\bprove\b', src.LITERAL.sub(' ', new))) == len(proofs),
                'changed proof or quotation coverage ' + u)
        files[filename] = new.encode()
    require(active == list(names) and set(EDGES) <= set(active)
            and len(declarations) == 22 and len(set(declarations)) == 22 and seen_helpers == HELPERS
            and helper_users == ['152.2', '152.5', '152.7'], 'incomplete guard coverage')
    # Keep the observer's exact ordered comparison and all declarations. The Python
    # checker independently computes missing names from the trace and dependency DAG.
    observer = ext.AUDITOR.lower() + '.ml'
    old = files[observer].decode()
    anchor = 'let () =\n  if List.map fst actual_exports'
    require(old.count(anchor) == 1 and files[observer] == knot.render(plan, 'NEXT_'), 'changed auditor')
    slots = ';\n'.join(f'  ("{n}",{n.split(".")[0]}.{slot(k)})' for k, n in names.items())
    before = ('let tail_missing = List.filter_map (fun (n,r) -> match r with\n'
              '  | None -> Some n | Some _ -> None) [\n' + slots + ']\n'
              'let expected_exports = List.filter (fun (n,_) ->\n'
              '  not (List.mem n tail_missing)) expected_exports\n')
    files[observer] = old.replace(anchor, before + anchor).encode()
    return names

def static():
    plan = json.loads(ext.checked_bytes(V5 / 'knot-plan.json', PLAN_SHA))
    files = {r['unit'].lower() + '.ml': (V5 / (r['unit'].lower() + '.ml')).read_bytes()
             for r in plan['ordered_sources'][34:]}
    files[ext.AUDITOR.lower() + '.ml'] = knot.render(plan, 'NEXT_')
    return rewrite(plan, files)


def trace(names, lines):
    """Check complete in-module, one-pass order and exact blocking, including roots."""
    targets = {n.split('.')[0] for n in names.values()}
    events = []
    for line in lines:
        if line.startswith('TAIL_'):
            events.append(line)
        elif line.startswith(('NEXT_LOADING\t', 'NEXT_UNITS\t')):
            tag, unit, *_ = line.split('\t')
            if unit in targets:
                events.append(tag + ' ' + unit)
    def expect(line):
        require(events and events.pop(0) == line, 'wrong or missing event ' + line)
    status, failures = {}, {}
    for unit in dict.fromkeys(n.split('.')[0] for n in names.values()):
        expect('NEXT_LOADING ' + unit)
        for k, n in names.items():
            if n.split('.')[0] != unit:
                continue
            if any(status[parent] != 'ok' for parent in EDGES.get(k, [])):
                expect('TAIL_BLOCKED ' + k)
                status[k] = 'blocked'
                continue
            expect('TAIL_TRY ' + k)
            require(events, 'missing outcome ' + k)
            result = events.pop(0)
            if result == 'TAIL_OK ' + k:
                status[k] = 'ok'
            else:
                p = 'TAIL_FAIL ' + k + ' '
                require(result.startswith(p) and re.fullmatch(r'"(?:[^"\\\n\r]|\\.)*"', result[len(p):]),
                        'wrong failure event ' + k)
                status[k] = 'failed'
                failures[k] = result[len(p):]
        expect('NEXT_UNITS ' + unit)
    require(not events and list(status) == list(names), 'unexpected trailing or missing proof events')
    return status, failures


def fixtures(names):
    """Positive fixture and trace rejection probes. Does not start HOL."""
    def fake(faults):
        missing, lines = set(), []
        for u in dict.fromkeys(n.split('.')[0] for n in names.values()):
            lines.append('NEXT_LOADING\t' + u)
            for k, n in names.items():
                if n.split('.')[0] != u:
                    continue
                if set(EDGES.get(k, [])) & missing:
                    lines.append('TAIL_BLOCKED ' + k)
                    missing.add(k)
                else:
                    lines.append('TAIL_TRY ' + k)
                    if k in faults:
                        lines.append('TAIL_FAIL ' + k + ' "mock failure"')
                        missing.add(k)
                    else:
                        lines.append('TAIL_OK ' + k)
            lines.append('NEXT_UNITS\t' + u)
        return lines
    good = fake(set())
    require(set(trace(names, good)[0].values()) == {'ok'}, 'clean trace')
    faults = {'145.1', '152.1', '154.1'}
    mixed = fake(faults)
    status, failed = trace(names, mixed)
    require(set(failed) == faults and all(status[k] == 'blocked' for k in
            ('145.3', '147.4', '152.2', '152.5', '152.7', '155.2'))
            and status['145.2'] == status['146.4'] == status['165.4'] == 'ok',
            'wrong fixture propagation')
    for bad in [good[1:], good[0:2] + good[1:], good + ['TAIL_EXTRA'], good[:-1],
                good[:1] + ['TAIL_BLOCKED 145.1'] + good[3:],
                good[:1] + [good[2], good[1]] + good[3:],
                ['TAIL_TRY 152.5' if x == 'TAIL_BLOCKED 152.5' else x for x in mixed]]:
        try:
            trace(names, bad)
        except ValueError:
            continue
        raise ValueError('accepted corrupt trace')


def diagnostic(log, prior_log, linked, loaded, units, prefix, plan, names):
    status, failures = trace(names, log.read_text().splitlines())
    missing = {names[k] for k, state in status.items() if state != 'ok'}
    exports = [e for e in plan['expected_exact_exports'] if e['name'] not in missing]
    report = ext.audit_run(log, prior_log, linked, loaded, units, prefix,
                           {**plan, 'expected_exact_exports': exports})
    require(len(report['exports']) + len(missing) == 320 and len(report['declarations']) == 154,
            'unaccounted export or declaration')
    return {**FLAGS, 'states': status, 'failures': failures, 'observations': report}


def handle(build, check):
    """Same predecessor and resource rules. This path cannot emit any knot review artifacts."""
    plan, jobs, files, inputs, aliases, search, linked, loaded, units, prior, prefix = \
        ext.prepare(build, 166, PRIOR)
    names = rewrite(plan, files)
    files['diagnostic-plan.json'] = encode({**FLAGS, 'v5_sha256': PLAN_SHA, 'plan': plan,
                                            'names': names, 'dependencies': EDGES})
    ext.bind(inputs, {Path(__file__).resolve(): ext.sha(__file__)})
    result_path = build / 'diagnostic-result.json'
    report_path = build / 'diagnostic-observations.json'
    if check:
        result = json.loads(result_path.read_bytes())
        require(result['status'] == 'diagnostic_only' and all(result[k] is v for k, v in FLAGS.items()),
                'incomplete diagnostic')
    else:
        build.mkdir()
        result = {**FLAGS, 'status': 'incomplete', 'inputs': inputs, 'commands': []}
    try:
        if not check:
            for d in ('runtime-home', 'runtime-tmp'):
                (build / d).mkdir()
        for filename, content in files.items():
            p = build / filename
            if not check:
                with p.open('xb') as f:
                    f.write(content)
            require(not p.is_symlink() and p.read_bytes() == content, 'changed input ' + filename)
            inputs[str(p)] = digest(content)
        initial = inputs.copy()
        if not check:
            deadline = time.monotonic() + 7200
            for row in jobs:
                s2.check_search(search, aliases, inputs)
                require(shutil.disk_usage(build).free >= 8 * knot.GIB, 'insufficient disk headroom')
                require(time.monotonic() + row['seconds'] <= deadline, 'generation deadline')
                attempt, receipt = knot.run(row['command'], build, build / 'evidence', list(inputs),
                                            row['outputs'], row['seconds'], knot.GIB, 7 * knot.GIB)
                result['commands'].append(knot.hol_evidence.command_record(row['label'], attempt, receipt))
                print(row['label'], receipt['status'], attempt, flush=True)
                require(receipt['status'] == 'command_passed_not_proof_accepted'
                        and receipt['inputs'] == inputs, 'failed command or changed inputs ' + str(attempt))
                inputs.update(receipt['outputs'])
                if row['label'] == 'ocamlobjinfo':
                    require(s2.linked_units((attempt / 'command.log').read_text()) == linked,
                            'wrong linked registry')
        logs = ext.predecessor.check_commands(build, jobs, result['commands'], initial)
        require(initial == result['inputs'] and s2.linked_units(logs[-2].read_text()) == linked,
                'wrong input chain or linked registry')
        s2.check_search(search, aliases, initial)
        report = diagnostic(logs[-1], prior, linked, loaded, units, prefix, plan, names)
        if check:
            require(encode(report) == ext.checked_bytes(report_path, result['observations_sha256']),
                    'diagnostic does not reproduce')
        else:
            knot.exclusive_json(report_path, report)
            result.update(status='diagnostic_only', observations_sha256=ext.sha(report_path))
        print(json.dumps({**FLAGS, 'observations': str(report_path), 'failures': report['failures'],
                          'blocked': [k for k, v in report['states'].items() if v == 'blocked']}, indent=2))
        return 2 if report['failures'] else 0
    except BaseException:
        result['exception'] = traceback.format_exc()
        raise
    finally:
        if not check:
            knot.exclusive_json(result_path, result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--execute', metavar='NAME')
    mode.add_argument('--check', metavar='NAME')
    args = parser.parse_args()
    name = args.execute or args.check
    if name is None:
        names = static()
        fixtures(names)
        print(json.dumps({**FLAGS, 'static_only': True, 'rows': 22, 'guarded_proofs': len(names),
                          'declarations': 22, 'dependent_proofs': len(EDGES),
                          'synthetic_trace_checks': 9}))
        return 0
    require(re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_-]*', name), 'choose a simple run name')
    build = HERE / name
    check = args.check is not None
    require(build == build.resolve() and build.exists() == check, 'unavailable diagnostic path')
    return handle(build, check)


if __name__ == '__main__':
    sys.exit(main())

