"""Guarded checks of 14 field, prefix and fuel proofs. No registration."""
import json
from pathlib import Path
import re
import sys
from hashlib import sha256
import argparse
import tempfile

DIR = Path(__file__).resolve().parent
LATER = DIR.parent / 'hol-later-after-eq/diagnose_later.py'
if sha256(LATER.read_bytes()).hexdigest() != '6c89caae46fdcf7ad1c46abbeb5c7ae323ab3bf68beddf0858c8ac314dab24dd':
    raise ValueError('changed walk selector')
sys.path.insert(0, str(LATER.parent))
import diagnose_later as walk
from diagnose_later import (arithmetic, diag, digest, exclusive_json, ext, lanes, sha, src,
                            fast, is_proof, guarded_proof, eq)
src.require(Path(walk.__file__).resolve() == LATER, 'wrong walk selector')

UNITS = {
    146: 'Source_actual_cached_block_telescope',
    147: 'Source_actual_cached_block_former',
    148: 'Source_open_field_frames',
    149: 'Source_prefix_entries',
    152: 'Source_actual_cached_former_batch',
}
STAGED = {
    146: '466320b9790f978776c13b42e4d372f6a5269ddfc62279a82660a62cdaf5ab5e',
    147: 'e54a3bdaed87b6d5601b39d989adfab3fe10f89595783ab223552013a0fa3ca0',
    148: 'bb3a37a942acc94ca0f8118605af37e9b7fbb3562763784a38359eecd4f35f79',
    149: '143cdfb9f8d14d989926e6b145e587c45613be6a1b423c8dbe01496b92ce18e3',
    152: 'e8318f27b44673162064dbb6e87ea840b5f63433dc193683bab11052870e822a',
}
EXTRA = {148: ['Source_frame', 'Source_io_app', 'Source_block_telescope'], 149: ['Source_nest_syntax']}
COUNTS = {146: 4, 147: 7, 148: 1, 149: 4, 152: 8}
EDGES = {
    '146_1': (), '147_1': (), '147_2': (), '147_6': ('146_1', '147_1', '147_2'),
    '148_1': (), '149_1': (), '149_2': ('149_1',), '149_3': ('149_1',),
    '149_4': ('149_3',), '152_1': (), '152_2': ('147_1', '147_6', '152_1'),
    '152_3': ('152_2',), '152_5': ('152_1',), '152_7': ('152_1', '152_5'),
}
SIGNATURE = '603d3ea153261c984d308c39d077d82017dcfff1060c73aebca14b7420068f6f'
AUX = {147: 'source_actual_sum_tele_cases_tac', 152: 'source_actual_constant_fuel_bind_tac'}
FIELDS = [
    ('Source_block_shape',6,8), ('Source_block_shape',92,95),
    ('Source_block_telescope',12,13), ('Source_block_telescope',18,22),
    ('Source_parameter_comparison',9,15), ('Source_field_frames',16,18),
    ('Source_block_shape',15,20), ('Source_block_shape',75,77),
    ('Source_block_telescope',7,11), ('Source_block_telescope',14,17), ('Source_block_telescope',23,43),
    ('Source_block_formers',10,30), ('Source_block_formers',39,41),
    ('Source_fuel_run_composition',17,19), ('Source_knot_fuel_monotone',51,55),
    ('Source_block_telescope',75,78),
    ('Con_leche',566,574), ('Con_leche',737,739), ('Con_leche',758,768),
    ('Source_block_shape',12,14), ('Source_nest_syntax',7,17), ('Source_nest_syntax',29,32),
    ('Source_nest_syntax',83,86), ('Source_nest_context',12,13), ('Source_nest_records',29,30),
    ('Source_block_constructors',10,12), ('Source_class_read',11,29), ('Source_class_read',33,37),
    ('Source_class_records',5,58), ('Source_class_generate',15,58), ('Source_hole_annotations',6,24),
]


def prepare_common():
    pins, helper, _ = arithmetic.prepare(diag.ROOT, False)
    for path in [Path(__file__), LATER, walk.CORE, walk.FAST, walk.EQUALITY,
                 *(Path(m.__file__) for m in (diag, src, diag.chain, diag.reads, diag.s2, lanes, ext, ext.knot))]:
        pins[str(path.resolve())] = sha(path)
    core = src.read(diag.ROOT / 'hol-linux-core-build-v3/hol_fast_inlined.ml', diag.CORE_SHA, pins).decode()
    rows, _, providers = diag.source_plan(pins)
    external = {u for r in rows[110:152] for u in r['dependency_units']} - {r['unit'] for r in rows}
    prior = sorted({r['unit'] for r in rows[:110]} | external)
    plan, files, _, opens = ext.extension(prior + [ext.knot.ARITH_UNIT, ext.knot.TERMINAL], pins, 152)
    for i, u in UNITS.items():
        file = u.lower() + '.ml'
        src.require(files[file] == src.read(walk.FROZEN / file, STAGED[i], pins), 'wrong frozen source ' + u)
        src.require(opens[u] == EXTRA.get(i, []), 'unexpected additional opens ' + u)
    return rows, providers, plan, files, pins, helper, core


def blocks(row, text, plan, original):
    u, i = row['unit'], row['order']
    diag.target_source(row, original, text)
    for flag, field in ((True, 'expected_exact_exports'), (False, 'expected_exact_declaration_bindings')):
        expected = [(b['local_name'], b['quotation']) for b in plan[field] if b['unit'] == u]
        got = [(m[1], m[3]) for m in src.QUOTED.finditer(text) if m[2].startswith('prove') == flag]
        src.require(got == expected and (not flag or len(got) == COUNTS[i]), 'wrong statement ' + u)
    src.require(not src.DATATYPE.findall(text), 'unexpected datatype')
    start = text.index('let ')
    span = text[start:text.index('let ' + u.lower() + '_theorems')]
    found = {}
    for k, a, b, n in diag.split(span):
        src.require(k not in found, 'duplicate binding ' + k)
        found[k] = (u, n + text.count('\n', 0, start), span[a:b])
    extras = set(found) - {m[1] for m in src.QUOTED.finditer(text)}
    src.require(extras == ({AUX[i]} if i in AUX else set()), 'unexpected helper ' + u)
    src.require([k for k in found if k not in extras] == [m[1] for m in src.QUOTED.finditer(text)], 'partial bindings')
    return found


def select(source, pins, candidates=()):
    rows, providers, plan, files = source[:4]
    chosen = {}
    for directory in candidates:
        before = len(chosen)
        for i, u in UNITS.items():
            path = directory / (u.lower() + '.ml')
            if path.is_file():
                src.require(i not in chosen, 'conflicting candidates ' + u)
                chosen[i] = path
        src.require(len(chosen) > before, 'empty candidate directory')
    base, selected, graph, omitted, opens, all_proofs = [], [], {}, [], {}, set()
    for i, u in UNITS.items():
        row = rows[i-1]
        src.require(row['unit'] == u and row['order'] == i, 'wrong unit')
        extra = plan['interface_plan']['source_visibility_candidates'][u]['candidate_additional_opens']
        src.require(extra == EXTRA.get(i, []), 'unexpected additional opens ' + u)
        opens[u] = extra + row['dependencies']['current_source_open_order']
        raw = files[u.lower() + '.ml']
        src.require(digest(raw) == STAGED[i], 'wrong staged source ' + u)
        original = text = raw.decode()
        if i in chosen:
            path = chosen[i]
            text = src.read(path, sha(path), pins).decode()
        before = blocks(row, original, plan, original)
        after = blocks(row, text, plan, original)
        src.require(list(before) == list(after), 'wrong order')
        index = 0
        for k, triple in before.items():
            if is_proof(triple[2]):
                index += 1
                slot = f'{i}_{index}'
                all_proofs.add(k)
                if slot not in EDGES:
                    omitted.append(k)
                    continue
                graph[k] = (u, slot, EDGES[slot])
            else:
                src.require(triple[2] == after[k][2], 'modified declaration or helper')
                if k not in (*AUX.values(), 'SOURCE_PREFIX_SLOT_TYPE'):
                    continue
            base.append(triple)
            selected.append(after[k])
    src.require([v[1] for v in graph.values()] == list(EDGES), 'wrong target slots')
    pool = eq.prerequisites(providers, files, pins, []) + walk.ranges(FIELDS[:6] + walk.SPLIT + FIELDS[6:], providers, pins)
    # Only identical (unit, starting line, complete source) triples are shared.
    pre = list(dict.fromkeys(fast.trim(pool, base)))
    signature = digest(json.dumps(pre + base, separators=(',', ':')).encode())
    src.require(signature == SIGNATURE, 'different source selection ' + signature)
    changes = [src.QUOTED.match(y[2])[1] for x, y in zip(base, selected, strict=True) if x[2] != y[2]]
    src.require({graph[k][0] for k in changes} == {UNITS[i] for i in chosen}, 'unselected candidate')
    owners = {k: u for u, n, t in pre + selected for k in src.ml_names(src.LITERAL.sub(' ', t))}
    for u, n, t in selected:
        refs = set(re.findall(src.IDENT, src.LITERAL.sub(' ', t)))
        src.require(not (refs & set(omitted)), 'dependency on omitted theorem')
        src.require(all(owners[k] in {*opens[u], u} for k in refs & owners.keys()), 'missing open ' + u)
    src.require(set(graph) | set(omitted) == all_proofs, 'incomplete roster')
    trial = dict(case='all', targets=[u + '.' + k for k, (u, slot, deps) in graph.items()],
                 omitted=omitted, replacements=changes, prerequisite_sha256=signature,
                 inputs={u: STAGED[i] for i, u in UNITS.items()},
                 candidate_inputs={UNITS[i]: pins[str(p)] for i, p in chosen.items()},
                 proof_acceptance=False, full_port_complete=False)
    return pre, selected, trial, graph, opens

def render(pre, selected, trial, graph, opens, helper):
    active, events = {}, []
    before = [diag.OBSERVE, lanes.TRACE]
    before.extend(diag.instrument(u, n, t, events, True) for u, n, t in pre)
    units = {'hol_knot_arithmetic': helper, 'core_prerequisites': '\n'.join(before).encode()}
    emitted = set()
    for i, u in UNITS.items():
        lines = ['open Hol_fast;;', 'open Core_prerequisites;;']
        lines.extend('open ' + v + ';;' for v in opens[u] if v in emitted)
        local = None
        for v, n, t in selected:
            if v != u:
                continue
            if t.startswith('let ' + AUX[152] + ' '):
                # This ML helper itself depends on the result of 152.1.
                # Scope its original body inside each guarded use below.
                src.require(i == 152 and t.endswith(';;'), 'misplaced helper')
                local = t[:-2] + ' in\n'
                continue
            q = src.QUOTED.match(t)
            if q and q[1] in graph:
                if i == 152 and AUX[152] in re.findall(src.IDENT, src.LITERAL.sub(' ', t)):
                    src.require(local and q[1] != 'SOURCE_FUEL_MONOTONE_CONSTANT' and
                                t[q.end():].startswith(','), 'unexpected tactic delimiter')
                    t = t[:q.end()+1] + '\n' + local + t[q.end()+1:]
                lines.append(guarded_proof(u, n, t, q, graph, active, events, True))
            else:
                lines.append(diag.instrument(u, n, t, events, True))
        if i == 152:
            slots = [('' if owner == u else owner + '.') + 'core_result_' + slot
                     for owner, slot in active.values()]
            src.require(list(active) == list(graph) and len(set(events)) == len(events), 'partial trace')
            lines.append('let () = if not (List.for_all (function Some _ -> true | None -> false) [' +
                         ';'.join(slots) + ']) then failwith "incomplete field diagnosis";;')
            lines.append(diag.ENDS)
        units[u.lower()] = ('\n'.join(lines) + '\n').encode()
        emitted.add(u)
    trial.update(independent=True, diagnostic_slots=active, events=events, trace=True,
                 prerequisite_proofs=units['core_prerequisites'].count(b'chained_check "'))
    return units, trial


def assemble(source, candidates=(), trace=True, independent=True):
    src.require(trace and independent, 'guarded trace required')
    pins, helper, core = source[4].copy(), source[5], source[6]
    pieces = select(source, pins, candidates)
    pre, post, _, _, opens = pieces
    diag.check_names([(u, n, t, {*opens.get(u, []), u}) for u, n, t in pre + post], core, helper.decode(), '')
    units, trial = render(*pieces, helper)
    return pins, units, trial


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--case',choices=['all'],default='all')
    ap.add_argument('--candidates',type=Path,action='append',default=[],help='disjoint staged candidate directories')
    ap.add_argument('--trace',action='store_true',default=True,help='always required in this driver')
    ap.add_argument('--independent',action='store_true',default=True,help='always required in this driver')
    ap.add_argument('--execute',action='store_true')
    args=ap.parse_args()
    candidate=tuple(p.resolve(strict=True) for p in args.candidates)
    pins,units,trial=assemble(prepare_common(),candidate,args.trace,args.independent)
    print(json.dumps(dict(case=args.case,trace=args.trace,independent=args.independent,
                          targets=len(trial['targets']),prerequisite_proofs=trial['prerequisite_proofs'],
                          events=len(trial['events']),replacements=trial['replacements'],inputs=len(pins),
                          modules=len(units),proof_acceptance=False,full_port_complete=False)),flush=True)
    if not args.execute:return
    build=Path(tempfile.mkdtemp(dir=DIR))
    print(build,flush=True)
    for name in ('home','tmp'):
        (build/name).mkdir()
    for name,data in units.items():
        path=build/(name+'.ml')
        path.write_bytes(data)
        pins[str(path)]=sha(path)
    exclusive_json(build/'trial.json',trial)
    pins[str(build/'trial.json')]=sha(build/'trial.json')
    try:
        lines=arithmetic.run_trial(diag.ROOT,build,pins,list(units))
    except SystemExit:
        logs=sorted((build/'evidence').glob('*/command.log'),key=lambda p:p.stat().st_mtime_ns)
        if logs:
            lines=logs[-1].read_text(errors='replace').splitlines()
            for line in lines:
                if line.startswith(('B113_FAIL ','B113_BLOCKED ')):
                    print(line,flush=True)
            print(diag.failure_hint(lines),flush=True)
        raise
    diag.check_trace(lines,trial['events'])
    print('Selected diagnostics passed. Full replay and registration still required.')


if __name__=='__main__':
    main()
