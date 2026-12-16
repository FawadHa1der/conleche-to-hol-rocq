#!/usr/bin/env python3
"""Prepare or run one isolated HOL trial of rows 111–113.

Source planning is the default. Execution uses the existing supervised
diagnostic runner, one process for the whole proof chain, and no persistent
proof cache. These trials never grant kernel replay or port acceptance.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import tempfile

import diagnose_hol_cached_reads as reads
import diagnose_hol_chained as chain
import diagnose_hol_knot_arithmetic as arithmetic
import diagnose_hol_memo_lanes as lanes
import hol_knot_extension as ext
import hol_knot_sources as src
import hol_set_sources as sets
import replay_hol_stage2 as s2
from linux_job import exclusive_json, sha

ROOT = src.ROOT.parent / '.proof-native'
CORE_SHA = 'e35a0b8515039c5ad3787abf4f1c2a4998ddb2ecefd8614acd4c454ecdf6710e'
TARGETS = ('Source_cached_instantiation_cache', 'Source_cached_beta_peel',
           'Source_cached_native_reduction')
# Current checked source ranges. The earlier diagnostic slices the archived
# equality file and restores an edit. Read the checked-in proof directly.
KNOT = {**chain.KNOT, 'Source_refinement_equality': [(11, 94)]}
SECTIONS = [reads.STATE, reads.INVARIANT, KNOT, {
    'Source_cached_control': [(8, 9), (30, 32)],
    'Source_list_inst': [(28, 68)],
    'Source_cached_memo_lanes': [(15, 16), (41, 45)],
    'Source_cached_calls': [(8, 27), (31, 54)],
    'Source_knot_fuel_monotone': [(34, 40)],
    'Source_fuel_run_composition': [(25, 27), (51, 54)],
    'Con_leche': [(385, 388)],
    'Source_syntax': [(107, 108)],
    'Source_io': [(20, 23)],
    'Source_cached_effect_simulation': [(12, 27)],
    'Source_cached_bulk_leaf_simulation': [(54, 63)],
    'Source_indexed_literal_guards': [(7, 10), (24, 27)],
    'Source_constants': [(13, 25)],
    'Source_stuck_sound': [(9, 23)],
    'Source_native_sound': [(10, 21), (50, 54)],
    'Source_native_execution': [(8, 37), (72, 77)],
    'Source_normal_frames': [(8, 20)],
}]
BLOCK = re.compile(r'^let\s+([A-Za-z_]\w*|\(\))', re.M)
RANGE_SHA = '7c0417b893d405142b5896aa90adef6bcb4b8e28a728b096c9bc8fa89a2afd03'
OBSERVE = chain.OPEN.replace('CHAINED_OK', 'B113_OK')
MARKER = r'let () = Printf.printf "\nB113_%s %s\n%%!";;'
ENDS = 'let () = Printf.printf "\\nB113_END\\n%%!";;' % ()


def source_plan(pins):
    original = json.loads(src.read(src.PLAN, src.PLAN_SHA256, pins))
    rows = original['ordered_units']
    external = {u for row in rows[110:113] for u in row['dependency_units']} - {r['unit'] for r in rows}
    prior = {row['unit'] for row in rows[:110]} | external
    plan = src.select(111, 113, prior, pins)
    src.require(tuple(r['unit'] for r in plan['ordered_sources']) == TARGETS
                and [len(r['expected_exports']) for r in plan['ordered_sources']] == [12, 3, 8],
                'changed 111–113 targets')
    return rows, plan, src.catalogs(original, pins)


def provider(unit, providers, pins):
    path, archived, _ = providers[unit]
    current, edits = src.SOURCE_EDITS.get(unit, (archived, []))
    data = original = src.read(path, current, pins)
    for revised, old, count in edits:
        src.require(original.count(revised) == count, 'wrong edit count in ' + unit)
        original = original.replace(revised, old)
    src.require(hashlib.sha256(original).hexdigest() == archived, 'wrong historical ' + unit)
    if unit == 'Source_refinement_inference':
        data = src.read(s2.INFERENCE, s2.PINS[s2.INFERENCE], pins)
        src.require(src.QUOTED.findall(data.decode()) == src.QUOTED.findall(original.decode()),
                    'different checked inference claims')
    return data.decode()


def split(text):
    """Yield one complete top-level let binding, including its line number."""
    starts = list(BLOCK.finditer(text))
    src.require(starts and len(starts) == text.count(';;'), 'incomplete or unhandled binding')
    for i, item in enumerate(starts):
        end = text.index(';;', item.end()) + 2
        src.require(i+1 == len(starts) or end <= starts[i+1].start(), 'overlapping let bindings')
        yield item[1], item.start(), end, 1 + text.count('\n', 0, item.start())


def prerequisites(providers, pins, sections=SECTIONS):
    """Require exact source ranges, no overlaps and no ambiguous bindings."""
    cache, used, chunks, manifest = {}, {}, [], []
    for section in sections:
        for unit, ranges in section.items():
            if unit not in cache:
                cache[unit] = provider(unit, providers, pins).splitlines(keepends=True)
            lines = cache[unit]
            for first, last in ranges:
                occupied = used.setdefault(unit, set())
                selected = set(range(first, last+1))
                src.require(1 <= first <= last <= len(lines) and occupied.isdisjoint(selected),
                            'overlapping or invalid range in ' + unit)
                occupied.update(selected)
                chunk = ''.join(lines[first-1:last])
                src.require(chunk.startswith('let ') and chunk.rstrip().endswith(';;'),
                            'truncated range in ' + unit)
                names = [n for n, *_ in split(chunk)]
                manifest.append((unit, first, last, names))
                chunks.append((unit, first, chunk))
    digest = hashlib.sha256(json.dumps(manifest, separators=(',', ':')).encode()).hexdigest()
    src.require(digest == RANGE_SHA, 'changed prerequisite ranges ' + digest)
    return chunks


def proof_blind(text):
    """Remove just the tactic arguments of named prove bindings."""
    result, pos = [], 0
    for match in src.QUOTED.finditer(text):
        if not match[2].startswith('prove'):
            continue
        comma = text.index(',', match.end())
        end = text.index(';;', comma)
        src.require(not text[match.end():comma].strip() and text[comma:end].rstrip().endswith(')'),
                    'unknown proof form ' + match[1])
        result.append(text[pos:comma+1])
        pos = end
    return ''.join(result) + text[pos:]


def target_source(row, original, candidate):
    unit = row['unit']
    src.require(proof_blind(original) == proof_blind(candidate),
                'different non-tactic bytes in ' + unit)
    for text in (original, candidate):
        clean, plain = src.source_text(text.encode(), unit)
        src.require(not re.search(r'\b(?:admit|new_axiom|mk_thm|CHEAT_TAC|Obj|Marshal)\b', plain),
                    'unexpected primitive in ' + unit)
        src.bindings(row, clean, plain)
    src.require(src.QUOTED.findall(candidate) == src.QUOTED.findall(original)
                and src.DATATYPE.findall(candidate) == src.DATATYPE.findall(original),
                'different original statements in ' + unit)
    return candidate


def instrument(unit, start, text, events, trace=False):
    """Leave original proofs intact. Flush a marker before each initializer."""
    parts, cursor = [], 0
    for name, begin, end, local in split(text):
        if name == '()':
            continue
        parts.append(text[cursor:begin])
        statement = text[begin:end]
        quote = src.QUOTED.match(statement)
        key = f'{unit}:{start+local-1}:{name}'
        parts.append(MARKER % ('TRY', key))
        if trace and quote and quote[2].startswith('prove'):
            statement = lanes.instrument(statement, unit.lower() + '.ml', start+local-1)
        parts.append(statement)
        if quote and quote[2].startswith('prove'):
            parts.append(f'let () = chained_check "{key}" `{quote[3]}` {name};;')
        else:
            parts.append(MARKER % ('OK', key))
        events.append(key)
        cursor = end
    parts.append(text[cursor:])
    result = '\n'.join(parts)
    src.require(src.QUOTED.findall(result) == src.QUOTED.findall(text)
                and src.DATATYPE.findall(result) == src.DATATYPE.findall(text),
                'instrumentation changed an original binding in ' + unit)
    return result


def check_trace(lines, events):
    expected = [f'B113_{op} {key}' for key in events for op in ('TRY', 'OK')] + ['B113_END']
    seen = [line for line in lines if line.startswith('B113_')]
    for i, (actual, required) in enumerate(zip(seen, expected)):
        src.require(actual == required, 'unexpected diagnostic event at ' + str(i) + ', expected ' + required)
    src.require(len(seen) == len(expected), 'missing or surplus events after ' + (seen[-1] if seen else 'startup'))


def core_names(core):
    names = set(src.ml_names(src.LITERAL.sub(' ', core)))
    # Include nested module exports and the curried pair of infix tacticals.
    names.update(re.findall(r'^\s+(?:val|and)\s+(\w+)', core, re.M))
    names.update(re.findall(r'^let \(\((\w+)\)', core, re.M))
    names.update(re.findall(r'^let \(\w+\),\((\w+)\)', core, re.M))
    return names


def check_names(chunks, core, arithmetic_ml, cache_ml):
    """Require visible ML proof references and prior project HOL declarations."""
    shared = core_names(core)
    arithmetic_names = set(src.ml_names(src.LITERAL.sub(' ', arithmetic_ml)))
    cache_names = set(src.ml_names(src.LITERAL.sub(' ', cache_ml)))
    project, constants = {}, set()
    for unit, first, text, opens in chunks:
        if unit in TARGETS:
            allowed = {sym for sym, owner in project.items() if owner in opens}
            helpers = cache_names if unit == TARGETS[0] else set()
        else:
            allowed, helpers = set(project), arithmetic_names
        for key, start, end, local in split(text):
            statement = text[start:end]
            body = src.LITERAL.sub(' ', statement)
            location = f'{unit}:{first + local - 1}:{key}'
            bindings = set(src.ml_names(body))
            references = set(re.findall(r"(?<![\w'.])(?:[A-Z][A-Z_0-9']+|source_\w+|\w+_(?:INDUCT|RECURSION))\b", body))
            missing = references - shared - helpers - bindings - allowed
            src.require(not missing, f'{location} unbound names {sorted(missing)}')
            duplicates = set(project) & bindings
            src.require(not duplicates, f'{location} overlapping bindings {sorted(duplicates)}')
            project.update({n: unit for n in bindings})
            allowed.update(bindings)
            declaration, datatype = src.QUOTED.match(statement), src.DATATYPE.match(statement)
            if declaration and not declaration[2].startswith('prove'):
                head = re.match(r'\s*\(?\s*(?:![^.]+\.\s*)*\(?\s*(\w+)\b', declaration[3])
                src.require(head, 'unknown defining head at ' + location)
                constants.add(head[1])
            if datatype:
                constants.add(datatype[3].split('=')[0].strip())
            quotes = ' '.join(re.findall(r'\x60([^\x60]*)\x60', statement))
            unresolved = set(re.findall(r'\bsource_\w+', quotes)) - constants
            src.require(not unresolved, f'{location} unbound HOL names {sorted(unresolved)}')


def failure_hint(lines):
    current, search = None, None
    for line in lines:
        if line.startswith('B113_TRY '):
            current, search = line, None
        elif line.startswith('B113_OK '):
            current, search = None, None
        elif current and line.startswith('SEARCH '):
            search = line
        elif current and line.startswith('SOLVED '):
            search = None
    return ' | '.join(s for s in (current, search) if s) or 'No unfinished marked binding.'


def prepare(root=ROOT, trace=False, overrides=None):
    pins, helper, _ = arithmetic.prepare(root, False)
    for filename in (__file__, chain.__file__, reads.__file__, lanes.__file__, src.__file__,
                     s2.__file__, sets.__file__, ext.__file__):
        path = Path(filename).resolve()
        pins[str(path)] = sha(path)
    core = src.read(root / 'hol-linux-core-build-v3/hol_fast_inlined.ml', CORE_SHA, pins).decode()
    rows, plan, providers = source_plan(pins)
    chunks = prerequisites(providers, pins)
    events = []
    pre = [OBSERVE]
    if trace:
        pre.append(lanes.TRACE)
    for unit, first, chunk in chunks:
        pre.append(instrument(unit, first, chunk, events, trace))
    pre.append(MARKER % ('TRY', 'SET_SUPPORT'))
    events.append('SET_SUPPORT')
    _, support = sets.prepare(pins)
    cache = src.read(ext.CACHE, ext.PINS[ext.CACHE], pins)
    units = {'hol_knot_arithmetic': helper,
             'beyond_prerequisites': '\n'.join(pre).encode(),
             'hol_knot_sets': support, 'hol_knot_cache_arithmetic': cache}
    inputs = [(unit, first, chunk, set()) for unit, first, chunk in chunks]
    replacements = []
    for i, unit in enumerate(TARGETS, 111):
        source = provider(unit, providers, pins)
        chosen = source
        if overrides is not None:
            path = overrides / (unit.lower() + '.ml')
            if path.is_file():
                chosen = src.read(path, sha(path), pins).decode()
                replacements.append(unit)
        text = target_source(rows[i-1], source, chosen)
        body = text[text.index('let '):]
        line = 1 + text.count('\n', 0, text.index('let '))
        opens = set(re.findall(r'^open (\w+);;', text, re.M))
        inputs.append((unit, line, body, opens))
        header = ['open Hol_fast;;', 'open Beyond_prerequisites;;']
        if i == 111:
            header += ['open Hol_knot_sets;;', 'open Hol_knot_cache_arithmetic;;',
                       MARKER % ('OK', 'SET_SUPPORT')]
        if i == 112:
            header += ['open Source_cached_instantiation_cache;;']
        content = '\n'.join(header + [instrument(unit, line, body, events, trace)])
        if i == 113:
            content += '\n' + ENDS + '\n'
        units[unit.lower()] = content.encode()
    src.require(overrides is None or replacements, 'no candidate target files')
    check_names(inputs, core, helper.decode(), (support + cache).decode())
    return pins, units, dict(events=events, targets=[e['name'] for e in plan['expected_exact_exports']],
                             trial_sources=replacements, trace=trace, ranges_sha256=RANGE_SHA,
                             full_port_complete=False, proof_acceptance=False)


# A bare "_->" lexes as a single Ident in the pinned HOL parser. Only
# these four definition RHSs need a separator in this diagnostic. Perform
# the edit after the independent source, statement and trace checks.
WILDCARD_SITES = {
    'source_cached_beta_peel': {
        'SOURCE_BETA_PEEL_TERM': 'mkAppN',
        'SOURCE_CACHED_BETA_PEEL': 'source_cachedBind',
    },
    'source_cached_native_reduction': {
        'SOURCE_INDEXED_NAT_OP_STORED': 'F',
        'SOURCE_CACHED_REDUCE_NAT': 'source_cachedPure',
    },
}


def separate_wildcards(units):
    staged, edits = dict(units), []
    for unit, sites in WILDCARD_SITES.items():
        text = units[unit].decode()
        points, seen = [], set()
        literals = {m.start() for m in src.LITERAL.finditer(text) if m[0].startswith(chr(96))}
        for m in src.QUOTED.finditer(text):
            name = m[1]
            if name not in sites or m.start(3) - 1 not in literals:
                continue
            expected = '| _->' + sites[name]
            src.require(name not in seen and m[2].startswith('new_')
                        and m[3].count('_->') == m[3].count(expected) == 1,
                        'unexpected wildcard in ' + name)
            seen.add(name)
            pos = m.start(3) + m[3].index(expected) + 3
            points.append(pos)
            edits.append(dict(unit=unit, name=name, offset=pos))
        src.require(seen == set(sites), 'missing wildcard sites in ' + unit)
        changed = text
        for at in reversed(points):
            changed = changed[:at] + ' ' + changed[at:]
        inverse = changed
        for at in points:
            src.require(inverse[at-1:at+3] == '_ ->', 'wildcard inverse site')
            inverse = inverse[:at] + inverse[at+1:]
        src.require(inverse.encode() == units[unit], 'wildcard inverse bytes')
        staged[unit] = changed.encode()
    return staged, edits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trace', action='store_true')
    parser.add_argument('--candidates', type=Path, help='directory containing tactic-only target ML variants')
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--wildcards', action='store_true', help='separate four wildcard arrows in HOL definitions')
    opts = parser.parse_args()
    pins, units, trial = prepare(trace=opts.trace, overrides=opts.candidates.resolve() if opts.candidates else None)
    if opts.wildcards:
        units, trial['wildcard_edits'] = separate_wildcards(units)
    print(f"Prepared {len(trial['targets'])} exact targets in {len(units)} units with {len(trial['events'])} markers.", flush=True)
    if not opts.execute:
        return
    scratch = ROOT / 'hol-beyond-110'
    scratch.mkdir(exist_ok=True)
    build = Path(tempfile.mkdtemp(dir=scratch))
    print(build, flush=True)
    for subdir in ('home', 'tmp'):
        (build / subdir).mkdir()
    for name, data in units.items():
        path = build / (name + '.ml')
        path.write_bytes(data)
        pins[str(path)] = sha(path)
    exclusive_json(build / 'trial.json', trial)
    try:
        lines = arithmetic.run_trial(ROOT, build, pins, list(units))
    except SystemExit:
        logs = sorted((build / 'evidence').glob('*/command.log'), key=lambda path: path.stat().st_mtime_ns)
        if logs:
            print(failure_hint(logs[-1].read_text(errors='replace').splitlines()), flush=True)
        raise
    check_trace(lines, trial['events'])
    print('Isolated diagnosis passed. The full replay and registration audit are still required.')


if __name__ == '__main__':
    main()
