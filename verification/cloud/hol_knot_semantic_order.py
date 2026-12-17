"""Frozen source-only HOL dependency analysis and full-module scheduling.

Catalog IDs are permanent. Slots count initializer positions, excluding support
and control modules. A window ending before slot 1128 does not certify all
catalog IDs up to its largest ID. No proof or replay acceptance is granted.
"""
from collections import Counter, defaultdict
from hashlib import sha256
import heapq
import json
from pathlib import Path
import re
import sys

CLOUD = Path.cwd() / 'verification/cloud'
BASE = '80272625433637dbfd4467e92b74b59d5486d007a96a586cb95bde6d6bdcf817'
CATALOG = 'aee92daa2b854e9c0c8f1218bd8cf7ea224ab9422ffe10e081ee3a03b3cdcdf5'
SUPPORT = '20542c3442f177dffd50d6d26b440af671664c600f824abe1e67cdb15ee79ff1'
CANONICAL = 'b7eebedef00a1216470322bc68cde01ce3d1c5c8a9e41d4028c02ca3f66abeea'
REPORT = '8c293e6de477a34050845ff4b29700c407b5822249abd531777fa20db5af831e'
LAST = 1417
DELAY = (603, 604, 606, 612)
FUTURE = {
    'source_generationReady': 701, 'source_graphRecReadings': 750,
    'source_lfpCtorParameterCoverage': 915, 'source_lfpCtorResultCoverage': 917,
    'source_lfpCtorReturnArityCoverage': 918, 'source_lfpCtorValueCoverage': 919,
    'source_lfpInjectionCoverage': 926, 'source_lfpPositiveIndexCoverage': 1112,
    'source_fittedGraphKit': 1128,
}
RELATIONS = {18: 'source_hRun', 568: 'source_fueledRun', 1308: 'source_splitInstallRun',
             1314: 'source_fueledSplitRun', 1349: 'source_actualCachedInstallRun',
             1393: 'source_actualCachedCommitted'}
ABBREVS = {167: 'nat_pin_set', 1394: 'source_pub_packet'}
CORE = {'Hol_fast', 'Stdlib', 'Stdlib__Array', 'Stdlib__List', 'Stdlib__Printf'}
FLAGS = dict(proof_acceptance=False, registry_credit=0, full_port_complete=False)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def hash_json(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def check_file(path, digest, pins):
    require(path.resolve(strict=True) == path, 'aliased input ' + str(path))
    data = path.read_bytes()
    require(sha256(data).hexdigest() == digest and pins.setdefault(str(path), digest) == digest,
            'wrong or conflicting hash ' + str(path))
    return data


check_file(CLOUD / 'hol_knot_sources.py', BASE, {})
sys.path.insert(0, str(CLOUD))
import hol_knot_sources as src

require(Path(src.__file__).resolve() == CLOUD / 'hol_knot_sources.py'
        and src.PLAN_SHA256 == CATALOG, 'wrong source selector')
WORD = re.compile(r"\b[A-Za-z_][A-Za-z_0-9']*")
HEAD = re.compile(r'\s*\(?\s*(?:![^.]+\.\s*)*(\w+)\b')
RELATION = re.compile(r'\bnew_inductive_definition\s*\x60([^\x60]+)\x60')
ABBREV = re.compile(r'new_type_abbrev\s*\(\s*"(\w+)"')


def root(pins):
    own = Path(__file__).resolve()
    check_file(own, sha256(own.read_bytes()).hexdigest(), pins)
    check_file(CLOUD / 'hol_knot_sources.py', BASE, pins)
    data = json.loads(check_file(src.PLAN, CATALOG, pins))
    rows = data['ordered_units']
    names = [r['unit'] for r in rows]
    require(len(set(names)) == len(rows) == LAST and names == data['closure']['topological_order']
            and [r['order'] for r in rows] == list(range(1, LAST + 1)), 'catalog inventory')
    return data


def schedule(first, last):
    """Return catalog IDs in stable execution order for the inclusive slot interval."""
    require(type(first) is type(last) is int and 1 <= first <= last <= LAST, 'invalid slots')
    ids = [i for i in range(1, 1129) if i not in DELAY] + list(DELAY) + list(range(1129, LAST + 1))
    return ids[first - 1:last]


def topological(graph):
    """Kahn's algorithm with the smallest available original ID as the tie breaker."""
    n = len(graph)
    require(set(graph) == set(range(1, n + 1)), 'missing row in graph')
    edges, counts, agenda, order = defaultdict(list), {}, [], []
    for i, parents in graph.items():
        require(set(parents) <= graph.keys() and i not in parents, 'unknown dependency or self-cycle')
        for parent in parents:
            edges[parent].append(i)
        counts[i] = len(parents)
        if not parents:
            heapq.heappush(agenda, i)
    while agenda:
        u = heapq.heappop(agenda)
        order.append(u)
        for child in edges[u]:
            counts[child] -= 1
            if not counts[child]:
                heapq.heappush(agenda, child)
    require(len(order) == n, 'dependency cycle ' + str([u for u in graph if counts[u]][:10]))
    return order


def datatypes(text):
    for match in src.DATATYPE.finditer(text):
        name, rhs = match[3].split('=', 1)
        yield match, [name.strip()] + [a.split()[0] for a in rhs.split('|')]


def outside(data, pins):
    """Resolve source names in pinned non-knot provider files, recursively through opens."""
    providers = src.catalogs(data, pins)
    support = json.loads(check_file(CLOUD / 'hol-compile-support-manifest-v2.json', SUPPORT, pins))
    for entry in support['compile_support_sources']:
        if entry['unit'] in ('Quot_install', 'Zero_install'):
            name = entry['unit']
            require(name not in providers, 'ambiguous external provider')
            providers[name] = (src.ROOT / entry['source'], entry['source_sha256'], [])
    seen, words = set(), set()
    rows = data['ordered_units']
    internal = {r['unit'] for r in rows}

    def use(name):
        if name in seen or name in internal:
            return
        seen.add(name)
        if name in CORE:
            return
        path, pin, opens = providers[name]
        text = check_file(path, pin, pins).decode()
        for child in opens:
            use(child)
        for _, form, quote in src.QUOTED.findall(text):
            if not form.startswith('prove'):
                head = HEAD.match(quote)
                if head:
                    words.add(head[1])
        for _, heads in datatypes(text):
            words.update(heads)
        words.update(ABBREV.findall(text))

    for row in rows:
        for name in row['dependency_units']:
            use(name)
    use('Quot_install')
    use('Zero_install')
    require({'q_ap2', 'q_ap3', 'q_raw', 'q_soundRaw'} <= words, 'missing quotient definitions')
    return words, sorted(seen - CORE)


def catalog_source(row, pins):
    """Validate the source and invert each previously audited local proof repair."""
    unit = row['unit']
    historical = row['host_source_sha256']
    current, edits = src.SOURCE_EDITS.get(unit, (historical, []))
    path = src.local(row['host_source'])
    require(path.name == unit.lower() + '.ml', 'unexpected source basename')
    data = original = check_file(path, current, pins)
    for new, old, n in edits:
        require(original.count(new) == n, 'wrong inverse edit count ' + unit)
        original = original.replace(new, old)
    require(sha256(original).hexdigest() == historical, 'wrong historical digest ' + unit)
    text, masked = src.source_text(data, unit)
    require(set(row['dependency_units']) == {u for group in row['dependencies'].values() for u in group}
            and row['dependency_units'] == row['compiler_command_spec']['dependency_interface_units']
            and re.findall(r'^open\s+(\w+)\s*;;', masked, re.M)
            == row['dependencies']['current_source_open_order'], 'wrong opens or dependencies ' + unit)
    return text, masked


def declarations(i, text, masked):
    """Enumerate all registration forms, retaining their lexical positions."""
    registrations = {}
    def add(name, pos):
        require(name not in registrations, 'duplicate local registration')
        registrations[name] = pos
    observed = Counter(re.findall(r'\b(?:define|define_type|new_\w+|mk_thm|CHEAT_TAC)\b', masked))
    handled = Counter()
    for decl in src.QUOTED.finditer(text):
        if not decl[2].startswith('prove'):
            head = HEAD.match(decl[3])
            require(head, 'unrecognized head')
            add(head[1], decl.start())
            handled[decl[2].split()[0]] += 1
    for decl, names in datatypes(text):
        for name in names:
            add(name, decl.start())
        handled['define_type'] += 1
    for decl in RELATION.finditer(text):
        head = HEAD.match(decl[1])
        require(head and head[1] == RELATIONS.get(i), 'unexpected relation')
        add(head[1], decl.start())
        handled['new_inductive_definition'] += 1
    for decl in ABBREV.finditer(text):
        require(decl[1] == ABBREVS.get(i), 'unexpected abbreviation')
        add(decl[1], decl.start())
        handled['new_type_abbrev'] += 1
    if i == 1368:
        literal = 'new_definition(mk_eq(mk_var("source_builtinPreludeLines",'
        require(text.count(literal) == 1, 'missing generated prelude definition')
        add('source_builtinPreludeLines', text.index(literal))
        handled['new_definition'] += 1
    require(observed == handled and handled['new_inductive_definition'] == int(i in RELATIONS)
            and handled['new_type_abbrev'] == int(i in ABBREVS), 'unaccounted registrations ' + str(i))
    return registrations, handled


def quotation_tokens(text):
    """Include tactics' HOL terms, datatype strings and explicit type lookups."""
    for m in src.LITERAL.finditer(text):
        if m[0].startswith(chr(96)) or (m[0].startswith('"') and
                re.search(r'\b(?:define_type|cases|injectivity|distinctness)\s*$', text[:m.start()])):
            yield m.start(), WORD.findall(m[0])


def inspect(pins=None):
    """Recompute all graph edges, explicitly identifying the late unrelated collision."""
    if pins is None:
        pins = {}
    data = root(pins)
    external, providers = outside(data, pins)
    rows = data['ordered_units']
    units = {r['unit']: r['order'] for r in rows}
    heads, compiler, names, tokens = defaultdict(list), {}, defaultdict(set), {}
    operations, uses = Counter(), defaultdict(list)
    declarations_by_row, local_ml = {}, {}
    for row in rows:
        i = row['order']
        text, masked = catalog_source(row, pins)
        compiler[i] = {units[u] for u in row['dependency_units'] if u in units}
        require(all(p < i for p in compiler[i]), 'forward compiler edge')
        bindings, kinds = declarations(i, text, masked)
        operations.update(kinds)
        declarations_by_row[i] = bindings
        for head in bindings:
            heads[head].append(i)
        for name in src.ml_names(masked):
            names[name].add(i)
        tokens[i] = list(quotation_tokens(text))
        local_ml[i] = set(WORD.findall(masked))

    duplicate = {x: order for x, order in heads.items() if len(order) > 1}
    require(duplicate == {'source_indexBuild': [74, 1364]} and not (external & heads.keys()),
            'unexpected conflicting registration')
    graph = {i: parents.copy() for i, parents in compiler.items()}
    forward, unresolved, ml_late = {}, set(), []
    for i, fields in tokens.items():
        for pos, words in fields:
            for word in set(words):
                if word not in heads:
                    if i >= 568 and word not in external and '_' in word:
                        unresolved.add(word)
                    continue
                # The two distinct index functions get separate source identities for
                # dependency analysis only. A later proof segment must resolve the clash.
                provider = heads[word][-1 if i >= 1364 else 0]
                if word in duplicate:
                    uses[word].append(i)
                if provider == i:
                    require(declarations_by_row[i][word] <= pos, 'use before local declaration ' + word)
                else:
                    graph[i].add(provider)
                    if provider > i:
                        forward.setdefault(i, {})[word] = provider
        ml_late += [(i, n) for n in local_ml[i] if n in names and min(names[n]) > i]
    require(not ml_late and unresolved == {'_', 'list_of_seq'}, 'unexpected unresolved identifier')
    require(forward == {603: FUTURE, 612: FUTURE}, 'changed forward references')
    order = topological(graph)
    require(order == schedule(1, LAST), 'different stable permutation')
    blocked = set()
    for i in range(603, 1129):
        if i in forward or graph[i] & blocked:
            blocked.add(i)
    require(sorted(blocked) == list(DELAY), 'changed deferred closure')
    later = [i for i in range(1129, LAST + 1) if graph[i] & blocked]
    report = dict(**FLAGS, catalog_sha256=CATALOG, total_sources=LAST, provider_sources=len(providers),
                  listed_operations=dict(operations), forward_references={str(i): v for i,v in forward.items()},
                  graph_sha256=hash_json({str(i): sorted(v) for i,v in graph.items()}),
                  compiler_edges=sum(map(len, compiler.values())), combined_edges=sum(map(len, graph.values())),
                  schedule_sha256=hash_json(order), delayed=sorted(blocked), later_direct_consumers=later,
                  registration_conflicts=duplicate, affected_late_uses=sorted({i for i in uses['source_indexBuild']
                                                                             if i >= 1364}),
                  nonstandard_export_rows=[r['order'] for r in rows[567:] if not r['export_arrays']],
                  untracked_underscore_tokens=sorted(unresolved), slot_ranges=[[1,602],[605,605],[607,611],
                     [613,1128],[603,604],[606,606],[612,612],[1129,LAST]])
    require(hash_json(report) == REPORT, 'changed semantic report ' + hash_json(report))
    return report


def select_window(first, last, prior, plan, pins):
    """Project a verified 603..1128 catalog onto initializer slots, retaining original IDs.

    The caller authenticates the live predecessor and every original source
    binding. The pinned complete selection is independent of a running build.
    No deferred provider is added to the actual registry.
    """
    require(type(first) is type(last) is int and 603 <= first <= last <= 1128, 'invalid window')
    rows = root(pins)['ordered_units']
    inputs = {str(Path(k).relative_to(src.ROOT)): v for k, v in plan['inputs'].items()}
    require(len(inputs) == len(plan['inputs']) and hash_json(dict(plan, inputs=inputs)) == CANONICAL,
            'changed canonical source plan')
    for key, digest in plan['inputs'].items():
        require(key == str(src.ROOT / Path(key).relative_to(src.ROOT))
                and pins.setdefault(key, digest) == digest, 'noncanonical or conflicting input')
    inventory = {r['unit']: r['order'] for r in rows}
    prior = list(prior)
    previous = [inventory[name] for name in prior if name in inventory]
    require(len(set(prior)) == len(prior) and previous == schedule(1, first - 1), 'changed prerequisite registry')
    selected = schedule(first, last)
    chosen = [plan['ordered_sources'][i - 603] for i in selected]
    visible = plan['interface_plan']['source_visibility_candidates']
    available = set(prior)
    for i, row in zip(selected, chosen, strict=True):
        name = row['unit']
        entry = visible[name]
        require(row['order'] == inventory[name] == i and name not in available
                and not entry['unresolved'] and set(entry['candidate_additional_opens'])
                <= set(row['dependency_units']) <= available, 'unavailable compiler input ' + name)
        if i in (603, 612):
            require(all(rows[n-1]['unit'] in available for n in FUTURE.values()),
                    'unavailable semantic dependency')
        available.add(name)
    pending = [i for i in DELAY if i not in schedule(1, last)]
    window = dict(plan, first=first, last=last, ordered_sources=chosen, deferred_orders=pending,
                  contiguous_through=last if not pending else min(pending) - 1,
                  interface_plan=dict(source_visibility_candidates={r['unit']:visible[r['unit']] for r in chosen}))
    for key, column in (('expected_exact_exports', 'expected_exports'),
                        ('expected_exact_declaration_bindings', 'declaration_bindings')):
        table = {r['name']:r for r in plan[key]}
        sequence = [n for r in chosen for n in r[column]]
        require(len(set(sequence)) == len(sequence), 'duplicate binding')
        window[key] = [table[n] for n in sequence]
    require(not window['expected_abbreviations'] and not window['expected_type_bindings']
            and not window['expected_type_witnesses'] and not window['expected_inductive_bindings'],
            'unexpected split registration')
    return window


def execution_view(window):
    """Only use with the pinned observer after checking the original-ID window."""
    first, last = window['first'], window['last']
    require(603 <= first <= last <= 1128 and
            [r['order'] for r in window['ordered_sources']] == schedule(first, last),
            'different semantic schedule')
    return dict(window, ordered_sources=[dict(r, order=i)
                for i, r in enumerate(window['ordered_sources'], first)])


if __name__ == '__main__':
    require(not sys.argv[1:], 'no command-line arguments')
    print(json.dumps(inspect(), indent=2, sort_keys=True))
