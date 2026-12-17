"""Offline controls and independent relation assertions for HOL rows 568–715.

The source fixture needs no build or prover. The enclosing live reviewer
must authenticate logs, inputs, previous results and load order.
A successful source preview never authenticates a run or accepts a proof.
"""
import argparse
import ast
from collections import Counter, deque
import hashlib
import itertools
import json
from pathlib import Path
import re

import hol_knot_inductive_sources as catalog
from hol_stage2_inductives import _all, _app, _bind, _eq, _fun, _implies, _join, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _term, require
from replay_hol_stage2 import CLOUD, prefix_digest
import hol_stage2_linux_audit_v1 as terms
from replay_hol_knot import check_delta, final_state, recursive_body, rename

FIRST, LAST = 568, 715
UNIT = 'Source_fueled_run'
HEAD = 'source_fueledRun'
AUDITOR, TERMINAL = 'Native_irun_export_audit', 'Native_irun_end'
PREVIOUS = ['Native_lfp_export_audit', 'Native_lfp_end']
WITNESSES = [UNIT + '.source_fueled_run_' + key for key in ('rules', 'induct', 'cases')]
RULE_SHA = 'ab8951efb75feaff3b235639a4d616f6041a707997fba118c2d2c4f25d5a7e42'
PLAN_SHA = 'f9425d8f1b0b03eeab1cc907b8db3f3062986873ce4bc5e90e953274aeacfb2a'
OBSERVER_SHA = 'f21b26c1669de0f29f620a6761680cd5a055a0eded2ac7629658bbf9ccd20f03'
CONTINUATION_SHA = 'fd03b4be6685c4b58074987bbd43428093466103a64f7622b16be3108a20b5cd'
CATALOG_SHA = 'aee92daa2b854e9c0c8f1218bd8cf7ea224ab9422ffe10e081ee3a03b3cdcdf5'
CHECKERS = {
    'hol_knot_inductive.py': '45c9d6760c146c6ecee611600278c1568bad9a93933cda289cc8b80c736cbcc9',
    'hol_knot_inductive_audit.py': '92f041e73e90a32cca0186fedd85ee82a94be94dfde3575c6c12900f73f30fec',
    'hol_knot_inductive_sources.py': 'f4a7bc8c8b20d419de96dadc0f4f02f668910cc0cdc49d035cf2020088389b14',
    'hol_knot_sources.py': '80272625433637dbfd4467e92b74b59d5486d007a96a586cb95bde6d6bdcf817',
    'hol_knot_audit.ml.in': '8530da97c40168fa2bc4bab7307b615f0d08fe93b8b9b049f93570eb8fc81241',
    'hol_knot_abbrevs.py': '6205173c406787020c6f4ca5cef18baf00e52d391717e093ccf46600b79de681',
    'hol_knot_types.py': 'ea4d2b60c27ab5425014e1e44798e550675d1e8c1af9d947804b77885dd7788c',
    'hol_knot_audit.py': 'f2190094cb82e251c0efa89eb5e70e277758e27c8632d2004c49061b46e57c1a',
    'hol_stage2_inductives.py': 'bb7b5f48d7cbef80825923980f694878a33ba2fa2897a5e8c49eba7f4f0f5fe0',
    'hol_stage2_linux_audit_v1.py': '05c869ef5b57381623cf9fcb722cfd121fe6a2b6364fffb14d46ece2f883efad',
    'replay_hol_knot.py': '96bfc7c73558b54f12b7c3d1a7df8a322728259e4311b3bf50c8eb5670f82a42',
    'replay_hol_stage3.py': 'b0b9697ebee5a8ad02cb60acbb01bb59d553d95cfc5c3e74ec1d8eadc19d9db7',
}
RECURSIVE = {
    572: ('source_builtinDecl', 'e91b0cdcbafece127bcb3e0b839f6eccaa9bcedde0ec0800af28c45094fd60c6'),
    677: ('source_nestStackRange', '589fb1fffd92427b207916bc66178ecb7a738b53e3c2ae50207f3d5c25d8930a'),
    697: ('source_slotsOrdered', 'b0b1dafdc10b16b4f4cf1216a1c50b895573a6abeb303f30e9b5459ecfc33795'),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def read(path, expected):
    require(path.resolve(strict=True) == path, 'aliased input ' + str(path))
    data = path.read_bytes()
    require(digest(data) == expected, 'changed file ' + str(path))
    return data


def archive():
    return json.loads(read(catalog.base.PLAN, CATALOG_SHA))['ordered_units']


def preview_prefix(last):
    """Resolve only frozen source dependencies for the non-execution fixture."""
    require(type(last) is int and FIRST <= last <= LAST, 'outside IRUN review')
    rows = archive()
    extra = {u for r in rows[FIRST-1:last] for u in r['dependency_units']} - {r['unit'] for r in rows}
    return [r['unit'] for r in rows[:FIRST-1]] + sorted(extra) + PREVIOUS


def relation_source(text, plan):
    form = (r'^let\s+source_fueled_run_rules\s*,\s*source_fueled_run_induct\s*,\s*'
            r'source_fueled_run_cases\s*=\s*new_inductive_definition\s*`([^`]+)`\s*;;')
    matches = list(re.finditer(form, text, re.M))
    require(len(matches) == 1 and digest(matches[0][1].encode()) == RULE_SHA
            and not re.search(r'^let\s+', text[:matches[0].start()], re.M),
            'changed fueled run introduction rules or position')
    expected = dict(order=FIRST, unit=UNIT, head=HEAD, kind='new_inductive_definition',
                    quotation=matches[0][1], quotation_sha256=RULE_SHA, witnesses=WITNESSES)
    require(plan['expected_inductive_bindings'] == [expected], 'wrong relation witnesses or bindings')


def source_review(plan, files):
    """Verify original order, coverage, bytes, binding sites and exports."""
    rows, last = plan['ordered_sources'], plan['last']
    require(plan['first'] == FIRST and type(last) is int and FIRST <= last <= LAST
            and [r['order'] for r in rows] == list(range(FIRST, last+1))
            and rows[0]['unit'] == UNIT and not rows[0]['declaration_bindings']
            and not plan['expected_abbreviations'] and not plan['expected_type_bindings']
            and not plan['expected_type_witnesses'] and plan['proof_acceptance'] is False
            and plan['full_port_complete'] is False, 'wrong IRUN scope')
    bindings = {}
    for key, roster in [('expected_exact_exports', 'expected_exports'),
                        ('expected_exact_declaration_bindings', 'declaration_bindings')]:
        entries = plan[key]
        require([d['name'] for d in entries] == [v for row in rows for v in row[roster]],
                'changed roster ' + key)
        for d in entries:
            require(d['name'] not in bindings and d['name'] not in WITNESSES
                    and d['name'] == d['unit']+'.'+d['local_name']
                    and 'historical_quotation' not in d and digest(d['quotation'].encode()) == d['quotation_sha256'],
                    'changed or duplicate source quotation')
            bindings[d['name']] = d
    recursive = {}
    references = archive()[FIRST-1:last]
    selected = plan['interface_plan']['source_visibility_candidates']
    require(set(selected) == {r['unit'] for r in rows}, 'wrong provider coverage')
    for row, ref in zip(rows, references, strict=True):
        unit = row['unit']
        spec = row['source']
        require(unit == ref['unit'] and row['dependencies'] == ref['dependencies']
                and row['dependency_units'] == ref['dependency_units']
                and row['original_export_arrays'] == ref['export_arrays'] and not row['type_bindings']
                and spec['path'] == ref['host_source']
                and spec['sha256'] == spec['historical_sha256'] == ref['host_source_sha256'],
                'changed original source ' + unit)
        path = catalog.base.local(spec['path'])
        data = read(path, spec['sha256'])
        require(data == files[unit.lower()+'.ml'] and plan['inputs'][str(path)] == spec['sha256'],
                'wrong staged bytes ' + unit)
        text = data.decode('ascii')
        vis = selected[unit]
        deps = row['dependencies']
        opens = vis['candidate_additional_opens']
        inferred = [item['provider'] for item in vis['bindings']]
        require(not vis['unresolved'] and 'resolution' not in vis and set(opens) <= set(row['dependency_units'])
                and opens == list(dict.fromkeys(deps['additional_recorded_compile_opens'] + inferred))
                and vis['recorded_compile_opens'] == deps['additional_recorded_compile_opens']
                and re.findall(r'^open\s+(\w+)\s*;;', text, re.M) == deps['current_source_open_order'],
                'changed opens ' + unit)
        if unit == UNIT:
            relation_source(text, plan)
        require(len(re.findall(r'\bnew_inductive_definition\b', text)) == int(unit == UNIT)
                and not re.search(r'\b(?:the_inductive_definitions|new_axiom|mk_thm|define_type|'
                                  r'new_type_abbrev|remove_type_abbrev)\b', text), 'unexpected operation ' + unit)
        array, = row['original_export_arrays']
        local = array['named_exports']
        require(array['textual_name_value_identity'] and row['expected_exports'] == [unit+'.'+x for x in local],
                'changed export names ' + unit)
        body, = re.findall(r'^let\s+'+re.escape(array['array'])+r'\s*=\s*\[([^\]]*)\]\s*;;', text, re.M)
        require(';'.join('"'+x+'",'+x for x in local) == re.sub(r'\s', '', body).strip(';'),
                'changed export identities ' + unit)
        seen, decls = [], []
        pattern = r'^let\s+(\w+)\s*=\s*(prove\s*\(|new_definition|new_recursive_definition\s+\w+)\s*`([^`]+)`'
        for name, form, quotation in re.findall(pattern, text, re.M):
            q = unit+'.'+name
            require(q in bindings and bindings[q]['quotation'] == quotation, 'wrong quotation ' + q)
            if form.startswith('prove'):
                require(q in row['expected_exports'] and bindings[q]['export_array'] == array['array'],
                        'undeclared proof ' + q)
                seen.append(q)
            else:
                d = bindings[q]
                match = re.match(r'\s*\(?\s*(?:![^.]+\.\s*)?(source_\w+)\b', quotation)
                require(match and d['head'] == match[1] and d['kind'] == form.split()[0],
                        'wrong declaration ' + q)
                if d['kind'] == 'new_recursive_definition':
                    require(row['order'] not in recursive, 'extra recursive definition')
                    recursive[row['order']] = (d['head'], d['quotation_sha256'])
                decls.append(q)
        require(Counter(seen) == Counter(row['expected_exports']) and decls == row['declaration_bindings'],
                'missing, duplicate or changed binding ' + unit)
    require(recursive == {i: pair for i, pair in RECURSIVE.items() if i <= last},
            'unexpected recursion')


def observer(plan):
    """Expand the original observer using authenticated unaltered quotations."""
    text = read(CLOUD/'hol_knot_audit.ml.in', CHECKERS['hol_knot_audit.ml.in']).decode()
    text = text.replace('KNOT_', 'IRUN_')
    exports = ['("%s", %s)' % (r['name'], json.dumps(r['quotation'])) for r in plan['expected_exact_exports']]
    arrays = []
    for row in plan['ordered_sources']:
        u = row['unit']
        a, = row['original_export_arrays']
        arrays.append(f'List.map (fun (n,th) -> "{u}." ^ n,th) {u}.{a["array"]}')
    definitions = []
    for entry in plan['expected_exact_declaration_bindings']:
        name = entry['name']
        head = entry['head'] if entry['kind'] == 'new_recursive_definition' else ''
        definitions.append(f'("{name}", "{head}", {json.dumps(entry["quotation"])}, {name})')
    witnesses = [f'("{n}", {n})' for n in WITNESSES]
    for key, entries in [('EXPECTED', exports), ('ARRAYS', arrays),
                         ('DECLARATIONS', definitions), ('WITNESSES', witnesses)]:
        text = text.replace('@@'+key+'@@', ';\n'.join(entries))
    relation, = plan['expected_inductive_bindings']
    quote = json.dumps(relation['quotation'])
    extra = f'  if name = "{WITNESSES[0]}" then check "RULES" name (recursive name "{HEAD}" {quote}) th;\n'
    spot = '    if hyp th <> [] || frees (concl th) <> [] then failwith ("open type witness " ^ name);'
    require(text.count(spot) == 1 and '@@' not in text, 'unexpected IRUN observer layout')
    return text.replace(spot, extra+spot).encode()


def continuation(units):
    """Assemble one registry guard and the prior abbreviation monitor."""
    def fragment(name, key):
        tree = ast.parse(read(CLOUD/name, CHECKERS[name]))
        item, = [n for n in tree.body if isinstance(n, ast.Assign) and len(n.targets) == 1
                 and isinstance(n.targets[0], ast.Name) and n.targets[0].id == key]
        return ast.literal_eval(item.value)
    require(units[0] == UNIT and units[-2:] == [AUDITOR, TERMINAL]
            and len(set(units)) == len(units), 'wrong IRUN controls')
    registry = fragment('hol_knot_inductive.py', 'REGISTRY')
    require(digest(registry.encode()) == 'f96df86f057d1f74320e1ee764580b2db9d883464fc66515cbbb12bc1d4825da',
            'altered registration monitor')
    registry = registry.replace('@@RELATIONS@@', json.dumps(UNIT))
    block = fragment('replay_hol_stage3.py', 'CONTINUE').replace('stage 3', 'installer').replace('STAGE3_', 'IRUN_')
    block = block.replace('  let load seen name =', '  checked_abbrevs "BEFORE";\n  let load seen name =')
    block = block.replace('    check_state ();', '    check_state ();\n    observe_relations name;')
    location = '    Printf.printf "IRUN_UNITS'
    block = block.replace(location, '    checked_abbrevs name;\n'+location)
    block = block.replace('emit_state "TERMINAL"', 'emit_state "IRUN"')
    block = block.replace('@@LOADS@@', ';'.join(map(json.dumps, units)))
    result = registry + fragment('hol_knot_abbrevs.py', 'MONITOR') + block
    require('@@' not in result and result.count('IRUN_REGISTER') == 1 and
            result.index('Dynlink.loadfile') < result.index('    observe_relations name;')
            < result.index('    checked_abbrevs name;') < result.index(location), 'missing registry check')
    return result.encode()


def recipe(prior, last=LAST):
    require(type(last) is int and FIRST <= last <= LAST and prior[-2:] == PREVIOUS, 'unreviewed predecessor')
    for name, pin in CHECKERS.items():
        read(CLOUD/name, pin)
    plan = catalog.select(FIRST, last, prior)
    units = [x['unit'] for x in plan['ordered_sources']] + [AUDITOR, TERMINAL]
    require(len(set(x.lower() for x in prior+units)) == len(prior+units), 'duplicate registry entry')
    files, opens = {}, {}
    for r in plan['ordered_sources']:
        u, src = r['unit'], r['source']
        files[u.lower()+'.ml'] = read(catalog.base.local(src['path']), src['sha256'])
        opens[u] = plan['interface_plan']['source_visibility_candidates'][u]['candidate_additional_opens']
    source_review(plan, files)
    files[AUDITOR.lower()+'.ml'] = observer(plan)
    files[TERMINAL.lower()+'.ml'] = b'let () = print_endline "IRUN_END"\n'
    files['knot-plan.json'] = encoded(plan)
    control = continuation(units)
    if last == LAST:
        require(digest(files['knot-plan.json']) == PLAN_SHA and digest(files[AUDITOR.lower()+'.ml']) == OBSERVER_SHA
                and digest(control) == CONTINUATION_SHA, 'changed full-range IRUN controls')
    return plan, files, units, opens, control


def source_fixture(last=LAST):
    plan, files, units, opens, control = recipe(preview_prefix(last), last)
    kinds = Counter(d['kind'] for d in plan['expected_exact_declaration_bindings'])
    groups = sum((len(list(g))+15)//16 for _, g in itertools.groupby(opens.values()))
    delta = sum(kinds.values()) + 1
    return dict(first=FIRST, last=last, sources=len(opens), source_bytes=sum(
                len(files[u.lower()+'.ml']) for u in opens), units=len(units),
                plan_inputs=len(plan['inputs']), expected_commands=6+groups,
                exports=len(plan['expected_exact_exports']), declarations=delta-1, bodies=kinds,
                type_witnesses=0, relation_witnesses=3, inductive_relations=[HEAD],
                expected_abbreviation_snapshots=len(units)+1, expected_new_constants=delta,
                expected_new_definitions=delta, plan_sha256=digest(files['knot-plan.json']),
                observer_sha256=digest(files[AUDITOR.lower()+'.ml']), continuation_sha256=digest(control),
                source_only=True, preview_only=True, predecessor_checked=False,
                component_replay_accepted=False, proof_acceptance=False, full_port_complete=False)


def relation_terms():
    """Derive the head, closure and three witnesses directly from the two clauses.

    Fuel belongs to the CONS premise, so each recursive step can choose it
    afresh. The cases theorem quantifies the non-head variables in source order.
    """
    num, name, expr = map(_type, ('num', 'kname', 'kexpr'))
    mode, env, decl = map(_type, ('source_mode', 'source_full_env', 'kdeclaration'))
    calls, error = map(_type, ('source_calls', 'source_error'))
    seq = lambda ty: _type('list', ty)
    triple = _nested('prod', expr, seq(expr), seq(_type('prod', name, expr)))
    pins = seq(_nested('prod', seq(num), *([triple]*8)))
    result, ds = _type('sum', error, env), seq(decl)
    signature = _fun(mode, pins, ds, env, env, BOOL)
    const, alt = ('c', HEAD, signature), ('v', 'Q', signature)
    m, p, xs, before, after = (('v', n, ty) for n, ty in
          [('m', mode), ('p', pins), ('xs', ds), ('before', env), ('after', env)])
    d, tail, mid, fuel = (('v', n, ty) for n, ty in
          [('d', decl), ('tail', ds), ('mid', env), ('fuel', num)])
    nil = ('c', 'NIL', ds)
    cons = _app(('c', 'CONS', _fun(decl, ds, ds)), d, tail)
    knot = _app(('c', 'source_pureKnot', _fun(mode, num, calls)), m, fuel)
    step = _app(('c', 'source_checkFullDecl', _fun(calls, pins, env, decl, result)), knot, p, before, d)
    ok = _eq(result, step, _app(('c', 'INR', _fun(env, result)), mid))
    args = [m, p, xs, before, after]
    conj = lambda a, b: _join('/\\', a, b)

    def premise(rel):
        return conj(ok, _app(rel, m, p, tail, mid, after))

    def introduction(rel):
        base = _all([m, p, before], _app(rel, m, p, nil, before, before))
        step = _implies(premise(rel), _app(rel, m, p, cons, before, after))
        return conj(base, _all([m, p, d, tail, before, mid, after, fuel], step))

    def equation(rel):
        empty = conj(_eq(ds, xs, nil), _eq(env, after, before))
        nonempty = _bind('?', [d, tail, mid, fuel], conj(_eq(ds, xs, cons), premise(rel)))
        return _join('\\/', empty, nonempty)

    now, possible = _app(const, *args), _app(alt, *args)
    closed = _all(args, _implies(equation(alt), possible))
    least = _bind(None, args, _all([alt], _implies(closed, possible)))
    induction = _all([alt], _implies(introduction(alt), _all(args, _implies(now, possible))))
    cases = _all(args, _eq(BOOL, now, equation(const)))
    return signature, _alpha(_eq(signature, const, least)), list(map(_alpha, (introduction(const), induction, cases)))


def check_relation(old, new, plan, audit, checked, registered, rows):
    """Verify the actual IRUN_REGISTER and five auxiliary observer records.

    The enclosing reviewer must supply the single registration immediately
    following IRUN_LOADING of UNIT and the ordered five rows just before
    IRUN_COMPLETE. Check every ordinary observation separately.
    """
    n = len(plan['expected_exact_declaration_bindings'])
    require(plan['first'] == FIRST and plan['ordered_sources'][0]['unit'] == UNIT
            and [d['head'] for d in plan['expected_inductive_bindings']] == [HEAD],
            'wrong inductive segment')
    require(len(rows) == 5 and len(rows[0]) == 4 and rows[0][:3] == ['IRUN_HEAD', WITNESSES[0], HEAD]
            and len(rows[1]) == 6 and rows[1][:4] == ['IRUN_RULES', WITNESSES[0], '0', '0'],
            'missing relation parse')
    require(all(len(row) == 5 for row in rows[2:])
            and registered == ['IRUN_REGISTER', UNIT, *[row[-1] for row in rows[2:]]],
            'inconsistent inductive registry triple')
    ty, definition, expected = relation_terms()
    require(HEAD not in old['constants'] and old['types'] == new['types']
            and old['type_rows'] == new['type_rows'] and new['constants'].get(HEAD) == ty
            and new['constant_rows'][n:] == [(HEAD, ty)] + old['constant_rows'], 'wrong relation type or position')
    defs = new['terms']['DEFINITION']
    require(len(defs) == n+1+len(old['terms']['DEFINITION'])
            and defs[n+1:] == old['terms']['DEFINITION']
            and defs[n]['free_variables'] == 0 and defs[n]['alpha'] == definition,
            'wrong least relation equation or registration position')
    for key in ('AXIOM', 'REWRITE'):
        require(old['terms'][key] == new['terms'][key], 'changed ' + key)

    def decode(raw, free=0):
        return _term(raw, new['types'], new['constants'], free)['alpha']

    def reopen(tree):
        if tree == ('c', HEAD, ty):
            return ('free', HEAD, ty)
        if not isinstance(tree, tuple):
            return tree
        return tuple(map(reopen, tree))

    require(decode(rows[0][3], 1) == reopen(expected[0])
            and decode(rows[1][4]) == decode(rows[1][5]) == expected[0]
            and rows[1][5] == rows[2][-1], 'wrong source relation rule parse')
    proofs = {}
    for key, term, row in zip(WITNESSES, expected, rows[2:], strict=True):
        require(len(row) == 5 and row[:4] == ['IRUN_WITNESS', key, '0', '0']
                and decode(row[4]) == term, 'changed inductive witness ' + key)
        proofs[key] = row[4]
    require(audit['auxiliary_witnesses'] == proofs and not audit['witnesses']
            and checked['relation_witnesses'] == 3 and checked['type_witnesses'] == 0
            and checked['inductive_relations'] == [HEAD], 'wrong witness coverage')
    require(audit['combined_registrations'] == dict(new_constants=n+1, new_definitions=n+1,
            auxiliaries=[HEAD], types=[], relations=[HEAD]), 'wrong combined registration inventory')
    ordinary = audit['ordinary_registrations']
    require(ordinary['new_constants'] == ordinary['new_definitions'] == n
            and ordinary['new_types'] == checked['new_types'] == {}
            and audit['registrations'] == dict(ordinary, new_constants=n+1, new_definitions=n+1)
            and checked['new_constants'] == checked['new_definitions'] == n+1, 'wrong combined counts')
    return {key: digest(bytes.fromhex(value)) for key, value in proofs.items()}


BASE = (3, 2558, 34, 83, 2718)
PREFIXES = ('CLOUD_', '[NATIVE ', 'STAGE2_', '[DYNAMIC RESTORE STAGE2 ', 'STAGE3_', 'KNOT_',
            'HSET_', 'NEXT_', 'PINS_', 'HABS_', 'POST_', 'NAT_', 'LFP_', 'IRUN_')


def after_counts(plan):
    n = len(plan['expected_exact_declaration_bindings']) + 1
    return BASE[0], BASE[1]+n, BASE[2], BASE[3], BASE[4]+n


def protocol(path):
    """Preserve every observed family, including the previous abbreviation rows."""
    phase = None
    with path.open('rb') as f:
        for raw in f:
            line = raw.decode()
            require(line.endswith('\n') and line.splitlines() == [line[:-1]] and not any(x in line for x in
                    ('\r', '\0', 'Fatal error:', 'Exception:', 'Error in included file')), 'bad raw log')
            line = line[:-1]
            if (phase, line) in (('NAT', 'LFP_BEGIN'), ('LFP', 'IRUN_BEGIN')):
                phase = None
            if line.startswith(('CLOUD_STAGE2_STATE_TERM\tNAT\t', 'CLOUD_STAGE2_STATE_TERM\tLFP\t',
                                'CLOUD_STAGE2_STATE_TERM\tIRUN\t')):
                phase = line.split('\t', 2)[1]
            require(phase is None or line.startswith('CLOUD_STAGE2_STATE_'), 'interrupted terminal state')
            if line.startswith(PREFIXES):
                yield line


def raw_review(old_log, log, prior, units, audit, plan, check_operations):
    """Stream all prior observations, then check each abbreviation and Dynlink transition."""
    require(prior[-2:] == PREVIOUS and units == [r['unit'] for r in plan['ordered_sources']]+[AUDITOR, TERMINAL]
            and len(set(prior+units)) == len(prior+units), 'wrong IRUN load order')
    with old_log.open('rb') as f, log.open('rb') as g:
        require(prefix_digest(f) == prefix_digest(g), 'changed HOL prefix')
    now = protocol(log)
    old_rows, operations = [], []
    boundaries = 0
    for old in protocol(old_log):
        boundaries += int(old == 'LFP_BEGIN')
        require(not old.startswith('IRUN_') and next(now, None) == old, 'changed predecessor protocol')
        if old.startswith(('NAT_EXPORT\t', 'NAT_MULTI_PARSE\t', 'NAT_DECLARATION\t')):
            operations.append(old.split('\t'))
        if old.startswith('CLOUD_STAGE2_STATE_') and old.split('\t', 2)[1:2] == ['LFP']:
            old_rows.append(old)
        elif old_rows:
            raise ValueError('trailing predecessor observation')
    def snapshot(rows, phase, counts):
        require(rows and rows[-1].split('\t')[2:] == list(map(str, counts)), 'wrong registry size')
        return final_state(rows, phase)
    require(boundaries == 1 and old_rows, 'missing LFP boundary or state')
    middle = snapshot(old_rows, 'LFP', BASE)
    old_rows.clear()
    check_operations(operations, middle)
    operations.clear()
    require(next(now, None) == 'IRUN_BEGIN', 'missing IRUN boundary')
    seq = lambda key: _type('list', _type(key))
    expr, name = _type('kexpr'), _type('kname')
    fields = [expr, seq('kexpr'), _type('list', _type('prod', name, expr))]
    pin = _nested('prod', seq('num'), *[_nested('prod', *fields) for _ in range(8)])
    table = {'source_promise_payload': _type('prod', seq('constant_info'), seq('source_proj_table')),
             'string': seq('char'), 'nat_pin_set': pin}

    def abbreviations(phase):
        for i, (key, ty) in enumerate(sorted(table.items())):
            row = next(now, '').split('\t')
            require(len(row) == 5 and row[:4] == ['HABS_ROW', phase, str(i), key.encode().hex()],
                    'wrong abbreviation ' + phase)
            d = terms.Decoder(terms.unhex(row[4]), middle['types'])
            require(d.ty() == ty, 'changed expansion ' + key)
            d.finish()
        require(next(now, '').split('\t') == ['HABS_END', phase, str(len(table))], 'missing snapshot')
    abbreviations('BEFORE')
    formulas = deque()
    seen = list(prior)
    for u in units:
        require(next(now, None) == 'IRUN_LOADING\t'+u, 'wrong load '+u)
        if u == UNIT:
            registration = next(now, '').split('\t')
            require(len(registration) == 5 and registration[:2] == ['IRUN_REGISTER', UNIT],
                    'expected inductive registration after first load')
            formulas.append(registration)
        if u == AUDITOR:
            for line in now:
                if line == 'IRUN_COMPLETE':
                    break
                formulas.append(line.split('\t'))
            else:
                raise ValueError('missing observer completion')
        if u == TERMINAL:
            require(next(now, None) == 'IRUN_END', 'wrong terminal')
        abbreviations(u)
        seen.append(u)
        require(next(now, '').split('\t') == ['IRUN_UNITS', u, *sorted(seen)], 'wrong registry '+u)
    state = snapshot(list(now), 'IRUN', after_counts(plan))
    require(all('nat_pin_set' not in x['types'] for x in (state, middle)) and
            audit['abbreviations'] == dict(snapshots=len(units)+1, added=[], final_names=sorted(table),
                                           full_port_complete=False), 'wrong abbreviation audit')
    for registry in (state, middle):
        constants = registry['constants']
        require(constants['source_natPin_toolchain'] == _fun(pin, seq('num')), 'wrong toolchain projection')
        for op in ('div', 'mod', 'gcd', 'land', 'lor', 'xor', 'shiftLeft', 'shiftRight'):
            for suffix, ty in zip(('Pin', 'Proofs', 'TypePins'), fields, strict=True):
                require(constants['source_natPin_'+op+suffix] == _fun(pin, ty), 'wrong accessor')
        for suffix, ty in zip(('DeclPin', 'CertProofs', 'TypePins'), fields, strict=True):
            require(constants['source_divMod'+suffix] == _fun(pin, name, ty), 'wrong selector')
    return middle, state, formulas


def mathematical_review(middle, state, plan, audit, checked, records):
    """Reconcile typed terms directly against the raw matching protocol rows."""
    def take(*expected, extra=0):
        require(records, 'truncated audit')
        row = records.popleft()
        require(len(row) == len(expected)+extra and row[:len(expected)] == list(expected),
                'unexpected observer record ' + str(expected[:2]))
        return row[len(expected):]

    def decode(raw, free=0):
        return terms._term(raw, state['types'], state['constants'], free)

    require(records and records[0][:2] == ['IRUN_REGISTER', UNIT], 'missing IRUN registration')
    registered = records.popleft()
    binders, fresh, declarations = {}, [], {}
    number = len(plan['expected_exact_declaration_bindings'])
    for key, kind, table in (('exports','IRUN_EXPORT','expected_exact_exports'),
                                    ('declarations','IRUN_DECLARATION','expected_exact_declaration_bindings')):
        require(len(audit[key]) == len(plan[table]) == checked[key], 'wrong coverage ' + key)
        binders[key] = []
        for binding, row in zip(plan[table],audit[key],strict=True):
            name = binding['name']
            require(name == row['name'] and row['quotation_sha256'] == binding['quotation_sha256'],
                    'wrong proposition identity ' + name)
            opened = None
            if binding.get('kind') == 'new_recursive_definition':
                opened, = take('IRUN_HEAD',name,binding['head'],extra=1)
            generated = None
            require(records, 'truncated term stream')
            if records[0][0] == 'IRUN_RENAME':
                a,b,raw = take('IRUN_RENAME',name,extra=3)
                fresh.append({'name':name,'from':a,'to':b,'raw':raw})
                generated = (a,b)
            left,right = [decode(x) for x in take(kind,name,'0','0',extra=2)]
            require(terms._public_term(left) == row['expected'] and terms._public_term(right) == row['actual'],
                    'audit bytes differ from runtime ' + name)
            terms._same(left,right,'non-alpha-equivalent term ' + name)
            if left['hex'] != right['hex']:
                binders[key].append(name)
            if generated:
                original = decode(raw)['alpha']
                require(rename(original,a,b) == left['alpha'] and rename(right['alpha'],b,a) == original,
                        'generated type substitution is not reversible ' + name)
            if opened is not None:
                head = binding['head']
                tree = decode(opened,1)['alpha']
                if generated:
                    original = tree
                    tree = rename(original,*generated)
                    require(rename(tree,*reversed(generated)) == original,'irreversible recursive parse')
                require(recursive_body(tree,head,state['constants'][head]) == right['alpha'],
                        'recursive registration mismatch ' + name)
            if key == 'declarations':
                declarations[name] = right['hex']
    require(fresh == audit['renamings'] and len(fresh) == checked['renamings'], 'fresh type coverage')
    witness_hashes = check_relation(middle, state, plan, audit, checked, registered, list(records))
    # The relation is first chronologically and has already been validated at
    # offset number in both reverse-chronological lists. Keep all other rows
    # and the complete constant dictionary for the generic declaration audit.
    reduced = dict(state, constant_rows=state['constant_rows'][:number]+state['constant_rows'][number+1:])
    definitions = state['terms']['DEFINITION']
    reduced['terms'] = dict(state['terms'], DEFINITION=definitions[:number]+definitions[number+1:])
    delta = check_delta(middle, reduced, plan, declarations, {})
    require(delta == audit['ordinary_registrations'] and delta['full_port_complete'] is False,
            'ordinary registration report differs from typed state')
    bodies = Counter(delta['declaration_bodies'].values())
    require(bodies == Counter(x['kind'] for x in plan['expected_exact_declaration_bindings'])
            and not delta['constructor_links'] and not delta['bijections'] and not delta['witnesses'],
            'unexpected registration counts')
    return dict(bodies=bodies, alpha_renamed_declarations=len(binders['declarations']),
                alpha_renamed_exports=len(binders['exports']), binder_changes=binders,
                generated_type_renamings=[r['name'] for r in fresh],
                inductive_relations=[HEAD], relation_witnesses=len(WITNESSES),
                relation_witness_sha256=witness_hashes)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--last', type=int, default=LAST)
    print(json.dumps(source_fixture(parser.parse_args().last), sort_keys=True, indent=2))
