"""Offline controls and independent decoder review for HOL rows 716–1001.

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
from hol_stage2_inductives import _all, _app, _bind, _eq, _fun, _join, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _term, require
from replay_hol_stage2 import CLOUD, prefix_digest
import hol_stage2_linux_audit_v1 as terms
from replay_hol_knot import check_delta, final_state, recursive_body, rename


FIRST, LAST = 716, 1001
UNIT = 'Source_union_rec'
AUDITOR, TERMINAL = 'Native_decoder_export_audit', 'Native_decoder_end'
PREVIOUS = ['Native_irun_export_audit', 'Native_irun_end']
DEFERRED = {603:'Source_container_generated_history',604:'Source_container_recursor_history',
            606:'Source_container_history_state',612:'Source_generated_recursor_history'}
PENDING_HEADS = {'source_containerGeneratedHistory','source_containerRecursorHistoryState',
                 'source_containerHistoryState','source_containerAvailableHistoryState',
                 'source_generatedRecursorHistory'}
UNION = {
    'c_unionTagged': 'e86e6a4766ed9fbff0566bee67b148c0e1206ca95212f1a33a99dd6cfc8186ca',
    'c_unionSet': '130d0e4fecc51bdfcfa0466a4b729a0c3e33d18d13a172fca5dcb7399c6772ed',
}
PLAN_SHA = 'ab852e0f4839641da1b38ab9296a8bc229bede53ad97c93109c8ef87261103a7'
OBSERVER_SHA = 'c4009d6da23f23e931d6d692fd6b49053a0e2f1995374d58504c0e80c1a790d3'
CONTINUATION_SHA = '8e296e325189caa9c58827790896ac797fd5658b5c3cdf9fd343322719d34864'
CATALOG_SHA = 'aee92daa2b854e9c0c8f1218bd8cf7ea224ab9422ffe10e081ee3a03b3cdcdf5'
CHECKERS = {
    'hol_knot_after_sources.py': '5e89ee13fe5e62710c2a8e994838b464164afac555fda3cfdd0f2f4e6221e18c',
    'hol_stage2_fresh_types.py': '27119ef79e51424cca2fe823d5a3d31d1a1762929d683d352aea0aafb2d6c309',
    'check_hol_stage2_delta.py': 'efc99182c9c83a92d7cf11a37e2b3271a9407fda93a05f8b8098e5c4b1704a2c',
    'check_hol_stage3_delta.py': '6dd3f186ad88e25398ebf28d4cad9022a7e49c6514720c19e64c097d73ad8e5e',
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

RECURSIVE = [
    (828, 'source_teleAcc', '7d57be9139c98bdeb6af9c62a6c8b9a045355b50afdb6e72b6e1504fa248ea55'),
    (829, 'source_nestedTelescopeSteps', '3a4aa3c5f017ca750ac3b183f8e80ae7de86057a4982c326a1e480410a6a71f4'),
    (829, 'source_boundPush', 'd426e9520fb7f029f7e7a06ef00483ac4c7cc0181df0d98bd22bb583e850dc62'),
    (845, 'source_leafPrefixArity', '1c4b209f2b1233f8792d74d9adcb7bbbf72853cafff356e12ed5e2ca36614509'),
    (929, 'source_inferredSpineCert', 'bb60dfc2c98257a66f93ba3c16559ed097a4120309569ae3223e0e570cdbca42'),
    (985, 'source_annotationsResolve', 'fced0a7683a96b751c6cc1b8ea62aae521b4459109be0f827f77f493c9ebe7ce'),
    (986, 'source_termProjections', '97c3709b39a4b324adab6f7b347404523e65a95a2dff7a9a05751fb737470822'),
]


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
    require(type(last) is int and FIRST <= last <= LAST, 'outside decoder review')
    rows = archive()
    extra = {u for r in rows[FIRST-1:last] for u in r['dependency_units']} - {r['unit'] for r in rows}
    return [r['unit'] for r in rows[:FIRST-1] if r['order'] not in DEFERRED] + sorted(extra) + PREVIOUS


def verify_visibility(row, vis, text, plan):
    """The only ST_PIV_CONGR visible here comes from Con_leche."""
    if row['order'] != 735:
        require('resolution' not in vis, 'unexpected provider conflict')
        return
    require(row['unit'] == 'Source_call_domain_reading'
            and row['dependencies']['current_source_open_order'][:2] == ['Con_leche', 'Nat_install']
            and 'MATCH_MP_TAC ST_PIV_CONGR' in text
            and vis.get('resolution') == dict(symbol='ST_PIV_CONGR', chosen='Con_leche',
                other='Nat_install.Make', reason='the second binding is internal to a functor'),
            'wrong ST_PIV_CONGR resolution')
    def provider(name, sha):
        path = CLOUD.parents[1]/'hol-light'/name
        require(plan['inputs'][str(path)] == sha, 'unbound provider ' + name)
        return read(path, sha).decode()
    con = provider('con_leche.ml', 'b9cd76866cb87125cc2963cae26b5365e8829ddc354e8705e63b73fb490e6258')
    nat = provider('nat_install.ml', '04fd27f167744e20487681bcd5b808165e6d6d5608299b62121f75bcccf87ef2')
    require(len(re.findall(r'^let ST_PIV_CONGR = prove\b', con, re.M)) == 1
            and len(re.findall(r'^let ST_PIV_CONGR\b', nat, re.M)) == 1
            and re.search(r'^module Make \(Checker : sig val facts : \(string \* thm\) list end\) = struct'
                          r'.*?^let ST_PIV_CONGR = fact "ST_PIV_CONGR";;.*?^end;;\s*\Z', nat, re.M | re.S),
            'unexpected provider scope')


def union_source(plan):
    decls = [d for d in plan['expected_exact_declaration_bindings'] if d['unit'] == UNIT or d['head'] in UNION]
    require(decls == plan['expected_exact_declaration_bindings'][:2]
            and [d['head'] for d in decls] == list(UNION), 'wrong union order')
    for d in decls:
        require(d['unit'] == UNIT and d['head'] == d['local_name'] and d['kind'] == 'new_definition'
                and digest(d['quotation'].encode()) == d['quotation_sha256'] == UNION[d['head']],
                'wrong disjoint union definition')


def source_review(plan, files):
    """Verify original order, coverage, bytes, binding sites and exports."""
    rows, last = plan['ordered_sources'], plan['last']
    require(plan['first'] == FIRST and type(last) is int and FIRST <= last <= LAST
            and [r['order'] for r in rows] == list(range(FIRST, last+1))
            and rows[0]['unit'] == UNIT and not plan['expected_inductive_bindings']
            and not plan['expected_abbreviations'] and not plan['expected_type_bindings']
            and not plan['expected_type_witnesses'] and plan['proof_acceptance'] is False
            and plan['full_port_complete'] is False, 'wrong decoder scope')
    bindings = {}
    for key, roster in [('expected_exact_exports', 'expected_exports'),
                        ('expected_exact_declaration_bindings', 'declaration_bindings')]:
        entries = plan[key]
        require([d['name'] for d in entries] == [v for row in rows for v in row[roster]],
                'changed roster ' + key)
        for d in entries:
            require(d['name'] not in bindings
                    and d['name'] == d['unit']+'.'+d['local_name']
                    and 'historical_quotation' not in d and digest(d['quotation'].encode()) == d['quotation_sha256'],
                    'changed or duplicate source quotation')
            bindings[d['name']] = d
    union_source(plan)
    recursive = []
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
        require(not vis['unresolved'] and set(opens) <= set(row['dependency_units'])
                and opens == list(dict.fromkeys(deps['additional_recorded_compile_opens'] + inferred))
                and vis['recorded_compile_opens'] == deps['additional_recorded_compile_opens']
                and re.findall(r'^open\s+(\w+)\s*;;', text, re.M) == deps['current_source_open_order'],
                'changed opens ' + unit)
        verify_visibility(row, vis, text, plan)
        require(len(re.findall(r'\bnew_inductive_definition\b', text)) == 0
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
                match = re.match(r'\s*\(?\s*(?:![^.]+\.\s*)*(source_\w+|c_unionTagged|c_unionSet)\b', quotation)
                require(match and d['head'] == match[1] and d['kind'] == form.split()[0],
                        'wrong declaration ' + q)
                if d['kind'] == 'new_recursive_definition':
                    recursive.append((row['order'], d['head'], d['quotation_sha256']))
                decls.append(q)
        require(Counter(seen) == Counter(row['expected_exports']) and decls == row['declaration_bindings'],
                'missing, duplicate or changed binding ' + unit)
    require(recursive == [entry for entry in RECURSIVE if entry[0] <= last],
            'unexpected recursion')


def observer(plan):
    """Expand the original observer using authenticated unaltered quotations."""
    text = read(CLOUD/'hol_knot_audit.ml.in', CHECKERS['hol_knot_audit.ml.in']).decode()
    text = text.replace('KNOT_', 'DECODER_')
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
    witnesses = []
    for key, entries in [('EXPECTED', exports), ('ARRAYS', arrays),
                         ('DECLARATIONS', definitions), ('WITNESSES', witnesses)]:
        text = text.replace('@@'+key+'@@', ';\n'.join(entries))
    require('@@' not in text, 'wrong decoder observer')
    return text.encode()


def continuation(units):
    """Assemble one registry guard and the prior abbreviation monitor."""
    def fragment(name, key):
        tree = ast.parse(read(CLOUD/name, CHECKERS[name]))
        item, = [n for n in tree.body if isinstance(n, ast.Assign) and len(n.targets) == 1
                 and isinstance(n.targets[0], ast.Name) and n.targets[0].id == key]
        return ast.literal_eval(item.value)
    require(units[0] == UNIT and units[-2:] == [AUDITOR, TERMINAL]
            and len(set(units)) == len(units), 'wrong decoder controls')
    registry = fragment('hol_knot_inductive.py', 'REGISTRY')
    require(digest(registry.encode()) == 'f96df86f057d1f74320e1ee764580b2db9d883464fc66515cbbb12bc1d4825da',
            'altered registration monitor')
    registry = registry.replace('@@RELATIONS@@', '').replace('IRUN_REGISTER', 'DECODER_REGISTER')
    block = fragment('replay_hol_stage3.py', 'CONTINUE').replace('stage 3', 'installer').replace('STAGE3_', 'DECODER_')
    block = block.replace('  let load seen name =', '  checked_abbrevs "BEFORE";\n  let load seen name =')
    block = block.replace('    check_state ();', '    check_state ();\n    observe_relations name;')
    location = '    Printf.printf "DECODER_UNITS'
    block = block.replace(location, '    checked_abbrevs name;\n'+location)
    block = block.replace('emit_state "TERMINAL"', 'emit_state "DECODER"')
    block = block.replace('@@LOADS@@', ';'.join(map(json.dumps, units)))
    result = registry + fragment('hol_knot_abbrevs.py', 'MONITOR') + block
    require('@@' not in result and result.count('DECODER_REGISTER') == 1 and
            result.index('Dynlink.loadfile') < result.index('    observe_relations name;')
            < result.index('    checked_abbrevs name;') < result.index(location), 'missing registry check')
    return result.encode()


def recipe(prior, last=LAST):
    require(type(last) is int and FIRST <= last <= LAST and prior[-2:] == PREVIOUS, 'unreviewed predecessor')
    for name, pin in CHECKERS.items():
        read(CLOUD/name, pin)
    rows = archive()
    known = set(prior)
    prefix = [r['unit'] for r in rows[:FIRST-1] if r['order'] not in DEFERRED]
    catalogue = {r['unit'] for r in rows}
    tail = set(prefix[-144:])
    require([r['unit'] for r in rows[:FIRST-1] if r['order'] in DEFERRED] == list(DEFERRED.values())
            and known & catalogue == set(prefix) and len(known) == len(prior)
            and [u for u in prior if u in tail] == prefix[-144:],
            'different IRUN registry or unresolved history set')
    # Obtain the exact catalogue selection with its original source IDs.
    # Only the real predecessor registry is used for availability and replay.
    plan = catalog.select(FIRST, last, [r['unit'] for r in rows[:FIRST-1]] + sorted(known-catalogue))
    for row in plan['ordered_sources']:
        require(set(row['dependency_units']) <= known,'missing decoder prerequisite')
        known.add(row['unit'])
    units = [x['unit'] for x in plan['ordered_sources']] + [AUDITOR, TERMINAL]
    require(len(set(x.lower() for x in prior+units)) == len(prior+units), 'duplicate registry entry')
    files, opens = {}, {}
    for r in plan['ordered_sources']:
        u, src = r['unit'], r['source']
        data = read(catalog.base.local(src['path']), src['sha256'])
        terms = ' '.join(re.findall(r'\x60([^\x60]+)\x60',data.decode('ascii')))
        require(PENDING_HEADS.isdisjoint(re.findall(r'\b\w+\b',terms)),'pending history quotation')
        files[u.lower()+'.ml'] = data
        opens[u] = plan['interface_plan']['source_visibility_candidates'][u]['candidate_additional_opens']
    source_review(plan, files)
    files[AUDITOR.lower()+'.ml'] = observer(plan)
    files[TERMINAL.lower()+'.ml'] = b'let () = print_endline "DECODER_END"\n'
    files['knot-plan.json'] = encoded(plan)
    control = continuation(units)
    if last == LAST:
        require(digest(files['knot-plan.json']) == PLAN_SHA and digest(files[AUDITOR.lower()+'.ml']) == OBSERVER_SHA
                and digest(control) == CONTINUATION_SHA, 'changed full-range decoder controls')
    return plan, files, units, opens, control


def source_fixture(last=LAST):
    plan, files, units, opens, control = recipe(preview_prefix(last), last)
    kinds = Counter(d['kind'] for d in plan['expected_exact_declaration_bindings'])
    groups = sum((len(list(g))+15)//16 for _, g in itertools.groupby(opens.values()))
    delta = sum(kinds.values())
    return dict(first=FIRST, last=last, deferred_orders=list(DEFERRED), contiguous_through=602,
                sources=len(opens), source_bytes=sum(
                len(files[u.lower()+'.ml']) for u in opens), units=len(units),
                plan_inputs=len(plan['inputs']), expected_commands=6+groups,
                exports=len(plan['expected_exact_exports']), declarations=delta, bodies=kinds,
                type_witnesses=0, relation_witnesses=0, inductive_relations=[],
                expected_abbreviation_snapshots=len(units)+1, expected_new_constants=delta,
                expected_new_definitions=delta, plan_sha256=digest(files['knot-plan.json']),
                observer_sha256=digest(files[AUDITOR.lower()+'.ml']), continuation_sha256=digest(control),
                source_only=True, preview_only=True, predecessor_checked=False,
                component_replay_accepted=False, proof_acceptance=False, full_port_complete=False)


BASE = (3, 2601, 34, 83, 2761)
LFP_BASE = (3, 2558, 34, 83, 2718)
PREFIXES = ('CLOUD_', '[NATIVE ', 'STAGE2_', '[DYNAMIC RESTORE STAGE2 ', 'STAGE3_', 'KNOT_',
            'HSET_', 'NEXT_', 'PINS_', 'HABS_', 'POST_', 'NAT_', 'LFP_', 'IRUN_', 'DECODER_')
RELATION_FIELDS = ('IRUN_REGISTER', 'IRUN_EXPORT', 'IRUN_DECLARATION', 'IRUN_HEAD', 'IRUN_RENAME',
                   'IRUN_RULES', 'IRUN_WITNESS')
ORDER_THEOREM = 'Source_generated_arguments.SOURCE_OPEN_PHS_EL'
ORDER_QUOTE = 'ff7d5fa9a6f1c9bd6d664fa3b8211fb8bc40cc4b400ed47c6b086d8b92c2b060'


def after_counts(plan):
    n = len(plan['expected_exact_declaration_bindings'])
    return BASE[0], BASE[1]+n, BASE[2], BASE[3], BASE[4]+n


def protocol(path):
    """Keep all inherited observations intact, including three terminal transitions."""
    phase = None
    with path.open('rb') as f:
        for raw in f:
            line = raw.decode()
            require(line.endswith('\n') and line.splitlines() == [line[:-1]] and not any(x in line for x in
                    ('\r', '\0', 'Fatal error:', 'Exception:', 'Error in included file')), 'bad raw log')
            line = line[:-1]
            if (phase, line) in (('NAT', 'LFP_BEGIN'), ('LFP', 'IRUN_BEGIN'), ('IRUN', 'DECODER_BEGIN')):
                phase = None
            if line.startswith('CLOUD_STAGE2_STATE_'):
                fields = line.split('\t', 2)
                if len(fields) > 1 and fields[1] in ('NAT', 'LFP', 'IRUN', 'DECODER'):
                    require(phase is None or phase == fields[1], 'mixed registry snapshot')
                    phase = fields[1]
            else:
                require(phase is None, 'interrupted terminal state')
            if line.startswith(PREFIXES):
                yield line


def order_constant(audit, state):
    """Recover the concrete num comparison from a pinned, independently verified theorem."""
    theorem, = [x for x in audit['exports'] if x['name'] == ORDER_THEOREM]
    require(theorem['quotation_sha256'] == ORDER_QUOTE, 'wrong inherited comparison quotation')
    tree = _term(theorem['actual']['hex'], state['types'], state['constants'], 0)['alpha']
    num = _type('num')
    for _ in range(3):
        require(tree[0] == 'a' and tree[1][:2] == ('c', '!') and tree[2][:2] == ('l', num),
                'unexpected comparison quantifiers')
        tree = tree[2][2]
    require(tree[0] == tree[1][0] == 'a' and tree[1][1][:2] == ('c', '==>'), 'missing comparison premise')
    test = tree[1][2]
    less = test[1][1]
    require(less[0] == 'c' and less[2] == _fun(num, num, BOOL)
            and test == _app(less, ('bound', 0, num), ('bound', 2, num)), 'wrong natural comparison')
    return less


def union_equations(less):
    """Derive exact primitive equations for the ordered tags and the indexed disjoint union."""
    a, num = ('var', 'A'), _type('num')
    core = _type('set_core', a)
    base = ('v', 'C', core)
    c, i, x = ('v', 'c', num), ('v', 'i', a), ('v', 'x', a)
    def apply(symbol, params, *args):
        return _app(('c', symbol, _fun(core, *params, a)), base, *args)
    def pair(l, r):
        return apply('c_kpair', [a, a], l, r)
    def numeral(n):
        return apply('c_vnat', [num], n)
    def sigma(domain, family):
        return apply('c_sigmaPairs', [a, _fun(a, a)], domain, family)
    def define(name, params, body):
        ty = _fun(*[p[2] for p in params], a)
        return _eq(ty, ('c', name, ty), _bind(None, params, body))
    tagged = define('c_unionTagged', [base, c, i, x], pair(numeral(c), pair(i, x)))
    k, iset, family = ('v', 'k', num), ('v', 'is', _fun(num, a)), ('v', 'X', _fun(num, a))
    tag, n = ('v', 'c', a), ('v', 'n', num)
    member = _join('/\\', _app(less, n, k), _eq(a, tag, numeral(n)))
    pred = _bind(None, [tag], _bind('?', [n], member))
    indices = apply('c_sep', [a, _fun(a, BOOL)], apply('c_omega', []), pred)
    payload = apply('c_app', [a, a], _app(family, c), i)
    fibre = sigma(_app(iset, c), _bind(None, [i], payload))
    by_tag = _app(('c', 'c_natFibre', _fun(core, _fun(num, a), a, a)), base, _bind(None, [c], fibre))
    union = define('c_unionSet', [base, k, iset, family], sigma(indices, by_tag))
    return tagged, union


def check_union(old, state, n, less):
    """Both declarations precede every other new constant and have full A schemes."""
    expected = union_equations(less)
    require(n >= 2 and old['types'] == state['types'] and state['types']['set_core'] == 1,
            'wrong disjoint union type registry')
    for i, (name, equation) in enumerate(zip(UNION, expected, strict=True)):
        ty = equation[1][2][2]
        require(name not in old['constants'] and state['constants'][name] == ty
                and state['constant_rows'][n-i-1] == (name, ty), 'wrong union head or order '+name)
        term = state['terms']['DEFINITION'][n-i-1]
        require(term['free_variables'] == 0 and term['alpha'] == _alpha(equation),
                'wrong union definition '+name)


def raw_review(old_log, log, prior, units, audit, plan, check_operations, check_prior):
    """Stream inherited observations and recheck the IRUN relation against both raw adjacent states."""
    require(prior[-2:] == PREVIOUS and units == [r['unit'] for r in plan['ordered_sources']]+[AUDITOR, TERMINAL]
            and len(set(prior+units)) == len(prior+units), 'wrong decoder load order')
    with old_log.open('rb') as f, log.open('rb') as g:
        require(prefix_digest(f) == prefix_digest(g), 'changed HOL prefix')
    now = protocol(log)
    def snapshot(rows, phase, counts):
        require(rows and rows[-1].split('\t')[2:] == list(map(str, counts)), 'wrong registry size')
        return final_state(rows, phase)
    states = {'LFP': [], 'IRUN': []}
    operations, relation = [], deque()
    boundaries = []
    for old in protocol(old_log):
        require(not old.startswith('DECODER_') and next(now, None) == old, 'changed predecessor protocol')
        if old in ('LFP_BEGIN', 'IRUN_BEGIN'):
            boundaries.append(old)
        if old.startswith(('NAT_EXPORT\t', 'NAT_MULTI_PARSE\t', 'NAT_DECLARATION\t')):
            operations.append(old.split('\t'))
        if old.split('\t', 1)[0] in RELATION_FIELDS:
            relation.append(old.split('\t'))
        if old.startswith('CLOUD_STAGE2_STATE_') and old.split('\t', 2)[1] in states:
            states[old.split('\t', 2)[1]].append(old)
        elif states['IRUN']:
            raise ValueError('trailing predecessor observation')
    require(boundaries == ['LFP_BEGIN', 'IRUN_BEGIN'] and next(now, None) == 'DECODER_BEGIN',
            'missing decoder boundary')
    original = snapshot(states.pop('LFP'), 'LFP', LFP_BASE)
    middle = snapshot(states.pop('IRUN'), 'IRUN', BASE)
    check_operations(operations, original)
    less = check_prior(original, middle, relation)
    del original, operations, relation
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
        require(next(now, None) == 'DECODER_LOADING\t'+u, 'wrong load '+u)
        if u == AUDITOR:
            for line in now:
                if line == 'DECODER_COMPLETE':
                    break
                formulas.append(line.split('\t'))
            else:
                raise ValueError('missing observer completion')
        if u == TERMINAL:
            require(next(now, None) == 'DECODER_END', 'wrong terminal')
        abbreviations(u)
        seen.append(u)
        require(next(now, '').split('\t') == ['DECODER_UNITS', u, *sorted(seen)], 'wrong registry '+u)
    state = snapshot(list(now), 'DECODER', after_counts(plan))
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
    return middle, state, formulas, less


def mathematical_review(middle, state, plan, audit, checked, records, less):
    """Reconcile typed terms directly against the raw matching protocol rows."""
    def take(*expected, extra=0):
        require(records, 'truncated audit')
        row = records.popleft()
        require(len(row) == len(expected)+extra and row[:len(expected)] == list(expected),
                'unexpected observer record ' + str(expected[:2]))
        return row[len(expected):]

    def decode(raw, free=0):
        return terms._term(raw, state['types'], state['constants'], free)

    binders, fresh, declarations = {}, [], {}
    number = len(plan['expected_exact_declaration_bindings'])
    for key, kind, table in (('exports','DECODER_EXPORT','expected_exact_exports'),
                                    ('declarations','DECODER_DECLARATION','expected_exact_declaration_bindings')):
        require(len(audit[key]) == len(plan[table]) == checked[key], 'wrong coverage ' + key)
        binders[key] = []
        for binding, row in zip(plan[table],audit[key],strict=True):
            name = binding['name']
            require(name == row['name'] and row['quotation_sha256'] == binding['quotation_sha256'],
                    'wrong proposition identity ' + name)
            opened = None
            if binding.get('kind') == 'new_recursive_definition':
                opened, = take('DECODER_HEAD',name,binding['head'],extra=1)
            generated = None
            require(records, 'truncated term stream')
            if records[0][0] == 'DECODER_RENAME':
                a,b,raw = take('DECODER_RENAME',name,extra=3)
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

    require(not records and audit['witnesses'] == {} and audit['auxiliary_witnesses'] == {}
            and all(type(checked[key]) is int for key in ('type_witnesses', 'relation_witnesses',
                                                        'new_constants', 'new_definitions', 'renamings'))
            and checked['type_witnesses'] == checked['relation_witnesses'] == 0
            and checked['inductive_relations'] == [], 'unexpected decoder witness or trailing record')
    require(middle['terms']['DEFINITION'] == state['terms']['DEFINITION'][number:]
            and middle['terms']['AXIOM'] == state['terms']['AXIOM']
            and middle['terms']['REWRITE'] == state['terms']['REWRITE'], 'changed earlier term')
    check_union(middle, state, number, less)
    delta = check_delta(middle, state, plan, declarations, {})
    require(delta == audit['registrations'] and delta['full_port_complete'] is False
            and delta['new_constants'] == checked['new_constants'] == number
            and delta['new_definitions'] == checked['new_definitions'] == number
            and delta['new_types'] == checked['new_types'] == {}
            and audit['combined_registrations'] == dict(new_constants=number, new_definitions=number,
               auxiliaries=[], types=[], relations=[]), 'wrong decoder registration summary')
    bodies = Counter(delta['declaration_bodies'].values())
    require(bodies == Counter(x['kind'] for x in plan['expected_exact_declaration_bindings'])
            and not delta['constructor_links'] and not delta['bijections'] and not delta['witnesses'],
            'unexpected registration counts')
    return dict(bodies=bodies, alpha_renamed_declarations=len(binders['declarations']),
                alpha_renamed_exports=len(binders['exports']), binder_changes=binders,
                generated_type_renamings=[r['name'] for r in fresh],
                inductive_relations=[], relation_witnesses=0, checked_union_heads=list(UNION))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--last', type=int, default=LAST)
    print(json.dumps(source_fixture(parser.parse_args().last), sort_keys=True, indent=2))
