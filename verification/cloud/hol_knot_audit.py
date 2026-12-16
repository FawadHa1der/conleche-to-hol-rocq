"""Check a HOL knot registration delta using decoded kernel states.

The caller authenticates the ordered replay, verifies zero hypotheses, and
compares the source quotations to the actual theorem conclusions. This check
relates those same untouched conclusions to the underlying kernel extensions.
"""
from check_hol_stage2_delta import applications, check_declaration
from hol_knot_types import check_types
from hol_stage2_linux_audit_v1 import _same_terms, _term, require


# The selector separates declarations and types. Restore their interleaving
# from the pinned source order. Both types in source_split_checks.ml precede
# the same declaration, in the order given by expected_type_bindings.
_BEFORE = {
    'source_memo_lane': 'source_modeUnary',
    'source_cached_calls': 'source_cachedCallWhnfCore',
    'source_frozen_base': 'source_frozenBaseFind',
    'source_indexed_env': 'source_indexedEnv',
    'source_cached_whnf_step': 'source_betaPeelTerm',
    'source_split_kind': 'source_splitGroupKind',
    'source_split_group': 'source_splitGroupKind',
    'source_lfp_datum': 'source_lfpNames',
}


def _registration_order(plan, links):
    """Reconstruct chronological order before HOL prepends registrations."""
    before = {}
    for row in plan['expected_type_bindings']:
        name = row['name']
        public = [c['name'] for c in row['constructors']]
        generated = [links[n] for n in public]
        before.setdefault(_BEFORE[name], []).extend(
            ['_mk_' + name, '_dest_' + name, *generated, *public])
    names = []
    for row in plan['expected_exact_declaration_bindings']:
        names.extend(before.pop(row['head'], []))
        names.append(row['head'])
    require(not before and len(set(names)) == len(names), 'incomplete or repeated registration')
    return names


def _extension(old, new, key):
    count = len(new[key]) - len(old[key])
    require(count >= 0 and new[key][count:] == old[key], 'changed prior ' + key)
    return new[key][:count]


def _direct_head(name, equation, ty):
    """Require a full-scheme equation binding precisely its distinct parameters."""
    count = 0
    while equation[0] == 'a' and equation[1][:2] == ('c', '!') and equation[2][0] == 'l':
        count += 1
        equation = equation[2][2]
    eq, sides = applications(equation)
    require(eq[:2] == ('c', '=') and len(sides) == 2, 'not an equation ' + name)
    head, args = applications(sides[0])
    require(head == ('c', name, ty) and len(args) == count
            and all(arg[0] == 'bound' for arg in args)
            and sorted(arg[1] for arg in args) == list(range(count)),
            'unexpected declaration parameters ' + name)


def check_delta(old, new, plan, declarations, witnesses):
    """Take validate_full_state results and ordered qualified-name → hex tables."""
    bindings = plan['expected_exact_declaration_bindings']
    require(list(declarations) == [r['name'] for r in bindings], 'wrong declaration sequence')
    require(list(witnesses) == plan['expected_type_witnesses'], 'wrong datatype witness sequence')
    for kind in ('AXIOM', 'REWRITE'):
        _same_terms(old['terms'][kind], new['terms'][kind], 'changed ' + kind)
    prior = old['terms']['DEFINITION']
    current = new['terms']['DEFINITION']
    count = len(current) - len(prior)
    require(count >= 0, 'lost primitive definitions')
    _same_terms(prior, current[count:], 'prior definitions changed')
    definitions = current[:count]
    types = _extension(old, new, 'type_rows')
    constants = _extension(old, new, 'constant_rows')
    info = check_types(plan, new, definitions, witnesses)
    require(types == list(reversed(info['new_types'].items())), 'unexpected type extension')
    names = _registration_order(plan, info['constructor_links'])
    require([n for n, _ in constants] == names[::-1], 'unexpected constant extension')
    # Bijection constants come from new_basic_type_definition. All other
    # constants must have a corresponding closed, full-scheme definition.
    rhs = {r['alpha'][1][2][1]: r['alpha'][2] for r in definitions}
    require(list(rhs) == [n for n in reversed(names) if n not in info['bijections']],
            'wrong primitive definition order')
    bodies = {}
    for row in bindings:
        name, kind = row['head'], row['kind']
        raw = declarations[row['name']]
        if kind == 'new_definition':
            equation = _term(raw, new['types'], new['constants'], 0)['alpha']
            _direct_head(name, equation, new['constants'][name])
        # For recursive definitions this verifies the entire choice predicate
        # and the right-associated tuple of character codes for the head.
        check_declaration(name, kind, raw, rhs[name], new)
        bodies[name] = kind
    return {**info, 'new_definitions': count, 'new_constants': len(constants),
            'declaration_bodies': bodies, 'full_port_complete': False}

