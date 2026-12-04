"""Synthetic-only counterexamples for the frozen structural source specification."""
import copy
import json
from source_spec_model import *

results = []
def case(label, fn, reject=False):
    try:
        fn()
    except (ValueError, KeyError) as e:
        if not reject: raise AssertionError(label) from e
        results.append({'case': label, 'expected': 'reject', 'observed': 'reject', 'reason': str(e)})
    else:
        if reject: raise AssertionError('accepted negative: ' + label)
        results.append({'case': label, 'expected': 'accept', 'observed': 'accept'})

z = ['zero']; prop = ['sort', z]; w = name('w')
n = name('Fixture'); const = lambda n: ['const', n, []]
base = {'name': n, 'levelParams': [], 'type': prop}
def decl(tag, **extra): return [tag, {**copy.deepcopy(base), **extra}]
representatives = {
 'axiomInfo': decl('axiomInfo', isUnsafe=False),
 'defnInfo': decl('defnInfo', value=prop, hints=['regular', '0'], safety='safe', all=[n]),
 'thmInfo': decl('thmInfo', value=prop, all=[n]),
 'opaqueInfo': decl('opaqueInfo', value=prop, isUnsafe=False, all=[n]),
 'quotInfo': decl('quotInfo', kind='type'),
 'inductInfo': decl('inductInfo', numParams='0', numIndices='0', all=[n], ctors=[], numNested='0', isRec=False, isUnsafe=False, isReflexive=False),
 'ctorInfo': decl('ctorInfo', induct=n, cidx='0', numParams='0', numFields='0', isUnsafe=False),
 'recInfo': decl('recInfo', all=[n], numParams='0', numIndices='0', numMotives='1', numMinors='1', rules=[{'ctor': n, 'nfields': '0', 'rhs': prop}], k=False, isUnsafe=False),
}
for tag, d in representatives.items():
    case('all_constant_fields_' + tag, lambda d=d: validate('ConstantInfo', d))
    bad = copy.deepcopy(d); bad[1]['unknown'] = False
    case('reject_extra_constant_field_' + tag, lambda bad=bad: validate('ConstantInfo', bad), True)
    bad = copy.deepcopy(d); del bad[1]['type']
    case('reject_missing_constant_type_' + tag, lambda bad=bad: validate('ConstantInfo', bad), True)

expressions = [
 ['bvar', '0'], ['fvar', n], ['mvar', n], prop, const(n), ['app', prop, prop],
 ['lam', n, prop, ['bvar', '0'], 'default'],
 ['forallE', n, prop, ['bvar', '0'], 'instImplicit'],
 ['letE', n, prop, prop, ['bvar', '0'], False],
 ['lit', ['natVal', '9007199254740993']], ['lit', ['strVal', 'λ\u0000']],
 ['mdata', [], prop], ['proj', n, '0', prop]
]
for e in expressions:
    case('expr_constructor_' + e[0] + '_' + str(len(results)), lambda e=e: validate('Expr', e))
for l in [z, ['succ', z], ['max', z, z], ['imax', z, z], ['param', w], ['mvar', n]]:
    case('level_constructor_' + l[0], lambda l=l: validate('Level', l))

rawsub = {'str': '  λ complete backing string  ', 'startPos': '2', 'stopPos': '4'}
syntax = ['ident', ['original', rawsub, '2', rawsub, '4'], rawsub, n,
          [['namespace', n], ['decl', n, ['suffix']]]]
metadata = [{'key': n, 'value': ['ofSyntax', syntax]}, {'key': n, 'value': ['ofInt', '-9007199254740993']}]
for value in [['ofString', 'x'], ['ofBool', False], ['ofName', n], ['ofNat', '0'], ['ofInt', '-1'], ['ofSyntax', syntax]]:
    case('metadata_value_' + value[0], lambda value=value: validate('DataValue', value))
case('metadata_preserves_duplicate_keys_and_order', lambda: validate('Expr', ['mdata', metadata, prop]))
case('syntax_missing', lambda: validate('Syntax', ['missing']))
case('syntax_node', lambda: validate('Syntax', ['node', ['none'], n, [['missing']]]))
case('syntax_atom_synthetic', lambda: validate('Syntax', ['atom', ['synthetic', '1', '2', True], 'atom']))
case('structural_name_distinguishes_dotted_component', lambda: None if key(name('a.b')) != key(name('a', 'b')) else fail('collision'))
case('structural_name_numeric_component', lambda: validate('Name', ['num', n, '9007199254740993']))
for value in [0, True, 1.0, '00', '01', '-0', '+1', '1e3', '１', '1\n', '', '-1']:
    case('invalid_nat_' + repr(value), lambda value=value: validate('Nat', value), True)
case('uint32_max', lambda: validate('UInt32', str(2**32 - 1)))
case('uint32_overflow', lambda: validate('UInt32', str(2**32)), True)
case('lone_surrogate', lambda: validate('String', '\ud800'), True)
case('duplicate_json_key', lambda: duplicate_safe_loads('{"kind":0,"kind":1}'), True)
case('nonfinite_json', lambda: duplicate_safe_loads('{"x":NaN}'), True)
case('unknown_expr', lambda: validate('Expr', ['unknown', prop]), True)
case('wrong_expr_arity', lambda: validate('Expr', ['app', prop]), True)
case('unknown_binder_info', lambda: validate('Expr', ['lam', n, prop, prop, 'hidden']), True)
case('boolean_not_integer', lambda: validate('Bool', 1), True)
case('missing_metadata', lambda: validate('Expr', ['mdata', prop]), True)
case('tuple_not_array', lambda: validate('Name', ('anonymous',)), True)

ty = ['forallE', name('V'), ['sort', ['succ', ['param', w]]],
      ['forallE', name('inst'), prop, ['bvar', '1'], 'instImplicit'], 'default']
case('closed_binders_and_universe', lambda: closed_expr(ty, [w]))
renamed = copy.deepcopy(ty); renamed[1] = name('Other'); renamed[3][1] = name('Another')
case('raw_name_difference_preserved', lambda: None if ty != renamed else fail('raw collapsed'))
case('alpha_binder_names_only', lambda: None if alpha_type(ty, [w]) == alpha_type(renamed, [w]) else fail('alpha differs'))
bad = copy.deepcopy(ty); bad[3][4] = 'default'
case('instance_visibility_not_erased', lambda: None if alpha_type(ty, [w]) != alpha_type(bad, [w]) else fail('erased instance'))
bad2 = copy.deepcopy(ty); bad2[3][3] = ['bvar', '0']
case('binder_indices_not_erased', lambda: None if alpha_type(ty, [w]) != alpha_type(bad2, [w]) else fail('erased premise reference'))
case('free_variable_rejected', lambda: closed_expr(['fvar', n], []), True)
case('expression_meta_rejected', lambda: closed_expr(['mvar', n], []), True)
case('universe_meta_rejected', lambda: closed_expr(['sort', ['mvar', n]], []), True)
case('unbound_universe_rejected', lambda: closed_expr(['sort', ['param', w]], []), True)
case('loose_bound_variable_rejected', lambda: closed_expr(['bvar', '0'], []), True)
case('duplicate_universe_binder_rejected', lambda: alpha_type(ty, [w, w]), True)
case('let_value_not_bound_by_let_binder', lambda: closed_expr(['letE', n, prop, ['bvar', '0'], ['bvar', '0'], False], []), True)
case('metadata_not_erased_by_alpha', lambda: None if alpha_type(['mdata', metadata, prop], []) != alpha_type(['mdata', [], prop], []) else fail('metadata erased'))

case('exact_three_axioms', lambda: check_axioms(EXPECTED_AXIOMS))
case('axiom_order_is_set_comparison', lambda: check_axioms(list(reversed(EXPECTED_AXIOMS))))
for label, rows in [('empty', []), ('missing', EXPECTED_AXIOMS[:-1]), ('duplicate', EXPECTED_AXIOMS + EXPECTED_AXIOMS[:1]), ('sorry', EXPECTED_AXIOMS + [name('sorryAx')])]:
    case('bad_axioms_' + label, lambda rows=rows: check_axioms(rows), True)

root = name('Root'); ax = name('Axiom'); helper = name('Helper')
graph_input = [
 ['axiomInfo', {'name': ax, 'levelParams': [], 'type': prop, 'isUnsafe': False}],
 ['thmInfo', {'name': root, 'levelParams': [], 'type': prop, 'value': const(helper), 'all': [root]}],
 ['defnInfo', {'name': helper, 'levelParams': [], 'type': prop, 'value': ['app', const(ax), const(root)], 'hints': ['opaque'], 'safety': 'safe', 'all': [helper]}]
]
case('cycle_fixed_point_retains_axiom', lambda: None if strict_graph(graph_input, [root])['axioms'] == [key(ax)] else fail('lost cycle axiom'))
case('missing_dependency_is_failure', lambda: strict_graph(graph_input[:-1], [root]), True)
case('missing_root_is_failure', lambda: strict_graph(graph_input, [name('Absent')]), True)
case('duplicate_constant_is_failure', lambda: strict_graph(graph_input + graph_input[:1], [root]), True)
case('unavailable_theorem_proof_is_failure', lambda: strict_graph([['thmInfo', {'name': root, 'levelParams': [], 'type': prop, 'all': [root]}]], [root]), True)
case('projection_type_is_edge', lambda: None if expr_refs(['proj', helper, '0', prop]) == [helper] else fail('missing proj edge'))
case('metadata_name_is_not_kernel_edge', lambda: None if expr_refs(['mdata', metadata, prop]) == [] else fail('false syntax edge'))

def alias_body(arity):
    body = ['const', root, [['param', w]]]
    for i in reversed(range(arity)): body = ['app', body, ['bvar', str(i)]]
    for _ in range(arity): body = ['lam', n, prop, body, 'default']
    return body
for arity in (5, 6):
    body = alias_body(arity)
    case('explicit_alias_spine_' + str(arity), lambda body=body, arity=arity: verify_alias_application(body, root, w, arity))
    case('wrong_alias_original_' + str(arity), lambda body=body, arity=arity: verify_alias_application(body, helper, w, arity), True)
    case('wrong_alias_universe_' + str(arity), lambda body=body, arity=arity: verify_alias_application(body, root, name('v'), arity), True)
    case('missing_alias_premise_' + str(arity), lambda arity=arity: verify_alias_application(alias_body(arity - 1), root, w, arity), True)
    wrong = copy.deepcopy(body); x = wrong
    for _ in range(arity): x = x[3]
    x[2] = const(name('FixedPins'))
    case('specialized_alias_argument_' + str(arity), lambda wrong=wrong, arity=arity: verify_alias_application(wrong, root, w, arity), True)

for entry in [['adhoc', name('all')], ['inline', name('cpp'), '#1'], ['standard', name('all'), 'lean_x'], ['opaque']]:
    case('extern_entry_' + entry[0], lambda entry=entry: validate('ExternEntry', entry))
case('unknown_extern_entry', lambda: validate('ExternEntry', ['symbol', 'lean_x']), True)
case('csimp_triple', lambda: validate('CSimpEntry', {'fromDeclName': root, 'toDeclName': helper, 'thmName': ax}))

if __name__ == '__main__':
    print(json.dumps({'schema': 'native_explicit_audit_source_fixture_results_v1',
       'status': 'all_synthetic_cases_passed', 'cases': results, 'case_count': len(results),
       'native_tools_executed': False, 'actual_acceptance': False, 'proof_acceptance': False,
       'full_port_complete': False}, indent=2, sort_keys=True))
