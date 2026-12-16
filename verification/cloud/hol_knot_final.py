"""Plan and audit the 77 new exports from the original restoration plan.

The enclosing replay must authenticate every earlier origin through row 1404,
its adjacent states, all inputs and the ordered log. A preview never runs HOL
or accepts a theorem. Keep FINAL_ and HABS_ in the protocol filter.
"""
import hashlib
import json
from pathlib import Path
import re

import hol_knot_abbrevs as abbrevs
import hol_knot_audit as audit
import hol_knot_sources as base
import hol_knot_tail_sources as tail
import hol_knot_types as types
from hol_stage2_inductives import _all, _app, _eq, _fun, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _same_terms, _term, require
import replay_hol_knot as knot
import replay_hol_stage3 as s3

TAG = 'FINAL_'
AUDITOR = 'Native_final_export_audit'
TERMINAL = 'Native_final_end'
PROTOCOL = (TAG, 'HABS_')
NAME = 'source_promise_calls'
UNIT = 'Source_actual_promise_knot_calls'
DIGEST = '2dd6fb3a7062b989377954fa34cfc85f11a053069bb10b8c472f036bf5c33a22'
CTOR = 'SourcePromiseCalls'
CALLS = _type(NAME)
PROJECTIONS = ['source_promiseCall' + name for name in ('WhnfCore', 'Whnf', 'Infer', 'Defeq', 'Eager', 'IO')]


def fields():
    """Independent type trees for the six callback arguments in source order."""
    fuel, expr, state = map(_type, ('num', 'kexpr', 'source_cached_state'))
    force, error = map(_type, ('source_force_state', 'source_error'))
    cmds = _type('list', _type('source_force_command'))
    answer = _type('sum', error, _type('prod', expr, state))
    verdict = _type('sum', error, _type('prod', BOOL, state))
    unary = _fun(fuel, expr, state, force, cmds, answer, force, BOOL)
    binary = _fun(fuel, expr, expr, state, force, cmds, verdict, force, BOOL)
    return _fun(BOOL, unary), unary, unary, binary, binary, unary


def check_claims(plan, original):
    """Tie each original target statement to its literal ML array entry."""
    targets = original['ordered_units'][1404:]
    spec = original['target_export_audit']
    require(len(targets) == 13 and (plan['first'], plan['last']) == (1405, 1417)
            and all(r['role'] == 'new_target' for r in targets)
            and [r['unit'] for r in plan['ordered_sources']] == [r['unit'] for r in targets],
            'wrong target interval')
    intended = [e for r in targets for e in r['intended_exports']]
    found = plan['expected_exact_exports']
    names = [r['name'] for r in found]
    require(names == spec['ordered_qualified_names'] and len(intended) == len(found)
            == len(set(names)) == spec['count'] == 77, 'wrong export sequence')
    for actual, expected in zip(found, intended, strict=True):
        require(actual['name'] == expected['qualified_name'] and actual['local_name'] == expected['name']
                and expected['expected_hypotheses'] == expected['expected_free_variables'] == []
                and actual['quotation'] == expected['original_quotation']
                and tail.sha(actual['quotation']) == actual['quotation_sha256'] == expected['quotation_sha256'],
                'changed target claim ' + actual['name'])
    decls = [r['unit'] + '.' + n for r in targets for n in r['definition_invocations']]
    require(decls == [d['name'] for d in plan['expected_exact_declaration_bindings']]
            and len(decls) == spec['new_target_definition_invocations'] == 67, 'wrong target definitions')
    witnesses = [r['unit'] + '.' + n.strip() for r in targets
                 for pair in r['datatype_invocations'] for n in pair.split(',')]
    require(len(plan['expected_type_bindings']) == spec['new_target_datatype_invocations'] == 1
            and witnesses == plan['expected_type_witnesses'] and targets[10]['unit'] == UNIT,
            'wrong target witnesses')
    row, = plan['expected_type_bindings']
    require(row == base.datatype(UNIT, NAME + '_INDUCT', NAME + '_RECURSION', row['quotation'])
            and row['quotation_sha256'] == DIGEST and row['witnesses'] == witnesses,
            'changed callback declaration')


def select(prior, inputs=None):
    if inputs is None:
        inputs = {}
    original = json.loads(base.read(base.PLAN, base.PLAN_SHA256, inputs))
    plan = base.select(1405, 1417, prior, inputs)
    plan['expected_abbreviations'] = []
    check_claims(plan, original)
    return plan


def units(plan):
    return [r['unit'] for r in plan['ordered_sources']] + [AUDITOR, TERMINAL]


def render(plan):
    template = knot.render(plan, 'NEXT_').decode()
    require(template.count('Printf.printf "NEXT_') == 4
            and template.count('print_endline "NEXT_COMPLETE"') == 1,
            'unexpected observer skeleton')
    return (template.replace('Printf.printf "NEXT_', 'Printf.printf "FINAL_')
            .replace('print_endline "NEXT_COMPLETE"', 'print_endline "FINAL_COMPLETE"')).encode()


def continuation(plan):
    control = s3.CONTINUE.replace('STAGE3_', TAG).replace('stage 3', 'final')
    require(control.count('emit_state "TERMINAL"') == control.count('@@LOADS@@') == 1,
            'unexpected continuation template')
    require(control.count('    check_state ();') == 1, 'unexpected registry check site')
    control = ('let final_prior_relations = !the_inductive_definitions\n' +
               control.replace('    check_state ();',
                               '    check_state ();\n'
                               '    if !the_inductive_definitions != final_prior_relations then\n'
                               '      failwith ("unexpected relation " ^ name);'))
    control = abbrevs.instrument(control.replace('emit_state "TERMINAL"', 'emit_state "FINAL"'), TAG)
    return control.replace('@@LOADS@@', ';'.join(map(json.dumps, units(plan)))).encode()


def extension(prior, inputs):
    for module in (abbrevs, audit, types, knot, s3, tail):
        path = Path(module.__file__).resolve()
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        require(inputs.setdefault(str(path), digest) == digest, 'conflicting checker ' + str(path))
    own = Path(__file__).resolve()
    digest = hashlib.sha256(own.read_bytes()).hexdigest()
    require(inputs.setdefault(str(own), digest) == digest, 'conflicting target selector')
    base.read(knot.TEMPLATE, knot.PINS[knot.TEMPLATE], inputs)
    plan = select(prior, inputs)
    files, opens = {}, {}
    for row in plan['ordered_sources']:
        name, src = row['unit'], row['source']
        files[name.lower() + '.ml'] = base.read(base.local(src['path']), src['sha256'], inputs)
        vis = plan['interface_plan']['source_visibility_candidates'][name]
        opens[name] = list(vis['candidate_additional_opens'])
    selected = units(plan)
    require(not set(selected).intersection(prior) and len(set(selected)) == len(selected),
            'duplicate target unit')
    files[AUDITOR.lower() + '.ml'] = render(plan)
    files[TERMINAL.lower() + '.ml'] = b'let () = print_endline "FINAL_END"\n'
    return plan, files, selected, opens


def projections(new, declarations):
    """Verify which callback each accessor selects, including equal-typed fields."""
    args = types._variables(fields())
    constructor = _app(('c', CTOR, _fun(*fields(), CALLS)), *args)
    for name, arg in zip(PROJECTIONS, args, strict=True):
        ty = _fun(CALLS, arg[2])
        expected = _all(args, _eq(arg[2], _app(('c', name, ty), constructor), arg))
        raw = declarations[name]
        require(new['constants'][name] == ty
                and _term(raw, new['types'], new['constants'], 0)['alpha'] == _alpha(expected),
                'wrong projection ' + name)


def ordinary_view(old, new, plan, proofs):
    """Validate the complete registration order before separating the datatype."""
    require(list(proofs) == plan['expected_type_witnesses'], 'wrong datatype witness order')
    prior, current = old['terms']['DEFINITION'], new['terms']['DEFINITION']
    n = len(current) - len(prior)
    require(n == 69, 'wrong target primitive count')
    _same_terms(prior, current[n:], 'prior definitions changed')
    constants = new['constants']
    rhs = types._definitions(current[:n], constants)
    require(audit._extension(old, new, 'type_rows') == [(NAME, 0)] and new['types'][NAME] == 0,
            'wrong callback type')
    args = fields()
    space = _type('recspace', _nested('prod', *args))
    bijections = {'_mk_' + NAME: _fun(space, CALLS), '_dest_' + NAME: _fun(CALLS, space)}
    alias = rhs.get(CTOR)
    require(alias and alias[0] == 'c' and re.fullmatch(r'_[0-9]+', alias[1])
            and constants[CTOR] == alias[2] == _fun(*args, CALLS)
            and all(constants.get(k) == t for k, t in bijections.items()),
            'wrong callback constructor or bijections')
    require(rhs.get(alias[1]) == _alpha(types._body(NAME, 0, args)), 'wrong callback payload')
    for key, term in zip(proofs, types._witnesses(NAME, [(CTOR, args)]), strict=True):
        require(_term(proofs[key], new['types'], constants, 0)['alpha'] == _alpha(term),
                'wrong callback witness ' + key)
    extra = [*bijections, alias[1], CTOR]
    order = [d['head'] for d in plan['expected_exact_declaration_bindings']]
    pos = order.index(PROJECTIONS[0])
    require(order[pos:pos+6] == PROJECTIONS, 'changed callback projection order')
    order[pos:pos] = extra
    added = audit._extension(old, new, 'constant_rows')
    require([k for k, _ in added] == order[::-1] and len(set(order)) == 71,
            'wrong target constant sequence')
    require(list(rhs) == [k for k in reversed(order) if k not in bijections],
            'wrong target definition sequence')
    ordinary = [r for r in current[:n] if r['alpha'][1][2][1] not in extra]
    rows = [r for r in added if r[0] not in extra]
    reduced = dict(new, type_rows=old['type_rows'], constant_rows=rows + old['constant_rows'],
                   terms=dict(new['terms'], DEFINITION=ordinary + prior))
    subset = dict(plan, expected_type_bindings=[], expected_type_witnesses=[])
    return reduced, subset, extra


def audit_records(old, new, plan, records, prior, selected):
    """Recreate the pinned target plan before reading the ordered observer stream."""
    require(plan == select(prior) and selected == units(plan), 'wrong target plan or load order')
    events, abbr = abbrevs.audit(records, old, new, selected, plan, TAG)
    positions = [i for i, event in enumerate(events) if event == [TAG + 'COMPLETE']]
    require(len(positions) == 1 and positions[0] >= 2, 'missing or repeated target completion')
    end, = positions
    proofs = {}
    for key, event in zip(plan['expected_type_witnesses'], events[end-2:end], strict=True):
        require(len(event) == 5 and event[:4] == [TAG + 'WITNESS', key, '0', '0'],
                'wrong callback witness event')
        proofs[key] = event[4]
    reduced, subset, extra = ordinary_view(old, new, plan, proofs)
    report = knot.audit_records(old, reduced, subset, events[:end-2] + events[end:],
                                prior, selected, AUDITOR, TERMINAL, TAG)
    declarations = {d['head']: raw['actual']['hex'] for d, raw in zip(
        plan['expected_exact_declaration_bindings'], report['declarations'], strict=True)}
    projections(new, declarations)
    report.update(abbreviations=abbr, witnesses=proofs, datatype_constants=extra,
                  combined_registrations=dict(new_types={NAME: 0}, new_constants=71, new_definitions=69))
    return report


def preview():
    from check_hol_stage3_delta import source_bindings
    original = json.loads(base.read(base.PLAN, base.PLAN_SHA256, {}))
    prior = tail.planned_prefix(original['ordered_units'], 1405)
    plan, files, selected, opens = extension(prior, {})
    source_bindings(knot.CLOUD.parents[1] / 'hol-light', plan)
    observer = files[AUDITOR.lower() + '.ml']
    control = continuation(plan)
    require(b'@@' not in control + observer, 'unresolved template')
    return dict(first=1405, last=1417, sources=len(opens), units=len(selected),
                exact_exports=len(plan['expected_exact_exports']),
                declarations=len(plan['expected_exact_declaration_bindings']),
                datatypes=len(plan['expected_type_bindings']), witnesses=len(plan['expected_type_witnesses']),
                observer_sha256=hashlib.sha256(observer).hexdigest(),
                continuation_sha256=hashlib.sha256(control).hexdigest(),
                preview_only=True, full_port_complete=False, proof_acceptance=False)


if __name__ == '__main__':
    print(json.dumps(preview(), indent=2))
