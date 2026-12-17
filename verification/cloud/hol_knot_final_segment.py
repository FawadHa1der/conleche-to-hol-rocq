"""Authenticate the 13 original restoration targets following row 1404.

The caller supplies the authenticated prior replay and two complete kernel
states. The callbacks, original quotations and projection order are checked
here. No target is exempted because of a previous standalone experiment.
The receipt never awards full-port acceptance.
"""
from collections import Counter
from hashlib import sha256
import re

import hol_knot_committed_retry as previous
import hol_knot_final as final
import hol_knot_scan_terms as terms
from hol_knot_committed_retry import (history, irun, knot, semantic, byte, segment as committed)
from hol_knot_final import TAG, PROTOCOL, AUDITOR, TERMINAL
from hol_stage2_linux_audit_v1 import _alpha, require

FIRST, LAST = 1405, 1417
PLAN = '687a79d4688ac9d5ab537bddeaffcdfee34dae178d6ab7cd690cdb10b5dcc1d4'
OBSERVER = '9eb442d3e455cf4224fc8311665fab74b7bfcc1731265d25760197b814d88991'
CONTINUATION = '23f3fc57bd27b6e5951e9729f0c3e598721987b2e82a631d6fe617f6d797b850'
ORIGINAL_OBSERVER = '29d7d099b2f5c6aff3e63977557c5f141391a3b3ad9717c98289f8f62a6e9a38'


def summary():
    return dict(inductive_relations=[],relation_witnesses=0,deferred_orders=[],
                contiguous_through=LAST,source_changes=0,statements_changed=0,
                generated_bindings=0,renamed_quotations=0,callback_projections=list(final.PROJECTIONS))


def check_plan(plan):
    require(history.digest(plan) == PLAN and (plan['first'],plan['last']) == (FIRST,LAST)
            and [r['order'] for r in plan['ordered_sources']] == list(range(FIRST,LAST+1))
            and len(plan['inputs']) == 73 and plan['expected_abbreviations'] == []
            and plan['proof_acceptance'] is plan['full_port_complete'] is False,
            'unexpected final target plan')
    original = semantic.root({})
    final.check_claims(plan,original)
    bindings = plan['expected_exact_declaration_bindings']
    require(Counter(r['kind'] for r in bindings) == dict(new_definition=48,new_recursive_definition=19)
            and [r['head'] for r in bindings if r['unit'] == final.UNIT][:6] == final.PROJECTIONS
            and len(plan['expected_type_witnesses']) == 2 and len(plan['expected_exact_exports']) == 77
            and all(r['source']['historical_sha256'] == r['source']['sha256']
                    for r in plan['ordered_sources']), 'changed final target inventory')


def selection(prior,inputs):
    plan = final.select(prior,inputs)
    check_plan(plan)
    return plan


def registry(prior,plan,units):
    check_plan(plan)
    ids = {row['unit']:row['order'] for row in semantic.root({})['ordered_units']}
    require(prior[-2:] == [committed.AUDITOR,committed.TERMINAL]
            and {knot.ARITH_UNIT,irun.ARITH,byte.ARITH} <= set(prior)
            and [ids[u] for u in prior if u in ids] == semantic.schedule(1,FIRST-1)
            and units == final.units(plan) and len(units) == 15
            and [ids[u] for u in prior+units if u in ids] == semantic.schedule(1,LAST)
            and len({u.lower() for u in prior+units}) == len(prior+units),
            'wrong registered predecessor or final unit order')
    available = set(prior)
    for row in plan['ordered_sources']:
        unit = row['unit']
        vis = plan['interface_plan']['source_visibility_candidates'][unit]
        require(not vis['unresolved'] and not vis['candidate_additional_opens']
                and set(row['dependency_units']) <= available,'missing dependency for '+unit)
        available.add(unit)
    require(set(ids) <= available, 'incomplete restoration plan')


def render(plan):
    """Retain every unrenamed parse and check generated type bijections."""
    check_plan(plan)
    original = final.render(plan)
    require(sha256(original).hexdigest() == ORIGINAL_OBSERVER,'changed target observer template')
    text = original.decode()
    start = '    match List.filter generated (type_vars_in_term parsed),'
    end = '  if hyp th <> [] || frees actual <> []'
    require(text.count(start) == text.count(end) == 1, 'changed parser comparison')
    data = (text[:text.index(start)] + terms.REPARSE.replace('SCAN_REPARSE','FINAL_REPARSE')
            + text[text.index(end):]).encode()
    require(sha256(data).hexdigest() == OBSERVER,'different final observer bytes')
    return data


def continuation(plan,units):
    check_plan(plan)
    require(units == final.units(plan),'wrong final continuation order')
    data = final.continuation(plan)
    require(sha256(data).hexdigest() == CONTINUATION and
            data.count(b'if !the_inductive_definitions != final_prior_relations then') == 1
            and data.count(b'checked_abbrevs name;') == 1 and data.count(b'checked_abbrevs "BEFORE";') == 1,
            'different final continuation or registry checks')
    return data


def extension(prior,inputs):
    plan,files,units,opens = final.extension(prior,inputs)
    registry(prior,plan,units)
    require(files[AUDITOR.lower()+'.ml'] == final.render(plan)
            and files[TERMINAL.lower()+'.ml'] == b'let () = print_endline "FINAL_END"\n'
            and set(files) == {u.lower()+'.ml' for u in units}
            and opens == {u:[] for u in units[:-2]},'unexpected final staging')
    for row in plan['ordered_sources']:
        data = files[row['unit'].lower()+'.ml']
        require(sha256(data).hexdigest() == row['source']['historical_sha256']
                and not re.search(rb'\b(?:ARITH_RULE|(?:ASM_)?ARITH_TAC)\b',data),
                'changed source or arithmetic helper dependency')
    files[AUDITOR.lower()+'.ml'] = render(plan)
    return plan,files,units,opens


def staged_bindings(build,plan):
    """Re-extract all names, types and statements from immutable staged bytes."""
    check_plan(plan)
    irun.sources.normal_bindings(build,plan)
    archive = semantic.root({})['ordered_units']
    exp,dec,ty = [],[],[]
    for row in plan['ordered_sources']:
        unit,src = row['unit'],row['source']
        original = archive[row['order']-1]
        path = build/(unit.lower()+'.ml')
        require(path.resolve(strict=True) == path and original['unit'] == unit
                and original['host_source'] == src['path']
                and original['host_source_sha256'] == src['historical_sha256'] == src['sha256']
                and original['export_arrays'] == row['original_export_arrays'],
                'different final provenance '+unit)
        data = path.read_bytes()
        require(data == final.base.read(final.base.local(src['path']),src['sha256'],{}),
                'modified final source '+unit)
        clean,plain = final.base.source_text(data,unit)
        for dest,entries in zip((exp,dec,ty),final.tail.bindings(original,clean,plain),strict=True):
            dest.extend(entries)
    require(exp == plan['expected_exact_exports'] and dec == plan['expected_exact_declaration_bindings']
            and ty == plan['expected_type_bindings'],'changed target array, binding or type')
    for unit,payload in ((AUDITOR,render(plan)),(TERMINAL,b'let () = print_endline "FINAL_END"\n')):
        path = build/(unit.lower()+'.ml')
        require(path.resolve(strict=True) == path and path.read_bytes() == payload,
                'changed target observer or terminal')


def inherited(state):
    """Check all five least predicates against their independently derived bodies."""
    base = committed.base
    model = committed.model
    model.check_types(state)
    require(all(state['constants'].get(n) == t for n,t in committed.SIGNATURES.items())
            and set(base.previous.previous.previous.HISTORY_HEADS) | set(semantic.FUTURE)
                <= state['constants'].keys()
            and set(base.scan.types.SCHEMAS) | set(byte.types.SPECS) | set(committed.reg.SPECS)
                <= state['types'].keys()
            and all(state['types'][n] == 0 for n in
                    (irun.sources.SPLIT,'source_force_state','source_force_command','source_cached_state')),
            'incomplete inherited replay')
    expected = {}
    for i in (568,1308,1314,1349):
        _,name,_,_ = irun.sources.SPECS[i]
        ty,body,_ = irun.audit.relation(i)
        expected[name] = (ty,_alpha(body))
    expected[model.HEAD] = (model.HEAD_TYPE,_alpha(model.model()[1][0]))
    rows = [r for r in state['terms']['DEFINITION'] if r['alpha'][1][2][1] in expected]
    actual = final.types._definitions(rows,state['constants'])
    require(len(rows) == 5 and set(actual) == set(expected)
            and all(state['constants'][n] == ty and actual[n] == body for n,(ty,body) in expected.items()),
            'different inherited predicate body or type')
    digest = committed.body_digest(actual[model.HEAD])
    require(digest == committed.REGISTERED_BODY_SHA256, 'different inherited commitment')
    return digest


def audit_records(old,new,plan,rows,prior,units):
    """Check the raw order, signed-off predecessor, typed claims and callback equations."""
    registry(prior,plan,units)
    require(plan == selection(prior,{}) and final.NAME not in old['types']
            and {final.CTOR,*final.PROJECTIONS}.isdisjoint(old['constants']),
            'unexpected pre-existing target names or source plan')
    before = inherited(old)
    require(inherited(new) == before,'changed inherited definitions')
    records,abbr = final.abbrevs.audit(rows,old,new,units,plan,TAG)
    require(abbr == dict(snapshots=16,added=[],
                         final_names=['nat_pin_set','source_promise_payload','source_pub_packet','string'],
                         full_port_complete=False), 'incomplete final parser snapshots')
    pos = 0

    def peek():
        return records[pos][0] if pos < len(records) else None

    def take(*fields,extra=0):
        nonlocal pos
        require(pos < len(records) and records[pos][:len(fields)] == list(fields)
                and len(records[pos]) == len(fields)+extra,'wrong target event '+str(fields[:2]))
        pos += 1
        return records[pos-1][len(fields):]

    report = dict(exports=[],declarations=[],witnesses={},renamings=[],abbreviations=abbr,
                  inherited_body_sha256=before,full_port_complete=False,proof_acceptance=False)
    by_name,by_head = {},{}
    for i,unit in enumerate(units):
        take(TAG+'LOADING',unit)
        if unit == AUDITOR:
            for key,kind,entries in (('exports','EXPORT',plan['expected_exact_exports']),
                                      ('declarations','DECLARATION',plan['expected_exact_declaration_bindings'])):
                for entry in entries:
                    result,actual = terms.pair(take,peek,TAG,kind,entry,new,report['renamings'])
                    report[key].append(result)
                    if key == 'declarations':
                        by_name[entry['name']] = by_head[entry['head']] = actual['hex']
            for key in plan['expected_type_witnesses']:
                raw, = take(TAG+'WITNESS',key,'0','0',extra=1)
                report['witnesses'][key] = raw
            take(TAG+'COMPLETE')
        if unit == TERMINAL:
            take(TAG+'END')
        take(TAG+'UNITS',unit,*sorted(prior+units[:i+1]))
    require(pos == len(records),'trailing final events')
    # ordinary_view first authenticates all 71 constants and their exact
    # interleaving. The ordinary checker then visits all 67 defining bodies.
    reduced,subset,extra = final.ordinary_view(old,new,plan,report['witnesses'])
    ordinary = final.audit.check_delta(old,reduced,subset,by_name,{})
    require(ordinary['new_types'] == {} and ordinary['new_definitions'] == ordinary['new_constants'] == 67
            and len(ordinary['declaration_bodies']) == 67 and len(extra) == 4
            and extra[-1] == final.CTOR and new['constants'][extra[2]] == new['constants'][final.CTOR],
            'incomplete callback registration or ordinary definition audit')
    final.projections(new,by_head)
    delta = dict(ordinary,new_constants=71,new_definitions=69,new_types={final.NAME:0},
                 constructor_links={final.CTOR:extra[2]},bijections=sorted(extra[:2]),
                 witnesses=list(report['witnesses']))
    report.update(registrations=delta,datatype_constants=extra,callback_projections=list(final.PROJECTIONS))
    return report
