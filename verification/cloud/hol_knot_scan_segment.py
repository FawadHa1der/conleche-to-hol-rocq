"""Source selection and authenticated-stream audit for the HOL frontend.

Preserve all named direct proofs, original arrays, primitive definitions
and datatype witnesses. No compiler, project proof or live build is used
during source selection.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path

import hol_knot_split_schedule as previous
from hol_knot_split_schedule import decoder, history, irun, knot, semantic, split
import hol_knot_tail_sources as tail
import hol_knot_scan_terms as terms
import hol_knot_scan_sorted as ordering
import hol_knot_scan_types as types
from hol_stage2_linux_audit_v1 import Decoder, require, unhex

FIRST, LAST = 1351, 1363
TAG = 'SCAN_'
AUDITOR, TERMINAL = 'Native_scan_export_audit', 'Native_scan_end'
PROTOCOL = (TAG, 'HABS_')
PLAN = '9de0151e73884bded0671790a85a78b74ac5177a96c4cc066169ae2db2ea3b38'
OBSERVER = '8a88d5ea1fc1faa750fda920b4919458b715d875621baa44cdc857277372e8e4'
CONTINUATION = '0f90c2faab5fb6caf65ef249c0f09fdac329b174299be1a7ff490c414bb531f1'


def check_plan(plan):
    require(history.digest(plan) == PLAN and (plan['first'],plan['last']) == (FIRST,LAST)
            and [r['order'] for r in plan['ordered_sources']] == list(range(FIRST,LAST+1)),
            'changed scan plan')
    names = [n for t in types.SCHEMAS for n in types.keys(t)]
    entries = plan['expected_exact_declaration_bindings']
    require(not plan['expected_abbreviations'] and not plan['expected_inductive_bindings']
            and len(plan['inputs']) == 41 and plan['expected_type_witnesses'] == names
            and [r['name'] for r in plan['expected_type_bindings']] == list(types.SCHEMAS)
            and len(plan['expected_exact_exports']) == 82
            and sum(r['export_array'] is None for r in plan['expected_exact_exports']) == 22
            and Counter(r['kind'] for r in entries) == dict(new_definition=174,new_recursive_definition=34)
            and [r['head'] for r in entries if r['kind'] == 'new_definition'
                 and ',' in r['quotation'].split('=')[0]] == list(terms.PAIRED),
            'wrong scan inventory')


def selection(prior, inputs):
    plan = tail.base.select(FIRST,LAST,prior,inputs,segment=tail)
    plan['expected_type_bindings'] = types.promote(plan['expected_type_bindings'])
    plan['expected_inductive_bindings'] = []
    return plan


def registry(prior,plan,units):
    ids = {r['unit']:r['order'] for r in semantic.root({})['ordered_units']}
    require(prior[-2:] == [split.AUDITOR,split.TERMINAL] and irun.ARITH in prior
            and knot.ARITH_UNIT in prior and [ids[u] for u in prior if u in ids] == semantic.schedule(1,FIRST-1)
            and units == [r['unit'] for r in plan['ordered_sources']] + [AUDITOR,TERMINAL]
            and [ids[u] for u in units[:-2]] == list(range(FIRST,LAST+1))
            and len({u.lower() for u in prior+units}) == len(prior+units), 'unexpected scan registry')
    available = set(prior)
    for row in plan['ordered_sources']:
        unit = row['unit']
        candidate = plan['interface_plan']['source_visibility_candidates'][unit]
        require(not candidate['unresolved']
                and set(candidate['candidate_additional_opens']) <= set(row['dependency_units']) <= available,
                'unavailable scan compiler dependency ' + unit)
        available.add(unit)
    require({ids[u] for u in available if u in ids} == set(range(1,LAST+1)), 'incomplete prefix')


def render(plan):
    check_plan(plan)
    text = knot.render(plan,'NEXT_').decode()
    require(text.count('Printf.printf "NEXT_') == 4 and text.count('print_endline "NEXT_COMPLETE"') == 1,
            'unexpected observer template')
    text = text.replace('Printf.printf "NEXT_', 'Printf.printf "SCAN_')
    text = text.replace('print_endline "NEXT_COMPLETE"', 'print_endline "SCAN_COMPLETE"')
    start = '    match List.filter generated (type_vars_in_term parsed),'
    end = '  if hyp th <> [] || frees actual <> []'
    require(text.count(start) == text.count(end) == 1,'unexpected parse check')
    text = text[:text.index(start)] + terms.REPARSE + text[text.index(end):]
    text = ordering.instrument(text,plan)
    direct = []
    for row in plan['ordered_sources'][:3]:
        require(row['order'] in tail.DIRECT and not row['original_export_arrays'],'wrong direct proof unit')
        direct.extend(f'[("{n}", {n})]' for n in row['expected_exports'])
    anchor = 'let actual_exports = List.concat [\n'
    require(len(direct) == 22 and text.count(anchor) == 1,'missing direct proof site')
    data = text.replace(anchor,anchor + ';\n'.join(direct) + ';\n').encode()
    require(sha256(data).hexdigest() == OBSERVER, 'changed scan observer')
    return data


def continuation(plan, units):
    check_plan(plan)
    require(units == [r['unit'] for r in plan['ordered_sources']] + [AUDITOR,TERMINAL],
            'incorrect continuation order')
    text = irun.continuation(plan,units)
    a,b = b'Printf.printf "IRUN_', b'emit_state "IRUN"'
    require(text.count(a) == 4 and text.count(b) == 1 and text.count(b'if List.mem name [] then') == 1
            and text.count(b'check_state ();\n    observe_relations name;') == 1
            and text.count(b'checked_abbrevs name;') == 1, 'wrong scan control sites')
    result = text.replace(a,b'Printf.printf "SCAN_').replace(b,b'emit_state "SCAN"')
    require(sha256(result).hexdigest() == CONTINUATION,'different scan continuation')
    return result


def staged_bindings(build,plan):
    check_plan(plan)
    irun.sources.normal_bindings(build,plan)
    archive = semantic.root({})['ordered_units']
    exp, dec, ty = [], [], []
    for row in plan['ordered_sources']:
        i,unit,src = row['order'],row['unit'],row['source']
        original = archive[i-1]
        path = Path(build)/(unit.lower()+'.ml')
        require(path.resolve(strict=True) == path and original['unit'] == unit
                and original['host_source'] == src['path']
                and original['host_source_sha256'] == src['historical_sha256'] == src['sha256']
                and original['export_arrays'] == row['original_export_arrays'],
                'different source provenance ' + unit)
        data = tail.base.read(path,src['sha256'],{})
        require(data == tail.base.read(tail.base.local(src['path']),src['sha256'],{}),
                'altered frontend source ' + unit)
        clean,masked = tail.base.source_text(data,unit)
        for dest,entries in zip((exp,dec,ty),tail.bindings(original,clean,masked),strict=True):
            dest.extend(entries)
    require(exp == plan['expected_exact_exports'] and dec == plan['expected_exact_declaration_bindings']
            and types.promote(ty) == plan['expected_type_bindings'], 'different staged bindings')


def extension(prior,inputs):
    plan = selection(prior,inputs)
    check_plan(plan)
    units = [r['unit'] for r in plan['ordered_sources']] + [AUDITOR,TERMINAL]
    registry(prior,plan,units)
    staged_bindings(tail.base.ROOT/'hol-light',plan)
    files, opens = {},{}
    for row in plan['ordered_sources']:
        unit,src = row['unit'],row['source']
        files[unit.lower()+'.ml'] = tail.base.read(tail.base.local(src['path']),src['sha256'],inputs)
        opens[unit] = list(plan['interface_plan']['source_visibility_candidates'][unit]['candidate_additional_opens'])
    require({u:v for u,v in opens.items() if v} == {'Export_c':['Scan'],'Full_false':['Export_c','Scan']},
            'unexpected scan compiler visibility')
    files[AUDITOR.lower()+'.ml'] = render(plan)
    files[TERMINAL.lower()+'.ml'] = b'let () = print_endline "SCAN_END"\n'
    require(set(files) == {u.lower()+'.ml' for u in units}, 'missing staged frontend file')
    return plan,files,units,opens


def audit_records(old,new,plan,rows,prior,units):
    """Exact stream from SCAN_BEGIN through the last SCAN_UNITS before the new full state."""
    import hol_knot_scan_value as nested
    check_plan(plan)
    registry(prior,plan,units)
    decoder._inherited(old)
    decoder._inherited(new)
    require(set(split.RELATIONS) | previous.previous.previous.DEFERRED_HEADS <= old['constants'].keys()
            and semantic.FUTURE.keys() <= old['constants'].keys() and old['types'][irun.sources.SPLIT] == 0,
            'incomplete split predecessor')
    abbrevs = irun.abbrevs
    table = {**abbrevs.PRIOR,abbrevs.PIN:abbrevs.PIN_TYPE}
    for state in (old,new):
        require(set(table).isdisjoint(state['types']) and abbrevs.PACKET not in state['types'],
                'unexpected kernel abbreviation')
        abbrevs.check_accessors(state)
    rows,closure = ordering.verify(rows,new)
    pos = 0

    def peek():
        return rows[pos][0] if pos < len(rows) else None

    def take(*fields,extra=0):
        nonlocal pos
        require(pos < len(rows) and rows[pos][:len(fields)] == list(fields)
                and len(rows[pos]) == len(fields)+extra, 'wrong scan event ' + str(fields[:2]))
        pos += 1
        return rows[pos-1][len(fields):]

    def snapshot(phase,state):
        for i,(key,ty) in enumerate(sorted(table.items())):
            raw, = take('HABS_ROW',phase,str(i),key.encode().hex(),extra=1)
            decoder = Decoder(unhex(raw),state['types'])
            require(decoder.ty() == ty,'different parser abbreviation ' + key)
            decoder.finish()
        take('HABS_END',phase,str(len(table)))

    snapshot('BEFORE',old)
    expected = {'exports':('EXPORT',plan['expected_exact_exports']),
                'declarations':('DECLARATION',plan['expected_exact_declaration_bindings'])}
    report = dict(exports=[],declarations=[],witnesses={},renamings=[],proof_acceptance=False,full_port_complete=False)
    declarations = {}
    for i,unit in enumerate(units):
        take(TAG+'LOADING',unit)
        if unit == AUDITOR:
            for key,(kind,entries) in expected.items():
                for entry in entries:
                    result,actual = terms.pair(take,peek,TAG,kind,entry,new,report['renamings'])
                    report[key].append(result)
                    if key == 'declarations':
                        declarations[entry['head']] = actual
            for name in plan['expected_type_witnesses']:
                raw, = take(TAG+'WITNESS',name,'0','0',extra=1)
                report['witnesses'][name] = raw
            take(TAG+'COMPLETE')
        if unit == TERMINAL:
            take(TAG+'END')
        snapshot(unit,new)
        take(TAG+'UNITS',unit,*sorted(prior+units[:i+1]))
    require(pos == len(rows), 'trailing scan events')
    delta,rhs = types.verify(old,new,report['witnesses'],list(declarations),nested.verify_scan_value)
    bodies = {}
    for entry in plan['expected_exact_declaration_bindings']:
        head = entry['head']
        terms.check(entry,declarations[head],rhs,new)
        bodies[head] = entry['kind']
    require(len(bodies) == 208 and set(terms.PAIRED) <= bodies.keys()
            and (len(delta['new_types']),delta['new_constants'],delta['new_definitions']) == (9,280,262),
            'unexpected scan registry')
    delta['declaration_bodies'] = bodies
    report.update(registrations=delta,sorted_closure=closure,
                  abbreviations=dict(snapshots=len(units)+1,added=[],final_names=sorted(table),full_port_complete=False))
    return report
