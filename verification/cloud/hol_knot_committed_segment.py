"""Review the committed trace and promise read prerequisites, rows 1393–1404.

The default stages just the two finite cases tactics. A separate explicit
diagnostic normalizes the success conjunct before the inductive definition.
These schedules have distinct source and observer hashes. Neither supplies
proof acceptance. The caller authenticates the predecessor, command stream,
and both complete kernel states.
"""
from collections import Counter
from hashlib import sha256
import json
import re

import hol_knot_bytes_segment as previous
from hol_knot_bytes_segment import decoder, history, irun, knot, semantic, split, scan, tail
import hol_committed_tactics as tactics
import hol_committed_model as model
import hol_committed_normalization as norm
import hol_committed_registration as reg
from hol_stage2_linux_audit_v1 import require

FIRST, LAST = 1393, 1404
TAG = 'COMMITTED_'
AUDITOR, TERMINAL = 'Native_committed_export_audit', 'Native_committed_end'
PROTOCOL = (TAG, 'HABS_')
PLAN = {False: '03d536b0bdec4b645e1bbad1bf402f40e5588c7dc9add95f4aca0e99ace51cd7', True: '79338432184d21bfacee8db23c0a69c0d69e6f88c22879756588071d7f8bae19'}
OBSERVER = {False: '8f8ee6a6c82741b3db5e7e31e7154dfb33093199710d72664a0ef9581a95bdf4', True: '6d1b46696dec75ce618887b7bbbb084d8f18275c4e1a12d20497810c3c1909ac'}
CONTINUATION = '662499311fce5af63e1a3b08732daa8adbe5e52eef4af8535379603d7f91a995'


def check_plan(plan):
    diagnostic = plan['committed_normalization']
    require(type(diagnostic) is bool and history.digest(plan) == PLAN[diagnostic]
            and (plan['first'], plan['last']) == (FIRST,LAST)
            and [r['order'] for r in plan['ordered_sources']] == list(range(FIRST,LAST+1)),
            'different committed plan')
    require(len(plan['inputs']) == 85 and len(plan['expected_exact_exports']) == 99
            and Counter(r['kind'] for r in plan['expected_exact_declaration_bindings']) ==
                dict(new_definition=66, new_recursive_definition=16)
            and len(plan['expected_type_witnesses']) == 6
            and [r['name'] for r in plan['expected_type_bindings']] == list(reg.SPECS)
            and [r['name'] for r in plan['expected_abbreviations']] == [reg.PACKET]
            and [r['head'] for r in plan['expected_inductive_bindings']] == [model.HEAD]
            and len(reg.names(plan)) == 9 + 4*diagnostic, 'unexpected committed inventory')


def selection(prior, inputs, *, normalized=False):
    require(type(normalized) is bool, 'invalid committed variant')
    plan = tail.base.select(FIRST, LAST, prior, inputs, segment=tail)
    def read(row):
        src = row['source']
        return tail.base.read(tail.base.local(src['path']), src['sha256'], inputs)

    trace, publication = plan['ordered_sources'][:2]
    original = read(trace)
    require(trace['unit'] == reg.UNIT and publication['unit'] == reg.OWNER
            and not plan['expected_abbreviations'], 'unexpected induction or abbreviation location')
    plan.update(expected_inductive_bindings=[reg.source(original)],
                expected_abbreviations=[reg.packet(read(publication))],
                committed_normalization=normalized,
                staged_trace_sha256=norm.SHA256 if normalized else tactics.STAGED[1393])
    return plan


def registry(prior,plan,units):
    ids = {r['unit']:r['order'] for r in semantic.root({})['ordered_units']}
    require(prior[-2:] == [previous.AUDITOR,previous.TERMINAL] and previous.ARITH in prior
            and irun.ARITH in prior and knot.ARITH_UNIT in prior
            and [ids[u] for u in prior if u in ids] == semantic.schedule(1,FIRST-1)
            and units == [r['unit'] for r in plan['ordered_sources']] + [AUDITOR,TERMINAL]
            and [ids[u] for u in units[:-2]] == list(range(FIRST,LAST+1))
            and len({u.lower() for u in prior+units}) == len(prior+units),
            'unexpected committed registry')
    available = set(prior)
    for row in plan['ordered_sources']:
        unit = row['unit']
        candidate = plan['interface_plan']['source_visibility_candidates'][unit]
        require(not candidate['unresolved'] and not candidate['candidate_additional_opens']
                and set(row['dependency_units']) <= available, 'unavailable committed compiler dependency')
        available.add(unit)
    require({ids[u] for u in available if u in ids} == set(range(1,LAST+1)), 'incomplete prefix')


def render(plan):
    check_plan(plan)
    template = knot.render(dict(plan, expected_type_witnesses=reg.names(plan)), 'NEXT_').decode()
    require(template.count('Printf.printf "NEXT_') == 4
            and template.count('print_endline "NEXT_COMPLETE"') == 1, 'different committed observer')
    template = template.replace('Printf.printf "NEXT_', 'Printf.printf "COMMITTED_')
    template = template.replace('print_endline "NEXT_COMPLETE"', 'print_endline "COMMITTED_COMPLETE"')
    start = '    match List.filter generated (type_vars_in_term parsed),'
    end = '  if hyp th <> [] || frees actual <> []'
    anchor = '    if hyp th <> [] || frees (concl th) <> [] then failwith ("open type witness " ^ name);'
    require(template.count(start) == template.count(end) == template.count(anchor) == 1,
            'different committed parse or witness checks')
    template = (template[:template.index(start)] + scan.terms.REPARSE.replace('SCAN_REPARSE','COMMITTED_REPARSE')
                + template[template.index(end):])
    row, = plan['expected_inductive_bindings']
    key = row['witnesses'][0]
    check = (f'    if name = "{key}" then check "RULES" name '
             f'(recursive name "{row["head"]}" {json.dumps(row["quotation"])}) th;\n')
    data = template.replace(anchor, check + anchor).encode()
    require(sha256(data).hexdigest() == OBSERVER[plan['committed_normalization']],
            'different committed observer bytes')
    return data


def continuation(plan, units):
    check_plan(plan)
    require(units == [r['unit'] for r in plan['ordered_sources']] + [AUDITOR,TERMINAL],
            'incorrect committed continuation order')
    control = irun.continuation(plan,units)
    a,b = b'Printf.printf "IRUN_', b'emit_state "IRUN"'
    require(control.count(a) == 4 and control.count(b) == 1
            and control.count(b'if List.mem name ["Source_actual_cached_committed_trace"] then') == 1
            and control.count(b'check_state ();\n    observe_relations name;') == 1
            and control.count(b'checked_abbrevs name;') == 1, 'wrong committed control sites')
    result = control.replace(a,b'Printf.printf "COMMITTED_').replace(b,b'emit_state "COMMITTED"')
    require(sha256(result).hexdigest() == CONTINUATION, 'changed committed continuation')
    return result


def extension(prior, inputs, *, normalized=False):
    plan = selection(prior,inputs,normalized=normalized)
    check_plan(plan)
    units = [r['unit'] for r in plan['ordered_sources']] + [AUDITOR,TERMINAL]
    registry(prior,plan,units)
    files, opens = {}, {}
    for row in plan['ordered_sources']:
        i, unit, src = row['order'], row['unit'], row['source']
        data = tail.base.read(tail.base.local(src['path']), src['sha256'], inputs)
        if i == FIRST:
            data = norm.diagnostic(data) if normalized else tactics.repair(i,data)
            require(sha256(data).hexdigest() == plan['staged_trace_sha256'], 'changed committed staging')
        require(not re.search(rb'\b(?:ARITH_RULE|(?:ASM_)?ARITH_TAC)\b', data), 'unreviewed arithmetic site')
        files[unit.lower()+'.ml'] = data
        opens[unit] = []
    files[AUDITOR.lower()+'.ml'] = render(plan)
    files[TERMINAL.lower()+'.ml'] = b'let () = print_endline "COMMITTED_END"\n'
    require(set(files) == {u.lower()+'.ml' for u in units}, 'missing committed staging file')
    return plan, files, units, opens


def staged_bindings(build, plan):
    check_plan(plan)
    irun.sources.normal_bindings(build, plan)
    archive = semantic.root({})['ordered_units']
    exp, dec, ty = [], [], []
    for row in plan['ordered_sources']:
        i, unit, src = row['order'], row['unit'], row['source']
        original = archive[i-1]
        path = build/(unit.lower()+'.ml')
        require(path.resolve(strict=True) == path and original['unit'] == unit
                and original['host_source'] == src['path']
                and original['host_source_sha256'] == src['historical_sha256'] == src['sha256']
                and original['export_arrays'] == row['original_export_arrays'], 'wrong source ' + unit)
        data = path.read_bytes()
        if i == FIRST:
            require(sha256(data).hexdigest() == plan['staged_trace_sha256'], 'wrong trace variant')
            data = norm.restore(data) if plan['committed_normalization'] else tactics.restore(i,data)
            require([reg.source(data)] == plan['expected_inductive_bindings'], 'different original induction')
        if i == FIRST+1:
            require([reg.packet(data)] == plan['expected_abbreviations'], 'different packet source')
        require(data == tail.base.read(tail.base.local(src['path']),src['sha256'],{}),
                'committed inversion failed ' + unit)
        clean, masked = tail.base.source_text(data,unit)
        for dest, entries in zip((exp,dec,ty),tail.bindings(original,clean,masked), strict=True):
            dest.extend(entries)
    require(exp == plan['expected_exact_exports'] and dec == plan['expected_exact_declaration_bindings']
            and ty == plan['expected_type_bindings'], 'different staged committed bindings')


def audit_records(old,new,plan,rows,prior,units):
    check_plan(plan)
    registry(prior,plan,units)
    decoder._inherited(old)
    decoder._inherited(new)
    require(set(split.RELATIONS) | set(previous.previous.previous.HISTORY_HEADS) <= old['constants'].keys()
            and semantic.FUTURE.keys() <= old['constants'].keys() and old['types'][irun.sources.SPLIT] == 0
            and set(scan.types.SCHEMAS) | set(previous.types.SPECS) <= old['types'].keys(),
            'incomplete byte replay predecessor')
    rows, summary = reg.types.abbreviations(old,new,units,rows,TAG,packet_unit=reg.OWNER)
    pos = 0

    def peek():
        return rows[pos][0] if pos < len(rows) else None

    def take(*fields,extra=0):
        nonlocal pos
        require(pos < len(rows) and rows[pos][:len(fields)] == list(fields)
                and len(rows[pos]) == len(fields)+extra, 'wrong commitment event ' + str(fields[:2]))
        pos += 1
        return rows[pos-1][len(fields):]

    diagnostic = plan['committed_normalization']
    report = dict(exports=[], declarations=[], witnesses={}, renamings=[], proof_acceptance=False,
                  full_port_complete=False, diagnostic_normalization=diagnostic, abbreviations=summary)
    declarations, surface = {}, {}
    for index, unit in enumerate(units):
        take(TAG+'LOADING',unit)
        if unit == reg.UNIT:
            registered = take(TAG+'REGISTER',unit,extra=3)
        if unit == AUDITOR:
            for key,kind,entries in (('exports','EXPORT',plan['expected_exact_exports']),
                                      ('declarations','DECLARATION',plan['expected_exact_declaration_bindings'])):
                for entry in entries:
                    result,actual = scan.terms.pair(take,peek,TAG,kind,entry,new,report['renamings'])
                    report[key].append(result)
                    if key == 'declarations':
                        declarations[entry['name']] = actual
                    elif entry['name'] in reg.SURFACE:
                        surface[entry['name']] = actual['hex']
            relation, = plan['expected_inductive_bindings']
            for name in reg.names(plan):
                if name == reg.ORIGINAL[0]:
                    # Check the exact original quote, with the registered
                    # head hidden and then reversibly closed under its type.
                    record = dict(relation, name=name, kind='new_recursive_definition')
                    result, parsed = scan.terms.pair(take,peek,TAG,'RULES',record,new,report['renamings'])
                    report['relation'] = result
                raw, = take(TAG+'WITNESS',name,'0','0',extra=1)
                if name == reg.ORIGINAL[0]:
                    require(raw == parsed['hex'], 'different registered and quoted rules')
                report['witnesses'][name] = raw
            take(TAG+'COMPLETE')
        if unit == TERMINAL:
            take(TAG+'END')
        take(TAG+'UNITS',unit,*sorted(prior + units[:index+1]))
    require(pos == len(rows) and registered == [report['witnesses'][n] for n in reg.registered(plan)],
            'trailing events or changed registered triple')
    heads = [row['head'] for row in plan['expected_exact_declaration_bindings']]
    delta,rhs = reg.verify(old,new,plan,report['witnesses'],heads,surface)
    for entry in plan['expected_exact_declaration_bindings']:
        scan.terms.check(entry,declarations[entry['name']],rhs,new)
    delta['declaration_bodies'] = {row['head']:row['kind'] for row in plan['expected_exact_declaration_bindings']}
    # Keep all raw observations for replay, and a separate six-binding
    # datatype view for the common audit's type_witnesses counter.
    proofs = report['witnesses']
    report.update(registrations=delta, auxiliary_witnesses=proofs,
                  witnesses={name:proofs[name] for name in plan['expected_type_witnesses']})
    return report
