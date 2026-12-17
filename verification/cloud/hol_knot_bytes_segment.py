"""Authenticate hoist, byte pipeline, frozen slot and builder modules.

Retain original provenance and the reversible hoist-head mapping. The two
generated-prelude bindings are checked separately against upstream bytes.
The caller authenticates both states, command inputs and the previous replay.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

import hol_knot_scan_schedule as previous
from hol_knot_scan_schedule import decoder, history, irun, knot, semantic, split, scan
import hol_knot_bytes_prepared as prepared
import hol_knot_bytes_types as types
import hol_knot_hoist_binding as mapping
import hol_knot_prelude as prelude
import hol_knot_tail_sources as tail
from hol_stage2_linux_audit_v1 import require

FIRST, LAST = 1364, 1392
TAG = 'BYTES_'
AUDITOR, TERMINAL = 'Native_bytes_export_audit', 'Native_bytes_end'
PROTOCOL = (TAG,'HABS_','HBYTES_')
ARITH = 'Hol_knot_bytes_arithmetic'
ARITHMETIC = Path(__file__).resolve().with_name(ARITH.lower()+'.ml')
ARITH_SHA = '56f086c7f7b845fe5cac4d721aea95aa50fb11e96422b69715ce11350bbfffc9'
ARITH_ROWS = {1381:1,1390:6,1391:2}
PLAN = '47cd2fc74e2a06c8f2232fd040f53442d70987680be683bf444e462c30b1a373'
OBSERVER = 'd09f7c4dd2f085b8236eec0c69f7aca49cce7893a3d1296fd45adaebd5cb1085'
CONTINUATION = 'd2e65c12af00415740765c57a680f16a0c08451b631eb644252160c4cd25e5e8'


def check_plan(plan):
    require(history.digest(plan) == PLAN and (plan['first'],plan['last']) == (FIRST,LAST)
            and [r['order'] for r in plan['ordered_sources']] == list(range(FIRST,LAST+1)),
            'changed byte pipeline plan')
    require(not plan['expected_abbreviations'] and not plan['expected_inductive_bindings']
            and len(plan['inputs']) == 133 and len(plan['expected_type_witnesses']) == 6
            and [r['name'] for r in plan['expected_type_bindings']] == list(types.SPECS)
            and [r['name'] for r in plan['prelude_bindings']] == [prelude.LINE_THM,prelude.CHUNK_THM]
            and len(plan['expected_exact_exports']) == 213
            and Counter(r['kind'] for r in plan['expected_exact_declaration_bindings']) ==
            dict(new_definition=45,new_recursive_definition=17), 'wrong byte pipeline bindings')


def selection(prior,inputs):
    plan = tail.base.select(FIRST,LAST,prior,inputs,segment=tail)
    ids = {r['unit']:r['order'] for r in plan['ordered_sources']}
    plan['expected_inductive_bindings'] = []
    plan['prelude_bindings'] = []
    changed = set()
    for table in ('expected_exact_exports','expected_exact_declaration_bindings'):
        out = []
        for original in plan[table]:
            i = ids[original['unit']]
            if i == prelude.ROW:
                require(table.endswith('declaration_bindings'),'unexpected prelude export')
                plan['prelude_bindings'].append(original)
                continue
            transformed, = mapping.bindings(i,[original])
            if original != transformed:
                changed.add(original['name'])
            out.append(transformed)
        plan[table] = out
    require(changed == mapping.USES,'different hoist renaming')
    return plan


def registry(prior,plan,units):
    ids = {r['unit']:r['order'] for r in semantic.root({})['ordered_units']}
    require(prior[-2:] == [scan.AUDITOR,scan.TERMINAL] and irun.ARITH in prior
            and knot.ARITH_UNIT in prior and [ids[u] for u in prior if u in ids] == semantic.schedule(1,FIRST-1)
            and units == [ARITH]+[r['unit'] for r in plan['ordered_sources']] + [AUDITOR,TERMINAL]
            and [ids[u] for u in units[1:-2]] == list(range(FIRST,LAST+1))
            and len({u.lower() for u in prior+units}) == len(prior+units), 'unexpected byte registry')
    available = set(prior)
    for row in plan['ordered_sources']:
        unit = row['unit']
        candidate = plan['interface_plan']['source_visibility_candidates'][unit]
        require(not candidate['unresolved'] and not candidate['candidate_additional_opens']
                and set(row['dependency_units']) <= available,'unavailable byte compiler dependency ' + unit)
        available.add(unit)
    require({ids[u] for u in available if u in ids} == set(range(1,LAST+1)), 'incomplete prefix')


def render(plan):
    check_plan(plan)
    text = knot.render(plan,'NEXT_').decode()
    require(text.count('Printf.printf "NEXT_') == 4 and text.count('print_endline "NEXT_COMPLETE"') == 1,
            'unexpected observer template')
    text = text.replace('Printf.printf "NEXT_', 'Printf.printf "BYTES_')
    text = text.replace('print_endline "NEXT_COMPLETE"', 'print_endline "BYTES_COMPLETE"')
    start = '    match List.filter generated (type_vars_in_term parsed),'
    end = '  if hyp th <> [] || frees actual <> []'
    require(text.count(start) == text.count(end) == 1,'unexpected parse check')
    text = text[:text.index(start)] + scan.terms.REPARSE.replace('SCAN_REPARSE','BYTES_REPARSE') + text[text.index(end):]
    data = prelude.observer() + prepared.instrument(text,plan).encode()
    require(sha256(data).hexdigest() == OBSERVER,'changed byte observer')
    return data


def continuation(plan,units):
    check_plan(plan)
    require(units == [ARITH]+[r['unit'] for r in plan['ordered_sources']] + [AUDITOR,TERMINAL],
            'incorrect byte continuation order')
    text = irun.continuation(plan,units)
    a,b = b'Printf.printf "IRUN_', b'emit_state "IRUN"'
    require(text.count(a) == 4 and text.count(b) == 1 and text.count(b'if List.mem name [] then') == 1
            and text.count(b'check_state ();\n    observe_relations name;') == 1
            and text.count(b'checked_abbrevs name;') == 1,'wrong byte control sites')
    result = text.replace(a,b'Printf.printf "BYTES_').replace(b,b'emit_state "BYTES"')
    require(sha256(result).hexdigest() == CONTINUATION,'different byte continuation')
    return result


def staged_bindings(build,plan):
    check_plan(plan)
    irun.sources.normal_bindings(build,plan)
    archive = semantic.root({})['ordered_units']
    exp,dec,ty = [],[],[]
    helper = build/ARITHMETIC.name
    require(helper.resolve(strict=True) == helper and tail.base.read(helper,ARITH_SHA,{}) ==
            tail.base.read(ARITHMETIC,ARITH_SHA,{}),'changed arithmetic helper')
    for row in plan['ordered_sources']:
        i,unit,src = row['order'],row['unit'],row['source']
        original = archive[i-1]
        path = build/(unit.lower()+'.ml')
        require(path.resolve(strict=True) == path and original['unit'] == unit
                and original['host_source'] == src['path']
                and original['host_source_sha256'] == src['historical_sha256'] == src['sha256']
                and original['export_arrays'] == row['original_export_arrays'],
                'different source provenance ' + unit)
        data = path.read_bytes()
        require(data == mapping.stage(i,tail.base.read(tail.base.local(src['path']),src['sha256'],{})),
                'wrong staged byte source ' + unit)
        if i == prelude.ROW:
            require(prelude.source_bindings(data,tail.base.read(prelude.PIN,tail.PRELUDE,{})) ==
                    plan['prelude_bindings'],'wrong prelude source bindings')
            continue
        clean,masked = tail.base.source_text(data,unit)
        for dest,entries in zip((exp,dec,ty),tail.bindings(original,clean,masked),strict=True):
            dest.extend(entries)
    require(exp == plan['expected_exact_exports'] and dec == plan['expected_exact_declaration_bindings']
            and ty == plan['expected_type_bindings'],'different staged byte bindings')


def extension(prior,inputs):
    plan = selection(prior,inputs)
    check_plan(plan)
    units = [ARITH]+[r['unit'] for r in plan['ordered_sources']] + [AUDITOR,TERMINAL]
    registry(prior,plan,units)
    upstream = tail.base.read(prelude.PIN,tail.PRELUDE,inputs)
    files = {ARITHMETIC.name:tail.base.read(ARITHMETIC,ARITH_SHA,inputs)}
    opens = {ARITH:[]}
    for row in plan['ordered_sources']:
        i,unit,src = row['order'],row['unit'],row['source']
        data = mapping.stage(i,tail.base.read(tail.base.local(src['path']),src['sha256'],inputs))
        files[unit.lower()+'.ml'] = data
        uses = re.findall(rb'\b(?:ARITH_RULE|(?:ASM_)?ARITH_TAC)\b',data)
        require(len(uses) == ARITH_ROWS.get(i,0),'different byte arithmetic sites '+unit)
        opens[unit] = [ARITH] if uses else []
        if i == prelude.ROW:
            require(prelude.source_bindings(data,upstream) == plan['prelude_bindings'],'invalid prelude origin')
    files[AUDITOR.lower()+'.ml'] = render(plan)
    files[TERMINAL.lower()+'.ml'] = b'let () = print_endline "BYTES_END"\n'
    require(set(files) == {u.lower()+'.ml' for u in units}, 'missing staged byte file')
    return plan,files,units,opens


def audit_records(old,new,plan,rows,prior,units):
    check_plan(plan)
    registry(prior,plan,units)
    decoder._inherited(old)
    decoder._inherited(new)
    require(set(split.RELATIONS) | set(previous.previous.HISTORY_HEADS) <= old['constants'].keys()
            and semantic.FUTURE.keys() <= old['constants'].keys() and old['types'][irun.sources.SPLIT] == 0
            and set(scan.types.SCHEMAS) <= old['types'].keys(), 'incomplete Scan predecessor')
    rows,summary = types.abbreviations(old,new,units,rows,TAG)
    rows,closures = prepared.verify(rows,new)
    pos = 0

    def peek():
        return rows[pos][0] if pos < len(rows) else None

    def take(*fields,extra=0):
        nonlocal pos
        require(pos < len(rows) and rows[pos][:len(fields)] == list(fields)
                and len(rows[pos]) == len(fields)+extra, 'wrong byte event ' + str(fields[:2]))
        pos += 1
        return rows[pos-1][len(fields):]

    expected = {'exports':('EXPORT',plan['expected_exact_exports']),
                'declarations':('DECLARATION',plan['expected_exact_declaration_bindings'])}
    report = dict(exports=[],declarations=[],witnesses={},renamings=[],proof_acceptance=False,
                  full_port_complete=False,prepared_closures=closures,abbreviations=summary)
    declarations = {}
    for i,unit in enumerate(units):
        take(TAG+'LOADING',unit)
        if unit == AUDITOR:
            prelude_raw = prelude.observations(new,rows[pos:pos+2])
            pos += 2
            for key,(kind,entries) in expected.items():
                for entry in entries:
                    result,actual = scan.terms.pair(take,peek,TAG,kind,entry,new,report['renamings'])
                    report[key].append(result)
                    if key == 'declarations':
                        declarations[entry['name']] = actual
            for name in plan['expected_type_witnesses']:
                raw, = take(TAG+'WITNESS',name,'0','0',extra=1)
                report['witnesses'][name] = raw
            take(TAG+'COMPLETE')
        if unit == TERMINAL:
            take(TAG+'END')
        take(TAG+'UNITS',unit,*sorted(prior+units[:i+1]))
    require(pos == len(rows),'trailing byte events')
    ordered = [k for r in plan['ordered_sources'] for k in r['declaration_bindings']]
    bindings = {r['name']:r for key in ('prelude_bindings','expected_exact_declaration_bindings') for r in plan[key]}
    require(len(ordered) == len(bindings) == 64 and set(ordered) == set(bindings), 'wrong declaration inventory')
    heads = [bindings[k]['head'] for k in ordered]
    delta,rhs = types.verify(old,new,plan,report['witnesses'],heads)
    for entry in plan['expected_exact_declaration_bindings']:
        scan.terms.check(entry,declarations[entry['name']],rhs,new)
    report['hoist'] = mapping.check_kernel(old,new,{k:v['hex'] for k,v in declarations.items()})
    records = [r for r in new['terms']['DEFINITION'][:78] if r['alpha'][1][2][1] in (prelude.LINES,prelude.CHUNKS)]
    report['prelude'] = prelude.check_declarations(new,records,prelude_raw,
                                                  tail.base.read(prelude.PIN,tail.PRELUDE,{}))
    delta['declaration_bodies'] = {bindings[n]['head']:bindings[n]['kind'] for n in ordered}
    report['registrations'] = delta
    return report
