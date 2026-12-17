"""Authenticate the split install, fueled split and actual cached installer.

Use only original compiler dependencies and the pinned arithmetic helper.
Track the pending datatype and every relation witness in source order.
This module never starts a compiler or a proof job.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

import hol_knot_history_schedule as previous
import hol_split_tactics as tactics
from hol_knot_history_schedule import decoder, history, irun, knot, semantic
from replay_hol_stage2 import require

sources = irun.sources
FIRST, LAST = 1129, 1350
TAG = 'SPLIT_'
AUDITOR, TERMINAL = 'Native_split_export_audit', 'Native_split_end'
PROTOCOL = (TAG, 'HABS_')
RELATIONS = ('source_splitInstallRun', 'source_fueledSplitRun', 'source_actualCachedInstallRun')
PLAN = '63eb2a9367301a4146912cd5bf3b4b5a01fc9d37b5a8b33489765e96a8736106'
OBSERVER = 'e1296fa4046d3f49aab671ddcbae561dee91ae4b6b907b934ccc8e3bee7c1ba9'
CONTINUATION = '3b7a8f6f760a219209f0968a712b16d7dd8899df0579747643494af3afb4491a'


def check_plan(plan):
    require(history.digest(plan) == PLAN and (plan['first'], plan['last']) == (FIRST, LAST),
            'unexpected split plan')
    sources.check_plan(plan)
    require(irun.support(plan) == [irun.ARITH] and len(plan['ordered_sources']) == 222
            and len(plan['expected_exact_exports']) == 780 and len(plan['inputs']) == 678
            and Counter(r['kind'] for r in plan['expected_exact_declaration_bindings'])
            == dict(new_definition=133, new_recursive_definition=54)
            and [r['head'] for r in plan['expected_inductive_bindings']] == list(RELATIONS)
            and [r['order'] for r in plan['expected_inductive_bindings']] == [1308,1314,1349]
            and [r['name'] for r in plan['expected_type_bindings']] == [sources.SPLIT]
            and len(plan['expected_type_witnesses']) == 2 and len(irun.audit.names(plan)) == 11
            and not plan['expected_abbreviations'], 'wrong auxiliary or installation inventory')


def registry(prior, plan, units):
    ids = {r['unit']:r['order'] for r in previous.previous.catalogue()}
    require(prior[-2:] == [history.AUDITOR,history.TERMINAL] and knot.ARITH_UNIT in prior
            and [ids[u] for u in prior if u in ids] == semantic.schedule(1,FIRST-1)
            and units == [irun.ARITH] + [r['unit'] for r in plan['ordered_sources']] + [AUDITOR,TERMINAL]
            and [ids[u] for u in units[1:-2]] == list(range(FIRST,LAST+1))
            and len({u.lower() for u in prior + units}) == len(prior + units), 'unexpected split registry')
    available = set(prior)
    for row in plan['ordered_sources']:
        unit = row['unit']
        candidate = plan['interface_plan']['source_visibility_candidates'][unit]
        require(not candidate['unresolved']
                and set(candidate['candidate_additional_opens']) <= set(row['dependency_units']) <= available,
                'unavailable compiler prerequisite ' + unit)
        available.add(unit)
    require({ids[u] for u in available if u in ids} == set(range(1,LAST+1)), 'incomplete prefix')


def render(plan):
    check_plan(plan)
    text = irun.render(plan)
    a, b = b'Printf.printf "IRUN_', b'print_endline "IRUN_COMPLETE"'
    require(text.count(a) == 4 and text.count(b) == 1 and text.count(b'check "RULES" name') == 3,
            'unexpected split observer template')
    text = text.replace(a,b'Printf.printf "SPLIT_').replace(b,b'print_endline "SPLIT_COMPLETE"')
    require(sha256(text).hexdigest() == OBSERVER, 'changed split observer')
    return text


def continuation(plan, units):
    check_plan(plan)
    text = irun.continuation(plan,units)
    a,b = b'Printf.printf "IRUN_', b'emit_state "IRUN"'
    require(text.count(a) == 4 and text.count(b) == 1
            and text.count(b'check_state ();\n    observe_relations name;') == 1
            and text.count(b'checked_abbrevs name;') == 1, 'unexpected split continuation')
    text = text.replace(a,b'Printf.printf "SPLIT_').replace(b,b'emit_state "SPLIT"')
    require(sha256(text).hexdigest() == CONTINUATION, 'changed split continuation or load order')
    return text


def extension(prior, inputs):
    plan, files, originals, opens = irun.extension(prior,inputs,LAST,FIRST)
    check_plan(plan)
    sources.source_bindings(sources.base.ROOT / 'hol-light',plan)
    units = originals[:-2]+[AUDITOR,TERMINAL]
    registry(prior,plan,units)
    require(originals[-2:] == [irun.AUDITOR,irun.TERMINAL]
            and files.pop(irun.AUDITOR.lower()+'.ml') == irun.render(plan)
            and files.pop(irun.TERMINAL.lower()+'.ml') == b'let () = print_endline "IRUN_END"\n'
            and list(opens) == units[:-2] and not opens[irun.ARITH], 'wrong base observer or opens')
    for row in plan['ordered_sources']:
        i,unit = row['order'],row['unit']
        name = unit.lower()+'.ml'
        payload = files[name]
        vis = plan['interface_plan']['source_visibility_candidates'][unit]
        uses = bool(re.search(rb'\b(?:ARITH_RULE|(?:ASM_)?ARITH_TAC|LT_SUC_REFL)\b',payload))
        require(uses == (i in irun.ARITH_ROWS)
                and opens[unit] == vis['candidate_additional_opens'] + ([irun.ARITH] if uses else []),
                'changed arithmetic site or compile order ' + unit)
        if i in tactics.UNITS:
            require(tactics.UNITS[i][0] == unit and row['source']['sha256'] == tactics.ORIGINAL[i],
                    'unexpected source repair location')
            files[name] = tactics.repair(i,payload)
    files[AUDITOR.lower()+'.ml'] = render(plan)
    files[TERMINAL.lower()+'.ml'] = b'let () = print_endline "SPLIT_END"\n'
    require(set(files) == {u.lower()+'.ml' for u in units}, 'wrong staged source inventory')
    return plan,files,units,opens


def staged_bindings(build, plan):
    """Require every original registration, rule, theorem and export in staged source."""
    check_plan(plan)
    archive = previous.previous.catalogue()
    sources.normal_bindings(build,plan)
    path = Path(build)/(irun.ARITH.lower()+'.ml')
    require(path.resolve(strict=True) == path
            and sources.base.read(path,irun.ARITH_SHA,{}) ==
            sources.base.read(irun.ARITHMETIC,irun.ARITH_SHA,{}), 'changed arithmetic support')
    actual = ([], [], [], [])
    for row in plan['ordered_sources']:
        i,name,src = row['order'],row['unit'],row['source']
        original = archive[i-1]
        require(name == original['unit'] and original['host_source'] == src['path']
                and original['host_source_sha256'] == src['historical_sha256'] == src['sha256']
                and original['export_arrays'] == row['original_export_arrays'],
                'changed original source ' + name)
        path = Path(build)/(name.lower()+'.ml')
        require(path.resolve(strict=True) == path, 'linked staged file ' + name)
        data = path.read_bytes()
        expected = sources.base.read(sources.base.local(src['path']),src['sha256'],{})
        if i in tactics.UNITS:
            require(name == tactics.UNITS[i][0], 'wrong tactic location')
            expected = tactics.repair(i,expected)
        require(data == expected, 'different staged bytes ' + name)
        text,masked = sources.base.source_text(data,name)
        for dest,records in zip(actual[:3],sources.bindings(original,text,masked),strict=True):
            dest.extend(records)
        if i in sources.SPECS:
            actual[3].append(sources.relation(original,text,masked))
    for key, records in zip(('expected_exact_exports','expected_exact_declaration_bindings',
                            'expected_type_bindings','expected_inductive_bindings'),actual,strict=True):
        require(plan[key] == records, 'different staged bindings ' + key)


def registrations(rows, plan, proofs):
    """Match every newly registered triple to its named rules, induct and cases."""
    expected = {r['unit']:r['witnesses'] for r in plan['expected_inductive_bindings']}
    seen = []
    for i,row in enumerate(rows):
        if row[:1] == [TAG+'LOADING'] and len(row) == 2 and row[1] in expected:
            unit = row[1]
            require(rows[i+1:i+2] == [[TAG+'REGISTER',unit,*(proofs[n] for n in expected[unit])]],
                    'missing or mismatched registration ' + unit)
            seen.append(unit)
    require(seen == list(expected) and sum(row[:1] == [TAG+'REGISTER'] for row in rows) == 3,
            'extra, missing or reordered registration')
    return [row for row in rows if row[:1] != [TAG+'REGISTER']]


def combined(report,plan,proofs,counts):
    """Report the two datatype witnesses separately while keeping all eleven raw observations."""
    ordinary = report['registrations']
    types = plan['expected_type_witnesses']
    extra = set(counts['auxiliaries'])
    fixed = set(RELATIONS) | {'_mk_'+sources.SPLIT,'_dest_'+sources.SPLIT,irun.audit.CONSTRUCTOR}
    require(not report['witnesses'] and not ordinary['new_types']
            and ordinary['new_constants'] == ordinary['new_definitions'] == 187
            and list(proofs) == irun.audit.names(plan) and len(proofs) == 11 and len(types) == 2
            and counts['new_constants'] == 194 and counts['new_definitions'] == 192
            and counts['relations'] == list(RELATIONS) and counts['types'] == [sources.SPLIT]
            and counts['auxiliaries'] == sorted(extra) and len(extra) == 7 and fixed <= extra
            and re.fullmatch(r'_[0-9]+',next(iter(extra-fixed))), 'incorrect split inventory')
    report.update(ordinary_registrations=ordinary, combined_registrations=counts,
                  auxiliary_witnesses=proofs, witnesses={k:proofs[k] for k in types},
                  registrations=dict(ordinary,new_constants=194,new_definitions=192,new_types={sources.SPLIT:0}))
    return report


def audit_records(old, new, plan, rows, prior, units):
    check_plan(plan)
    registry(prior,plan,units)
    decoder._inherited(old)
    decoder._inherited(new)
    require(previous.previous.DEFERRED_HEADS <= old['constants'].keys()
            and semantic.FUTURE.keys() <= old['constants'].keys()
            and set(RELATIONS).isdisjoint(old['constants']) and sources.SPLIT not in old['types'],
            'wrong inherited split registration boundary')
    rows,summary = irun.abbrevs.audit(rows,old,new,units,plan,TAG)
    require(summary['snapshots'] == 226, 'incomplete abbreviation trace')
    rows,proofs = irun.audit.take_proofs(rows,new,plan,TAG)
    rows = registrations(rows,plan,proofs)
    reduced,subset,counts = irun.audit.ordinary_view(old,new,plan,proofs)
    report = knot.audit_records(old,reduced,subset,rows,prior,units,AUDITOR,TERMINAL,TAG)
    report['abbreviations'] = summary
    return combined(report,plan,proofs,counts)
