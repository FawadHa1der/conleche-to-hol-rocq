#!/usr/bin/env python3
"""Review the scheduled HOL installer replay through row 715.

Only 568 through 602 form a new contiguous prefix. Rows 603, 604, 606
and 612 must be replayed after 1128. The offline mode reads no live
builds. This checker never starts a proof process.
"""
import argparse
from collections import Counter
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
CLOUD = (HERE.parents[1] if HERE.parent.name == 'evidence'
         else Path('/workspace/conleche-to-hol-rocq/verification/cloud'))
REFERENCE = CLOUD/'evidence'/'hol-rows-568-715-v2'
BUILD = Path('/workspace/.proof-native/hol-rows-568-715-v3')
DRIVER = CLOUD/'hol_knot_irun_schedule.py'
MONITOR = CLOUD/'hol_irun_schedule_exit.py'
ADDED = {
    DRIVER: 'e3db289a69661f4c8cf10ff2ca36e4fddc6092220cd8bef685cfa158e5b55e0e',
    MONITOR: '8c632654cb142cfdeb07f673bb2e7687d500587f48a133ed24f0e67f8e1539ab',
}
REVIEW_SHA = 'b2407aabda9a8664be2e3b5392a3e3df607f543f37c7732c359da5355ce3715f'
SCHEDULE_SHA = '0425a22162eebc36e572d220f2848aa880d439608b282a907d552a2e201933f1'
PLAN_SHA = 'a6b8a04070ec12189be774344aace364296d42e4a0acada354b9cb93c6106730'
OBSERVER_SHA = '2cbfe462c3529d5ac74bb11ba698dfeb9fac10a7be146c2cbc3d2b438c28666f'
CONTINUATION_SHA = '923dee75dc12180336cac43ac82ab58986d1b41f40fd0999bce3f4b40fa3bf3a'

path = REFERENCE/'review.py'
raw = path.read_bytes()
if path.resolve(strict=True) != path or hashlib.sha256(raw).hexdigest() != REVIEW_SHA:
    raise ValueError('different reviewed IRUN retry')
retry = importlib.util.module_from_spec(importlib.util.spec_from_file_location('_retry',path))
exec(compile(raw,str(path),'exec'),vars(retry))
base, c, require = retry.base, retry.c, retry.require
order = retry.load('_history_schedule',HERE/'history_schedule.py',SCHEDULE_SHA)
OBSERVER = c.AUDITOR.lower()+'.ml'
DEFERRED = (603,604,606,612)


def checker_pins():
    retry.checker_pins()
    require(retry.CLOUD == CLOUD and retry.HERE == REFERENCE and order.DEFER == DEFERRED,
            'wrong IRUN reviewer or schedule')
    for name,pin in ADDED.items():
        retry.pinned(name,pin)
    monitor = retry.load('_scheduled_monitor',MONITOR,ADDED[MONITOR])
    require(monitor.MONITOR == 'verification/cloud/'+MONITOR.name
            and monitor.DRIVER == 'verification/cloud/'+DRIVER.name
            and monitor.BASE_HASH == base.hol_irun_exit.BASE_HASH, 'wrong scheduled monitor')
    retry.pinned(CLOUD/'driver_exit.py',monitor.BASE_HASH)
    return monitor


def recipe(earlier):
    # Validate the full v2 recipe against the 148 original source files
    # before projecting. The one staged repair remains pinned and checked.
    original, files, _, _, _ = retry.recipe(earlier)
    report = order.audit()
    selected = [i for i in range(568,716) if i not in DEFERRED]
    require(selected == report['immediate_rows'] and report['after_order'] == 1128
            and report['catalogue_sha256'] == c.CATALOG_SHA, 'wrong history schedule')
    rows = [original['ordered_sources'][i-568] for i in selected]
    require([e['order'] for e in rows] == selected, 'wrong original order')
    names, known = [], set(earlier)
    for row in rows:
        u = row['unit']
        require(u not in known and set(row['dependency_units']) <= known,
                'unscheduled dependency of '+u)
        names.append(u)
        known.add(u)
    require(set(names).isdisjoint(order.DEFERRED), 'deferred client was not removed')
    source = original['interface_plan']['source_visibility_candidates']
    chosen = {u:source[u] for u in names}
    plan = dict(original,ordered_sources=rows,deferred_orders=list(DEFERRED),
                interface_plan=dict(source_visibility_candidates=chosen))
    for table,key in [('expected_exact_exports','expected_exports'),
                      ('expected_exact_declaration_bindings','declaration_bindings')]:
        by_name = {entry['name']:entry for entry in original[table]}
        plan[table] = [by_name[n] for row in rows for n in row[key]]
    opens = {u:chosen[u]['candidate_additional_opens'] for u in names}
    units = names+[c.AUDITOR,c.TERMINAL]
    for unit in order.DEFERRED:
        del files[unit.lower()+'.ml']
    files['knot-plan.json'] = c.encoded(plan)
    files[OBSERVER] = c.observer(plan)
    control = c.continuation(units)
    require(c.digest(files['knot-plan.json']) == PLAN_SHA and c.digest(files[OBSERVER]) == OBSERVER_SHA
            and c.digest(control) == CONTINUATION_SHA and len(plan['inputs']) == 353
            and len(files) == 147 and len(names) == 144 and len(plan['expected_exact_exports']) == 447
            and len(plan['expected_exact_declaration_bindings']) == 42
            and c.after_counts(plan) == (3,2601,34,83,2761), 'wrong projected recipe')
    return plan,files,units,opens,control


def summary():
    return dict(retry.summary(),deferred_orders=list(DEFERRED),contiguous_through=602)


def check_summary(checked):
    retry.check_summary(checked)
    require(checked['deferred_orders'] == list(DEFERRED)
            and all(type(i) is int for i in checked['deferred_orders'])
            and type(checked['contiguous_through']) is int and checked['contiguous_through'] == 602,
            'wrong claim of source coverage')


def inventory(expected,jobs):
    """Check all unchanged inputs against the first request as a second check.

    The live base inventory independently derives every hash, including
    the changed bootstrap, plan, observer and actual staged sources.
    The recorded failed attempt supplies no proof or object credit.
    """
    old = retry.baseline()
    def move(path):
        return path.replace(str(retry.ORIGINAL),str(BUILD))
    require(len(jobs) == 139 and jobs[-1] == ('ocamlrun',[move(p) for p in old['command']],set()),
            'different runtime command')
    previous = {move(p):v for p,v in old['inputs'].items()}
    deferred = {str(BUILD/(u.lower()+suffix)) for u in order.DEFERRED for suffix in ('.ml','.cmo','.cmi')}
    generated = [p for _,_,outputs in jobs for p in outputs]
    outputs = set(generated)
    require(len(previous) == 6650 and len(outputs) == len(generated) == 295
            and outputs.isdisjoint(deferred) and outputs | deferred <= previous.keys(),
            'different scheduled outputs')
    for path in outputs | deferred:
        del previous[path]
    for path,digest in {retry.NAME:retry.STAGED_SHA,'knot-plan.json':PLAN_SHA,OBSERVER:OBSERVER_SHA}.items():
        require(str(BUILD/path) in previous,'missing scheduled input')
        previous[str(BUILD/path)] = digest
    # The bootstrap contains the newly rendered continuation. Its digest
    # comes from the verified LFP bytes plus the exact expected suffix.
    boot = str(BUILD/base.ext.BOOT)
    require(boot in previous and boot in expected,'missing bootstrap')
    previous[boot] = expected[boot]
    require(expected == previous,'different scheduled input map')
    extended = expected.copy()
    for path,pin in {**retry.EXTRA,**ADDED}.items():
        retry.pinned(path,pin)
        require(str(path) not in previous,'duplicate scheduled control')
        extended[str(path)] = pin
    require(len(extended)+len(outputs) == 6643,'wrong inventory size')
    return extended


def verify_evidence(prev,monitor,prior,earlier,plan,files,units,jobs,expected):
    """The v1 receipt contract with sparse source counts and the v3 launcher."""
    build = BUILD
    require(HERE == CLOUD/'evidence'/build.name,'wrong evidence directory')
    checked = prev.read(HERE/'checked-replay.json')
    check_summary(checked)
    result = prev.read(build/'knot-result.json',checked['result_sha256'])
    audit = prev.read(build/'knot-audit.json',checked['audit_sha256'])
    require(set(audit) == {'exports','declarations','renamings','witnesses','registrations',
                           'abbreviations','proof_acceptance','full_port_complete','ordinary_registrations',
                           'auxiliary_witnesses','combined_registrations'}, 'unknown IRUN audit fields')
    prev.flags(checked,result,audit,plan)
    origins = dict(prev.PRIOR_ORIGINS,knot355_result_sha256=prev.RESULT355,knot355_review_sha256=prev.REV355,
                   knot567_result_sha256=base.RESULT567,knot567_review_sha256=base.REV567)
    prev.exit_status(monitor,['verification/cloud/hol_knot_irun_schedule.py','--build',str(build),*prev.THROUGH,
                    '--through355',str(prev.PRIOR),prev.RESULT355,'--through567',str(base.PRIOR),base.RESULT567,
                    '--review-sha256',base.REV567,'--last','715'],checked['result_sha256'])
    require(all((x['first'],x['last']) == (568,715) and all(x[k] == h for k,h in origins.items())
                for x in (checked,result)) and result['status'] == 'knot_mathematical_replay_passed_pending_review'
            and 'exception' not in result and checked['audit_reproduced'] is True
            and checked['plan_sha256'] == c.digest(files['knot-plan.json']) == PLAN_SHA
            and checked['audit_sha256'] == result['audit_sha256']
            and prior['stage3_review_sha256'] == result['stage3_review_sha256'], 'wrong IRUN replay')
    require(checked['sources'] == len(plan['ordered_sources']) == 144
            and checked['registered_units'] == len(earlier)+len(units) == 1165
            and prior['baseline_units'] == result['baseline_units']
            and result['loaded_units'] == prior['loaded_units']+units, 'wrong source inventory')
    for name,data in files.items():
        require(not (build/name).is_symlink() and (build/name).read_bytes() == data,'wrong staged file '+name)
    for want,job in zip(jobs,result['commands'],strict=True):
        require(want == (job['label'],job['command'],set(job['outputs']))
                and not expected.keys() & job['outputs'].keys(), 'wrong job '+want[0])
        expected.update(job['outputs'])
    require(len(expected) == 6643 and expected == result['inputs'],'unexpected replay input or output')
    require(build != prev.PRIOR and all(e['runner_sha256'] == base.PARALLEL_SHA for e in result['commands']),
            'unexpected supervisor')
    log = prev.receipts(build,result,checked,len(jobs))
    return checked,result,audit,log


def offline():
    checker_pins()
    base.prior_checker()
    plan,files,units,opens,control = recipe(c.preview_prefix(715))
    groups = sum((len(list(g))+15)//16 for _,g in itertools.groupby(opens.values()))
    require(groups+6 == 139,'wrong schedule length')
    size = sum(len(files[u.lower()+'.ml']) for u in opens)
    original = size-len(files[retry.NAME])+len(retry.pinned(CLOUD.parents[1]/'hol-light'/retry.NAME,retry.SOURCE_SHA))
    return dict(first=568,last=715,sources=len(opens),source_bytes=original,staged_source_bytes=size,
                units=len(units),plan_inputs=len(plan['inputs']),expected_commands=groups+6,exports=447,
                declarations=42,bodies=Counter(d['kind'] for d in plan['expected_exact_declaration_bindings']),
                type_witnesses=0,relation_witnesses=3,inductive_relations=[c.HEAD],
                expected_abbreviation_snapshots=len(units)+1,expected_new_constants=43,
                expected_new_definitions=43,plan_sha256=PLAN_SHA,observer_sha256=OBSERVER_SHA,
                continuation_sha256=CONTINUATION_SHA,source_only=True,preview_only=True,
                predecessor_checked=False,component_replay_accepted=False,proof_acceptance=False,
                full_port_complete=False,statements_changed=0,**summary())


def review():
    require(HERE == CLOUD/'evidence'/BUILD.name,'wrong evidence directory')
    monitor = checker_pins()
    prev = base.prior_checker()
    prior, old_log, log_hash, boot = base.predecessor(prev)
    earlier = prior['baseline_units']+prior['loaded_units']
    plan,files,units,opens,control = recipe(earlier)
    files[base.ext.BOOT] = boot+control
    jobs = base.schedule(prior,units,opens,BUILD)
    expected = base.inventory(prev,prior,old_log,log_hash,BUILD,plan,files,retry.OLD_DRIVER)
    checked,result,audit,log = verify_evidence(prev,monitor,prior,earlier,plan,files,units,jobs,
                                              inventory(expected,jobs))
    middle,state,formulas = base.raw_review(old_log,log,earlier,units,audit,plan,prev.prior_equations)
    semantic = base.mathematical_review(middle,state,plan,audit,checked,formulas)
    return dict(first=568,last=715,commands=len(jobs),previous_review_sha256=base.REV567,
                component_replay_accepted=True,mathematical_prefix_before=908,mathematical_prefix_after=943,
                mathematical_sources_added=checked['sources'],mathematical_sources_after=1052,
                closed_exports=checked['exports'],declarations=checked['declarations'],
                new_type_operators=len(checked['new_types']),type_witnesses=checked['type_witnesses'],
                registered_units_after=checked['registered_units'],registered_units_before=1019,
                new_constants=checked['new_constants'],new_basic_definitions=checked['new_definitions'],
                abbreviations=audit['abbreviations'],preserved_axioms=3,preserved_rewrites=34,
                snapshots=dict(LFP=base.BASE,IRUN=base.after_counts(plan)),statements_changed=0,**summary(),
                command_inputs=len(result['inputs']),**semantic,review_sha256=prev.sha(HERE/'checked-replay.json'),
                result_sha256=checked['result_sha256'],runtime_log_sha256=checked['runtime_log_sha256'],
                audit_sha256=checked['audit_sha256'],plan_sha256=checked['plan_sha256'],
                bootstrap_sha256=c.digest(files[base.ext.BOOT]),observer_sha256=c.digest(files[OBSERVER]),
                full_port_complete=False,proof_acceptance=False)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--last',type=int,choices=(715,),default=715)
    parser.add_argument('--version',type=int,choices=(3,),default=3)
    parser.add_argument('--offline',action='store_true')
    args = parser.parse_args(argv)
    print(json.dumps(offline() if args.offline else review(),sort_keys=True,indent=2))


if __name__ == '__main__':
    main()
