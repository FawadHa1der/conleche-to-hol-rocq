#!/usr/bin/env python3
"""Independently review the single process running all four final HOL windows.

The long split reviewer authenticates the actual predecessor and command
policy. The four older validators contribute pure source and term checks,
never results or receipts. --offline reads the pinned controls only.
"""
import argparse
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
sys.setrecursionlimit(10000)
HERE = Path(__file__).resolve().parent
CLOUD = (HERE.parents[1] if HERE.parent.name == 'evidence'
         else Path('/workspace/conleche-to-hol-rocq/verification/cloud'))
PRIOR = Path('/workspace/.proof-native/hol-rows-1129-1350-v3')
BUILD = PRIOR.with_name('hol-rows-1351-1417-v1')
FOLDER = CLOUD/'evidence'/PRIOR.name
OLD = FOLDER/'component-review.json'
RESULT1350 = None
REV1350 = None
PREVIOUS_TEMPLATE = '57030e039f462f0f4e66c67d76ea307262d6bdfbf3fe339a5c431a9472743b11'
FINAL_REVIEW = 'e4cd82999d2d5552af6994421e1632417c35ff10370c4cba7d3699669e2225c0'
DRIVER_TEMPLATE = '9e38c903c148b17d08dc1f298a2d3105ea993c6daa413d2ffbea0e4038d3517e'
DRIVER = CLOUD/'hol_knot_joined.py'
MONITOR = CLOUD/'hol_joined_exit.py'
MONITOR_PIN = '1fd7c8dc8c2a1564694c5ce57e0bb90f9a6fc4b941c4885f21814eaaa9de34d8'
PLAN_SHA = '17ee28463d914eae35e0522aadd916c39353b048a6e50d1b7481d159ccf4e0dd'
FIRST,LAST = 1351,1417
PHASES = ('SCAN','BYTES','COMMITTED','FINAL')
DELTAS = ((280,262,9),(84,78,3),(121,115,3),(71,69,1))
WINDOWS = ((1351,1363,15,82,208,12),(1364,1392,32,213,62,6),
           (1393,1404,14,99,82,6),(1405,1417,15,77,67,2))
RECORDS = {'proof_acceptance','full_port_complete','exports','declarations','renamings',
           'witnesses','registrations','abbreviations'}
EXTRA = ({'sorted_closure'},{'prepared_closures','hoist','prelude'},
         {'diagnostic_normalization','auxiliary_witnesses','relation','registered_body_sha256'},
         {'datatype_constants','inherited_body_sha256','callback_projections'})


def controls():
    """Authenticate the pinned validator chain separately from the real split generation."""
    path = CLOUD/'evidence/hol-rows-1405-1417-v1/review.py'
    data = path.read_bytes()
    if sha256(data).hexdigest() != FINAL_REVIEW or path.resolve(strict=True) != path:
        raise ValueError('different final validator')
    last = importlib.util.module_from_spec(importlib.util.spec_from_file_location('_joined_final',path))
    exec(compile(data,str(path),'exec'),vars(last))
    prior_path = FOLDER/'review.py'
    source,pins = last.history.template(prior_path,1128,PREVIOUS_TEMPLATE)
    split = last.load('_joined_split',prior_path,source)
    parent = split.prior_checker()
    base = last.previous.previous.previous.previous
    last.require(last.CLOUD == CLOUD == split.CLOUD and split.BUILD == PRIOR and split.HERE == FOLDER
                 and [split.RESULT1128,split.REV1128] == pins
                 and (base.SOURCE_PIN,base.TERM_PIN) ==
                     ('9051360c04cac1c6b2c5df4f2a73d4f1e5d245d1c21ab2b4c90f5d2d43f3b002',
                      '963c3c04f39706ecc427eb1d11f71eca27307e03ce5419ae5ec99234999717df')
                 and (split.SOURCE_PIN,split.TERM_PIN) ==
                     ('a7e0f1e2d354c0d3234ff60c04c0aa2ec81025496949d2d8549bf61765762517',
                      '606a8152d8d6f5f093bcbc7158ff6f3687dfb8f4fddb589f1aba4bb768ec0ed2')
                 and base.s.OBSERVER_SHA == split.s.ORIGINAL_OBSERVER
                 and base.s.PLAN_SHA == split.s.PLAN_SHA
                 and base.s.CONTINUATION_SHA == split.s.CONTINUATION_SHA
                 and base.PREVIOUS_TEMPLATE == 'd2480d8035ca07aa870ee1c0ca4cec53349522a45ce4f7914e9265fec24cc782'
                 and split.PREVIOUS_TEMPLATE == '42d4c1de26190c6a129e6ff8851a9f1bf89548100e6b7499457df877f4518e30'
                 and split.PRIOR == Path('/workspace/.proof-native/hol-rows-1002-1128-v3')
                 and (last.history.RESULT1001,last.history.REV1001) == (parent.RESULT1001,parent.REV1001),
                 'mismatched split, history or source validators')
    split.checker_pins(parent)
    return last,split,parent


final,previous,history = controls()
committed = final.previous
byte = committed.previous
scan = byte.previous
STAGES = (scan,byte,committed,final)
p = previous.s
require,digest,encoded = p.require,p.digest,p.encoded


def checker_pins():
    raw,pair = history.template(DRIVER,1350,DRIVER_TEMPLATE)
    require(pair == [RESULT1350,REV1350],'different joined driver pins')
    monitor = previous.load('_joined_monitor',MONITOR,p.d.read(MONITOR,MONITOR_PIN))
    require(monitor.MONITOR == 'verification/cloud/'+MONITOR.name
            and monitor.DRIVER == 'verification/cloud/'+DRIVER.name,'different monitor')
    p.d.read(CLOUD/'driver_exit.py',monitor.BASE_HASH)
    pins = {DRIVER:digest(raw),MONITOR:MONITOR_PIN}
    terms = []
    for stage in STAGES:
        _,driver_pin,data,nested = stage.checker_pins()
        require(driver_pin == stage.DRIVER_TEMPLATE,'standalone driver changed')
        pins[stage.DRIVER] = driver_pin
        for path,pin in stage.PINS.items():
            require(pins.setdefault(path,pin) == pin,'conflicting stage pin')
        terms.append(data)
    return monitor,pins,terms,nested


def preview_prefix():
    rows = p.d.archive()
    outside = {u for row in rows[FIRST-1:] for u in row['dependency_units']}-{row['unit'] for row in rows}
    return [rows[i-1]['unit'] for i in scan.s.orders(p)] + sorted(outside) + [
        p.ARITH_BASE,p.ARITH,*scan.s.PREVIOUS]


def segment(stage,prior,data,live):
    parent = p if stage is scan else stage.previous
    kw = dict(live=live) if stage is final else {}
    plan,files,units,opens,block = stage.s.recipe(parent,prior,data,**kw)
    require(files.pop('knot-plan.json') == encoded(plan)
            and units == [*opens,stage.s.AUDITOR,stage.s.TERMINAL]
            and set(files) == {name.lower()+'.ml' for name in units},'changed segment staging')
    first,last = plan['first'],plan['last']
    count = (first,last,len(units),len(plan['expected_exact_exports']),
             len(plan['expected_exact_declaration_bindings']),len(plan['expected_type_witnesses']))
    require(count == WINDOWS[STAGES.index(stage)],'wrong segment totals')
    changes = (dict(inductive_relations=[],relation_witnesses=0,deferred_orders=[],contiguous_through=last,
                    source_changes=0,statements_changed=0) if stage is scan else stage.s.summary())
    info = dict(first=first,last=last,sources=last-first+1,units=len(units),
                exports=count[3],declarations=count[4],type_witnesses=count[5],**changes,
                plan_sha256=digest(encoded(plan)),observer_sha256=digest(files[units[-2].lower()+'.ml']),
                continuation_sha256=digest(block))
    return plan,files,units,opens,block,info


def recipe(prior,terms,*,live=False):
    """Rebuild all sources and observers against the actual accumulated registry."""
    plans,files,schedule,bootstrap,stats = [],{},[],[],[]
    seen = list(prior)
    for stage,data in zip(STAGES,terms,strict=True):
        plan,extra,units,opens,block,info = segment(stage,seen,data,live)
        require(not extra.keys() & files.keys(),'overlapping segment files')
        plans.append(plan)
        files.update(extra)
        schedule.append((units,opens))
        bootstrap.append(block)
        stats.append(info)
        seen.extend(units)
    plan = dict(first=FIRST,last=LAST,segments=plans)
    files['knot-plan.json'] = encoded(plan)
    require(digest(files['knot-plan.json']) == PLAN_SHA
            and len(seen)-len(prior) == 76 and len(set(k.lower() for k in seen)) == len(seen)
            and len(files) == 77,'changed combined source plan')
    return plan,files,schedule,b''.join(bootstrap),stats


def coverage(stats):
    return dict(first=FIRST,last=LAST,sources=67,units=76,exports=471,declarations=419,
                type_witnesses=26,commands=24,plan_sha256=PLAN_SHA,inductive_relations=[committed.s.HEAD],
                relation_witnesses=7,deferred_orders=[],contiguous_through=LAST,source_changes=4,
                statements_changed=0,generated_bindings=6,renamed_quotations=5,
                callback_projections=final.s.PROJECTIONS,proof_acceptance=False,full_port_complete=False,
                segments=stats)


def fixture():
    _,_,terms,_ = checker_pins()
    history.prior_checker().prior_checker().base.prior_checker()
    _,_,_,_,stats = recipe(preview_prefix(),terms)
    return dict(**coverage(stats),source_only=True,preview_only=True,predecessor_checked=False,
                component_replay_accepted=False)


def predecessor(decoder,lfp):
    require(all(history.valid(pin) for pin in (RESULT1350,REV1350,previous.RESULT1128,previous.REV1128,
                   history.RESULT1001,history.REV1001,decoder.RESULT715,decoder.REV715)),'unverified predecessor')
    require(PRIOR.resolve(strict=True) == PRIOR and OLD.resolve(strict=True) == OLD,'aliased split evidence')
    saved = lfp.read(OLD,REV1350)
    require(saved['component_replay_accepted'] is True and saved['result_sha256'] == RESULT1350
            and saved['mathematical_prefix_after'] == saved['mathematical_sources_after'] == 1691
            and saved['registered_units_after'] == 1811 and saved['deferred_orders'] == []
            and saved['contiguous_through'] == 1350 and saved['checked_history_heads'] == sorted(p.d.PENDING_HEADS)
            and saved['observer_sha256'] == p.OBSERVER_SHA and saved['commands'] == 114
            and all(saved[k] == v for k,v in p.changes().items()),'wrong previous component')
    require(encoded(saved) == encoded(previous.review()),'different reproduced split review')
    result = lfp.read(PRIOR/'knot-result.json',RESULT1350)
    boot = p.d.read(PRIOR/decoder.ext.BOOT,saved['bootstrap_sha256'])
    log = Path(result['commands'][-1]['attempt'])/'command.log'
    require(lfp.sha(log) == saved['runtime_log_sha256'] and len(result['baseline_units']) == 428
            and len(result['loaded_units']) == 1383 and result['loaded_units'][-2:] == scan.s.PREVIOUS,
            'different split log or registry')
    return result,boot,log,saved


def schedule(prior,runs):
    commands = prior['commands']
    require([x['label'] for x in commands[-5:]] ==
            ['compile_'+u for u in scan.s.PREVIOUS]+['link','ocamlobjinfo','ocamlrun'],
            'unexpected predecessor command templates')
    def move(args):
        return [x.replace(str(PRIOR),str(BUILD)) for x in args]
    def fixed(i):
        job = commands[i]
        return job['label'],move(job['command']),set(move(job['outputs']))
    groups = []
    for stage,(units,opens),count in zip(STAGES,runs,(6,8,3,3),strict=True):
        s = stage.s
        require(units == [*opens,s.AUDITOR,s.TERMINAL],'wrong segment order')
        start = len(groups)
        for name in units:
            args = move(commands[-4 if name == s.TERMINAL else -5]['command'][:-4])
            if name in opens:
                index = args.index('-pp')
                args[index:index] = [x for module in opens[name] for x in ('-open',module)]
            if name not in opens or len(groups) == start or args != groups[-1][0] or len(groups[-1][1]) == 16:
                groups.append((args,[]))
            groups[-1][1].append(name)
        require(len(groups)-start == count,'wrong compile groups')
    jobs = [fixed(0)]
    for args,names in groups:
        label = 'compile_'+names[0]
        args = args+['-c']+[n.lower()+'.ml' for n in names]
        if len(names) == 1:
            args.extend(['-o',names[0].lower()+'.cmo'])
        else:
            label += '_through_'+names[-1]
        jobs.append((label,args,{str(BUILD/(u.lower()+ext)) for ext in ('.cmi','.cmo') for u in names}))
    jobs.extend(map(fixed,(-3,-2,-1)))
    require(len(jobs) == 24,'wrong successor schedule')
    return jobs


def inventory(decoder,lfp,prior,old_log,saved,plan,files,pins):
    expected = {}
    def put(key,pin):
        require(expected.setdefault(str(key),pin) == pin,'conflicting input '+str(key))
    for name,pin in prior['inputs'].items():
        path = Path(name)
        if path.parent != PRIOR:
            put(path,pin)
        elif path.suffix == '.ml' and path.name != decoder.ext.BOOT:
            put(BUILD/path.name,pin)
    for i,u in enumerate(prior['loaded_units']):
        for ext in ('.cmi','.cmo'):
            src = PRIOR/(u.lower()+ext)
            pin = prior['inputs'][str(src)]
            put(BUILD/src.name,pin)
            if i >= 1158:  # The split replay compiled 225 units after history.
                put(src,pin)
    for part in plan['segments']:
        for name,pin in part['inputs'].items():
            put(name,pin)
    put(byte.s.pin_path(scan),byte.s.UPSTREAM)
    for leaf,pin in p.d.CHECKERS.items():
        put(CLOUD/leaf,pin)
    for path,pin in pins.items():
        put(path,pin)
    for control,pin in previous.PINS.items():
        require(prior['inputs'].get(str(control)) == pin, 'changed split control')
    put(previous.DRIVER,previous.checker_pins(history)[1])
    require(expected.get(str(CLOUD/'hol_parallel_hashes.py')) == lfp.DRIVERS['hol_parallel_hashes.py'],
            'wrong total runtime policy')
    put(PRIOR/'knot-result.json',RESULT1350)
    put(PRIOR/'knot-audit.json',prior['audit_sha256'])
    put(old_log,saved['runtime_log_sha256'])
    put(OLD,REV1350)
    put(FOLDER/'checked-replay.json',saved['review_sha256'])
    receipts = ['driver-start.json','driver-exit.json','launch-tool-return.json','driver.log']
    if (FOLDER/'terminal-tool-return.json').exists():
        receipts.append('terminal-tool-return.json')
    for leaf in receipts:
        path = FOLDER/leaf
        require(path.resolve(strict=True) == path,'aliased split receipt')
        put(path,lfp.sha(path))
    for name,data in files.items():
        put(BUILD/name,digest(data))
    arith = p.ARITH_BASE.lower()+'.ml'
    require(expected.get(str(CLOUD/arith)) == expected.get(str(BUILD/arith)) == p.BASE_ARITH_PIN
            and expected[str(BUILD/p.ARITHMETIC.name)] == p.ARITH_PIN,'wrong arithmetic inheritance')
    rows = p.d.archive()
    for i,pin in p.STAGED.items():
        row = rows[i-1]
        path = p.d.catalog.base.local(row['host_source'])
        require(expected[str(path)] == row['host_source_sha256']
                and expected[str(BUILD/path.name)] == pin,'missing original or staged proof')
    require(expected[str(BUILD/(byte.s.ARITH.lower()+'.ml'))] == byte.s.ARITH_PIN,'wrong new arithmetic')
    for i,pin in byte.s.STAGED.items():
        row = rows[i-1]
        path = p.d.catalog.base.local(row['host_source'])
        require(expected[str(path)] == row['host_source_sha256']
                and expected[str(BUILD/path.name)] == pin,'missing hoist source or staging')
    for i,pin in ((1393,committed.s.STAGED[True]),(1394,committed.s.PUBLIC_STAGED)):
        row = rows[i-1]
        path = p.d.catalog.base.local(row['host_source'])
        require(expected[str(path)] == row['host_source_sha256']
                and expected[str(BUILD/path.name)] == pin,'wrong commitment provenance')
    for row in rows[final.s.FIRST-1:]:
        path = p.d.catalog.base.local(row['host_source'])
        require(expected[str(path)] == expected[str(BUILD/path.name)] == row['host_source_sha256'],
                'wrong original or staged target')
    return expected


def lineage(decoder,irun,lfp):
    earlier,args = previous.lineage(history,decoder,irun,lfp)
    return (dict(earlier,knot1350_result_sha256=RESULT1350,knot1350_review_sha256=REV1350),
            args+['--through1350',str(PRIOR),RESULT1350])


def check_summary(checked,origins,stats,audit):
    """Bind the checked totals to all four projections of the independently rebuilt plan."""
    require(set(audit) == {'full_port_complete','proof_acceptance','segments'}
            and audit['full_port_complete'] is audit['proof_acceptance'] is False
            and type(audit['segments']) is list and len(audit['segments']) == 4,
            'missing or unreviewed segment')
    types,renames = {},[]
    for i,(stage,report) in enumerate(zip(STAGES,audit['segments'],strict=True)):
        _,_,units,exports,declarations,witnesses = WINDOWS[i]
        delta = report['registrations']
        added = delta['new_types']
        require(set(report) == RECORDS|EXTRA[i]
                and report['proof_acceptance'] is report['full_port_complete'] is False
                and len(report['exports']) == exports and len(report['declarations']) == declarations
                and len(report['witnesses']) == witnesses and type(report['renamings']) is list
                and report['abbreviations']['snapshots'] == units+1
                and (delta['new_constants'],delta['new_definitions'],len(added)) == DELTAS[i]
                and not types.keys() & added.keys(),'wrong '+PHASES[i]+' audit or registration counts')
        remaining = added.keys()-stage.s.TYPES.keys()
        require(stage.s.TYPES.keys() <= added.keys() and all(type(v) is int and v == stage.s.TYPES.get(k,0)
                for k,v in added.items()) and all(stage is scan and re.fullmatch(r'(list|prod)_[0-9]+',k)
                for k in remaining),'unexpected types')
        types.update(added)
        renames.append(len(report['renamings']))
    bridge,last = audit['segments'][2:]
    require(bridge['diagnostic_normalization'] is True and len(bridge['auxiliary_witnesses']) == 13
            and bridge['registered_body_sha256'] == bridge['registrations']['registered_body_sha256']
            == last['inherited_body_sha256'] == committed.s.BODY_SHA
            and last['callback_projections'] == final.s.PROJECTIONS,'missing relation or callbacks')
    hashes = {k:checked[k] for k in ('result_sha256','audit_sha256','runtime_log_sha256')}
    core = dict(**coverage(stats),**origins,**hashes,registered_units=1887,new_types=types,
                new_constants=556,new_definitions=524,renamings=sum(renames),segment_renamings=renames,
                audit_reproduced=True)
    require(all(map(history.valid,hashes.values())) and encoded(checked) == encoded(core),
            'different checked tail summary')


def verify_evidence(decoder,lfp,monitor,prior,files,runs,jobs,expected,stats,origins,args):
    checked = lfp.read(HERE/'checked-replay.json')
    require(history.valid(checked['result_sha256']) and history.valid(checked['audit_sha256']),
            'missing verification hashes')
    result = lfp.read(BUILD/'knot-result.json',checked['result_sha256'])
    audit = lfp.read(BUILD/'knot-audit.json',checked['audit_sha256'])
    require(digest(encoded(audit)) == checked['audit_sha256']
            and digest(encoded(result)) == checked['result_sha256'],'noncanonical audit or result')
    check_summary(checked,origins,stats,audit)
    units = [u for group,_ in runs for u in group]
    lfp.flags(checked,result,audit)
    lfp.exit_status(monitor,[monitor.DRIVER,'--build',str(BUILD),*args,'--review-sha256',
                             REV1350,'--last','1417'],checked['result_sha256'])
    require(result['status'] == 'knot_mathematical_replay_passed_pending_review'
            and 'exception' not in result and result['audit_sha256'] == checked['audit_sha256']
            and result['stage3_review_sha256'] == prior['stage3_review_sha256']
            and result['baseline_units'] == prior['baseline_units']
            and result['loaded_units'] == prior['loaded_units']+units
            and all(result[k] == v for k,v in dict(origins,first=FIRST,last=LAST).items()),
            'different tail replay')
    for name,data in files.items():
        require(p.d.read(BUILD/name,digest(data)) == data,'different staged bytes')
    inputs = expected.copy()
    for wanted,entry in zip(jobs,result['commands'],strict=True):
        require((entry['label'],entry['command'],set(entry['outputs'])) == wanted
                and entry['runner_sha256'] == decoder.PARALLEL_SHA
                and not inputs.keys() & entry['outputs'].keys(),'wrong command '+wanted[0])
        inputs.update(entry['outputs'])
    require(result['inputs'] == inputs,'different input/output map')
    for path in BUILD.iterdir():
        if path.suffix in ('.ml','.cmi','.cmo','.cma','.so'):
            require(str(path) in inputs and path.resolve(strict=True) == path,'unlisted staged file')
    log = previous.receipts(lfp,BUILD,result,checked,len(jobs))
    return checked,result,audit,log


def segment_review(index,nested,old,new,plan,report,records,info):
    """Replay the standalone term validators on the actual adjacent pair of kernel states."""
    stage = STAGES[index]
    parent = p if stage is scan else stage.previous
    meta = dict(new_types=report['registrations']['new_types'],exports=info['exports'],
                declarations=info['declarations'],renamings=len(report['renamings']))
    extra = ()
    if stage is byte:
        extra = (p.d.read(byte.s.pin_path(scan),byte.s.UPSTREAM),)
    if stage is committed:
        meta.update(registered_body_sha256=committed.s.BODY_SHA)
    detail = stage.math.mathematical_review(parent,stage.s,nested,old,new,plan,report,meta,records,*extra)
    proofs = report.get('auxiliary_witnesses',report['witnesses'])
    require(not records and detail['checked_types'] == meta['new_types']
            and detail['checked_history_heads'] == sorted(p.d.PENDING_HEADS)
            and detail['checked_union_heads'] == list(p.d.UNION)
            and detail['checked_history_dependencies'] == p.h.history.OWNERS
            and detail['generated_type_renamings'] == [e['name'] for e in report['renamings']]
            and detail['auxiliary_witness_sha256'] == {k:digest(bytes.fromhex(v)) for k,v in proofs.items()}
            and set(report['witnesses']) == set(plan['expected_type_witnesses'])
            and info['plan_sha256'] == digest(encoded(plan)), 'different reviewed segment')
    for group in ('exports','declarations'):
        changes = [r['name'] for r in report[group] if r['actual']['hex'] != r['expected']['hex']]
        require(detail['binder_changes'][group] == changes and detail['alpha_renamed_'+group] == len(changes),
                'incorrect binder change record')
    if stage is byte:
        require(detail['prelude']['lines_equation_bytes'] == 5630365
                and detail['prelude']['lines_equation_sha256'] == byte.math.LINES_SHA,
                'wrong prelude equation')
    elif stage is committed:
        require(detail['registered_witnesses'] == committed.s.EXPANDED
                and report['renamings'][-1]['name'] == committed.s.NAMES[0]
                and len(report['renamings'][-1]['mapping']) == 1,'wrong normalized relation')
    return dict(**info,**detail,abbreviations=report['abbreviations'],
                new_constants=DELTAS[index][0],new_basic_definitions=DELTAS[index][1],
                new_type_operators=DELTAS[index][2],audit_sha256=digest(encoded(report)),
                standalone_validator_sha256=digest(Path(stage.__file__).read_bytes()))


def snapshot(lines,phase,size,stamps):
    state = history.read_state(lines,phase,size)
    h = sha256()
    for line in lines:
        h.update(line.encode())
        h.update(b'\n')
    stamps[phase] = h.hexdigest()
    return state


def transitions(old,new,earlier,runs,plan,audit,stats,nested):
    """Consume the entire stream once. Each checked final state becomes the next initial state."""
    stamps,details = {},[]
    stream = final.protocol(new)
    lines,names = scan.boundary(final.protocol(old),stream)
    packet = (committed.s.PACKET.encode().hex(),b't4:prod[t3:num[]t4:prod[t17:source_pub_result[]t4:bool[]]]'.hex())
    extended = sorted([*names,packet])
    require(digest(encoded(extended)) == final.ABBREVIATION_SHA,'changed abbreviation expansions')
    before = snapshot(lines,'SPLIT',scan.s.BASE,stamps)
    del lines
    seen = list(earlier)
    sections = zip(PHASES,STAGES,runs,plan['segments'],audit['segments'],stats,strict=True)
    for i,(phase,stage,(units,_),part,report,info) in enumerate(sections):
        require(len(seen) == (1811,1826,1858,1872)[i] and seen[-2:] == stage.s.PREVIOUS
                and (i == 0 or STAGES[i-1].s.AFTER == stage.s.BASE),'changed inherited registry or state size')
        records = stage.observer_rows(stream,names,seen,units)
        if stage is committed:
            names = extended
        following = PHASES[i+1]+'_BEGIN' if i+1 < len(PHASES) else None
        lines = []
        for row in stream:
            if row == following:
                break
            require(row.startswith('CLOUD_STAGE2_STATE_') and row.split('\t',2)[1] == phase,
                    'unexpected event after '+phase)
            lines.append(row)
        else:
            require(following is None,'missing '+str(following))
        after = snapshot(lines,phase,stage.s.AFTER,stamps)
        del lines
        detail = segment_review(i,nested,before,after,part,report,records,info)
        detail.update(registered_units_before=len(seen),registered_units_after=len(seen)+len(units),
                      mathematical_sources_before=1691+info['first']-FIRST,
                      mathematical_sources_after=1692+info['last']-FIRST)
        details.append(detail)
        seen.extend(units)
        before = after
    require(len(details) == 4 and len(seen) == len(set(seen)) == 1887
            and len(stamps) == 5 and next(stream,None) is None,'incomplete final registry')
    return details,stamps


def receipts(lfp):
    names = ['driver-start.json','driver-exit.json','launch-tool-return.json','driver.log','checked-replay.json']
    if (HERE/'terminal-tool-return.json').exists():
        names.append('terminal-tool-return.json')
    require(all((HERE/n).resolve(strict=True) == HERE/n for n in names),'aliased joined receipt')
    return {n:lfp.sha(HERE/n) for n in names}


def review():
    require(all(map(history.valid,(RESULT1350,REV1350))),'row 1350 still unverified')
    require(HERE == CLOUD/'evidence'/BUILD.name and BUILD.resolve(strict=True) == BUILD,'wrong evidence location')
    monitor,pins,terms,nested = checker_pins()
    decoder = history.prior_checker()
    irun = decoder.prior_checker().base
    lfp = irun.prior_checker()
    prior,boot,old_log,saved = predecessor(decoder,lfp)
    earlier = prior['baseline_units']+prior['loaded_units']
    plan,files,runs,block,stats = recipe(earlier,terms,live=True)
    files[decoder.ext.BOOT] = boot+block
    jobs = schedule(prior,runs)
    expected = inventory(decoder,lfp,prior,old_log,saved,plan,files,pins)
    signed = receipts(lfp)
    checked,result,audit,log = verify_evidence(decoder,lfp,monitor,prior,files,runs,jobs,expected,stats,
                                              *lineage(decoder,irun,lfp))
    with old_log.open('rb') as old, log.open('rb') as new:
        require(p.d.prefix_digest(old) == p.d.prefix_digest(new),'changed HOL prefix')
        details,stamps = transitions(old,new,earlier,runs,plan,audit,stats,nested)
    require(receipts(lfp) == signed and lfp.sha(log) == checked['runtime_log_sha256']
            and lfp.sha(OLD) == REV1350 and lfp.sha(PRIOR/'knot-result.json') == RESULT1350
            and lfp.sha(BUILD/decoder.ext.BOOT) == digest(boot+block)
            and lfp.sha(BUILD/'knot-plan.json') == PLAN_SHA
            and lfp.sha(old_log) == saved['runtime_log_sha256']
            and lfp.sha(BUILD/'knot-result.json') == checked['result_sha256']
            and lfp.sha(BUILD/'knot-audit.json') == checked['audit_sha256'],'receipt changed during review')
    return dict(first=FIRST,last=LAST,commands=len(jobs),previous_review_sha256=REV1350,
                component_replay_accepted=True,segments=details,
                catalog_sha256=final.s.CATALOG_SHA,scheduled_orders_sha256=final.s.SCHEDULE_SHA,
                original_exports_sha256=final.s.EXPORTS_SHA,original_declarations_sha256=final.s.DECLARATIONS_SHA,
                checked_catalog_rows=LAST,closed_target_modules=13,mathematical_prefix_before=1691,
                mathematical_prefix_after=1758,mathematical_sources_before=1691,mathematical_sources_after=1758,
                mathematical_sources_added=checked['sources'],contiguous_through=LAST,deferred_orders=[],
                generated_bindings=6,renamed_quotations=5,source_changes=4,statements_changed=0,
                closed_exports=checked['exports'],declarations=checked['declarations'],new_type_operators=16,
                type_witnesses=26,inductive_relations=[committed.s.HEAD],relation_witnesses=7,
                registered_body_sha256=committed.s.BODY_SHA,callback_projections=final.s.PROJECTIONS,
                registered_units_before=len(earlier),registered_units_after=checked['registered_units'],
                new_constants=checked['new_constants'],new_basic_definitions=checked['new_definitions'],
                abbreviations=details[-1]['abbreviations'],preserved_axioms=3,preserved_rewrites=34,
                snapshots=dict(SPLIT=scan.s.BASE,**{k:s.s.AFTER for k,s in zip(PHASES,STAGES,strict=True)}),
                snapshot_sha256=stamps,command_inputs=len(result['inputs']),receipts_sha256=signed,
                review_sha256=signed['checked-replay.json'],result_sha256=checked['result_sha256'],
                reviewer_sha256=lfp.sha(HERE/'review.py'),prior_reviewer_sha256=lfp.sha(FOLDER/'review.py'),
                runtime_log_sha256=checked['runtime_log_sha256'],audit_sha256=checked['audit_sha256'],
                plan_sha256=checked['plan_sha256'],bootstrap_sha256=digest(boot+block),
                full_port_complete=False,proof_acceptance=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--offline',action='store_true')
    parser.add_argument('--last',type=int,choices=[LAST],default=LAST)
    parser.add_argument('--version',type=int,choices=[1],default=1)
    print(json.dumps(fixture() if parser.parse_args().offline else review(),indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
