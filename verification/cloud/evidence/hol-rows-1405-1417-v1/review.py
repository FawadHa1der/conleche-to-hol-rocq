#!/usr/bin/env python3
"""Authenticate the 13 original promise-knot targets and all inherited components.

--offline reads the frozen sources and controls only. The live check
requires all earlier component reviews and the new --check summary. It
never launches a prover, edits proof inputs or grants end-to-end credit.
"""
import argparse
from collections import deque
import importlib.util
import json
from pathlib import Path
import re
import sys
from hashlib import sha256

sys.dont_write_bytecode = True
sys.setrecursionlimit(10000)
HERE = Path(__file__).resolve().parent
CLOUD = (HERE.parents[1] if HERE.parent.name == 'evidence'
         else Path('/workspace/conleche-to-hol-rocq/verification/cloud'))
PRIOR = Path('/workspace/.proof-native/hol-rows-1393-1404-v3')
BUILD = PRIOR.with_name('hol-rows-1405-1417-v1')
FOLDER = CLOUD/'evidence'/PRIOR.name
OLD = FOLDER/'component-review.json'

RESULT1404 = None
REV1404 = None
SOURCE_PIN = '65cb0684cae0a01675f8cf3bd559fb056152932052f97c55dc78b4a5260f7834'
TERM_PIN = '07b0a9e02d599fc1525b10fe7f17dc7cbfc4ac023c4072087083efcee63da265'
PREVIOUS_TEMPLATE = '9cbb7040f674c11b16e3627efdcadc8fb89f049939e956a542a6d8734eaedeb3'
DRIVER_TEMPLATE = '85a76e4369abbf3452fa0290f5bb049cc817e3f1776f6e2a7b593f3fcf4ca18a'
DRIVER = CLOUD/'hol_knot_final_schedule.py'
MONITOR = CLOUD/'hol_final_schedule_exit.py'


def load(label,path,raw):
    module = importlib.util.module_from_spec(importlib.util.spec_from_file_location(label,path))
    exec(compile(raw,str(path),'exec'),vars(module))
    return module


def prior_checker():
    """Allow only the two expected prior-review pins to change."""
    path = FOLDER/'review.py'
    raw = path.read_bytes()
    missing = re.sub(rb"^(RESULT1392|REV1392) = '[0-9a-f]{64}'$",rb'\1 = None',raw,flags=re.M)
    if path.resolve(strict=True) != path or sha256(missing).hexdigest() != PREVIOUS_TEMPLATE:
        raise ValueError('changed commitment reviewer')
    previous = load('_commitment_review',path,raw)
    history = previous.history
    history.require(previous.HERE == FOLDER and previous.BUILD == PRIOR
                    and history.template(path,1392,PREVIOUS_TEMPLATE) ==
                    (raw,[previous.RESULT1392,previous.REV1392]),'wrong commitment pins')
    return previous,history


previous,history = prior_checker()
p = previous.p
require,digest,encoded = p.require,p.digest,p.encoded
s = load('_final_sources',HERE/'final_review.py',p.d.read(HERE/'final_review.py',SOURCE_PIN))
math = load('_final_math',HERE/'final_terms.py',p.d.read(HERE/'final_terms.py',TERM_PIN))
PINS = {
    MONITOR:'00cae4593ffe66bc149fa50fa71b5f3a8adfa9f70189cfb041e9cf86a4acc960',
    CLOUD/'hol_knot_final_segment.py':'56697df3d7c9288685f6eebc1a379ef334cc2ac8536bdbec0dd684a70f31ee42',
    CLOUD/'hol_knot_final.py':'bdadcbee410faa939327e81c3a6cd3b8deeb44a8050ac570857ba21fad2ea9a9',
}


def checker_pins():
    raw,pair = history.template(DRIVER,1404,DRIVER_TEMPLATE)
    require(pair == [RESULT1404,REV1404],'different driver pins')
    data = {k.name:p.d.read(k,v) for k,v in PINS.items()}
    monitor = load('_final_monitor',MONITOR,data[MONITOR.name])
    require(monitor.MONITOR == 'verification/cloud/'+MONITOR.name
            and monitor.DRIVER == 'verification/cloud/'+DRIVER.name,'different monitor')
    p.d.read(CLOUD/'driver_exit.py',monitor.BASE_HASH)
    _,_,terms,nested = previous.checker_pins()
    data['hol_knot_scan_terms.py'] = terms['hol_knot_scan_terms.py']
    return monitor,digest(raw),data,nested


def predecessor(decoder,lfp):
    pairs = ((decoder,715),(history,1001),(previous.previous.previous.previous,1128),
             (previous.previous.previous,1350),(previous.previous,1363),(previous,1392))
    require(all(history.valid(getattr(mod,key+str(last))) for mod,last in pairs for key in ('RESULT','REV')),
            'unverified predecessor')
    require(PRIOR.resolve(strict=True) == PRIOR and OLD.resolve(strict=True) == OLD,'aliased commitment evidence')
    saved = lfp.read(OLD,REV1404)
    require(saved['component_replay_accepted'] is True and saved['result_sha256'] == RESULT1404
            and saved['mathematical_prefix_after'] == saved['mathematical_sources_after'] == 1745
            and saved['registered_units_after'] == 1872 and saved['deferred_orders'] == []
            and saved['contiguous_through'] == 1404 and saved['checked_history_heads'] == sorted(p.d.PENDING_HEADS)
            and saved['observer_sha256'] == previous.s.OBSERVER_SHA[True] and saved['commands'] == 7
            and saved['registered_witnesses'] == previous.s.EXPANDED
            and saved['abbreviations']['final_names'] == s.ABBREVIATIONS
            and all(saved[k] == v for k,v in previous.s.summary().items()),'wrong previous component')
    require(encoded(saved) == encoded(previous.review()),'different reproduced commitment review')
    result = lfp.read(PRIOR/'knot-result.json',RESULT1404)
    boot = p.d.read(PRIOR/decoder.ext.BOOT,saved['bootstrap_sha256'])
    log = Path(result['commands'][-1]['attempt'])/'command.log'
    require(lfp.sha(log) == saved['runtime_log_sha256'] and len(result['baseline_units']) == 428
            and len(result['loaded_units']) == 1444 and result['loaded_units'][-2:] == s.PREVIOUS,
            'different committed log or registry')
    return result,boot,log,saved


def schedule(prior,units,opens):
    commands = prior['commands']
    require([x['label'] for x in commands[-5:]] ==
            ['compile_'+u for u in s.PREVIOUS]+['link','ocamlobjinfo','ocamlrun'],
            'unexpected predecessor command templates')
    def move(args):
        return [x.replace(str(PRIOR),str(BUILD)) for x in args]
    def fixed(i):
        job = commands[i]
        return job['label'],move(job['command']),set(move(job['outputs']))
    require(units == list(opens)+[s.AUDITOR,s.TERMINAL] and units[0] == s.FIRST_UNIT,
            'wrong first source, observer or source order')
    groups = []
    for name in units:
        args = move(commands[-4 if name == s.TERMINAL else -5]['command'][:-4])
        if name in opens:
            index = args.index('-pp')
            args[index:index] = [x for module in opens[name] for x in ('-open',module)]
        if name not in opens or not groups or args != groups[-1][0] or len(groups[-1][1]) == 16:
            groups.append((args,[]))
        groups[-1][1].append(name)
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
    require(len(jobs) == 7,'wrong successor schedule')
    return jobs


def inventory(decoder,lfp,prior,old_log,saved,plan,files,driver_hash):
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
            if i >= 1430:  # The commitment segment added 14 units.
                put(src,pin)
    for name,pin in plan['inputs'].items():
        put(name,pin)
    for leaf,pin in p.d.CHECKERS.items():
        put(CLOUD/leaf,pin)
    for path,pin in PINS.items():
        put(path,pin)
    for path,pin in previous.PINS.items():
        require(prior['inputs'].get(str(path)) == pin,'changed commitment control')
    put(previous.previous.s.pin_path(previous.previous.previous),previous.previous.s.UPSTREAM)
    put(previous.DRIVER,previous.checker_pins()[1])
    put(DRIVER,driver_hash)
    put(PRIOR/'knot-result.json',RESULT1404)
    put(PRIOR/'knot-audit.json',prior['audit_sha256'])
    put(old_log,saved['runtime_log_sha256'])
    put(OLD,REV1404)
    put(FOLDER/'checked-replay.json',saved['review_sha256'])
    receipts = ['driver-start.json','driver-exit.json','launch-tool-return.json','driver.log']
    if (FOLDER/'terminal-tool-return.json').exists():
        receipts.append('terminal-tool-return.json')
    for leaf in receipts:
        path = FOLDER/leaf
        require(path.resolve(strict=True) == path,'aliased commitment receipt')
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
    require(expected[str(BUILD/(previous.previous.s.ARITH.lower()+'.ml'))] == previous.previous.s.ARITH_PIN,'wrong new arithmetic')
    for i,pin in previous.previous.s.STAGED.items():
        row = rows[i-1]
        path = p.d.catalog.base.local(row['host_source'])
        require(expected[str(path)] == row['host_source_sha256']
                and expected[str(BUILD/path.name)] == pin,'missing hoist source or staging')
    for i,pin in ((1393,previous.s.STAGED[True]),(1394,previous.s.PUBLIC_STAGED)):
        row = rows[i-1]
        path = p.d.catalog.base.local(row['host_source'])
        require(expected[str(path)] == row['host_source_sha256']
                and expected[str(BUILD/path.name)] == pin,'wrong commitment provenance')
    for row in rows[s.FIRST-1:]:
        path = p.d.catalog.base.local(row['host_source'])
        require(expected[str(path)] == expected[str(BUILD/path.name)] == row['host_source_sha256'],
                'wrong original or staged target')
    return expected


def lineage(decoder,irun,lfp):
    earlier,args = previous.lineage(decoder,irun,lfp)
    return (dict(earlier,knot1404_result_sha256=RESULT1404,knot1404_review_sha256=REV1404),
            args+['--through1404',str(PRIOR),RESULT1404])


def check_summary(checked,origins):
    core = dict(first=s.FIRST,last=s.LAST,sources=13,commands=7,registered_units=1887,exports=77,
                declarations=67,new_types=s.TYPES,new_constants=71,new_definitions=69,
                type_witnesses=2,audit_reproduced=True,plan_sha256=s.PLAN_SHA,**s.summary(),
                proof_acceptance=False,full_port_complete=False,**origins)
    extra = {'result_sha256','audit_sha256','runtime_log_sha256'}
    require(set(checked) == set(core)|extra|{'renamings'} and all(
            encoded(checked[k]) == encoded(v) for k,v in core.items())
            and all(type(checked[k]) is str and re.fullmatch('[0-9a-f]{64}',checked[k]) for k in extra)
            and type(checked['renamings']) is int and checked['renamings'] >= 0,'wrong target summary')


def verify_evidence(decoder,lfp,monitor,prior,files,units,jobs,expected,origins,args):
    checked = lfp.read(HERE/'checked-replay.json')
    check_summary(checked,origins)
    result = lfp.read(BUILD/'knot-result.json',checked['result_sha256'])
    audit = lfp.read(BUILD/'knot-audit.json',checked['audit_sha256'])
    lfp.flags(checked,result,audit)
    lfp.exit_status(monitor,[monitor.DRIVER,'--build',str(BUILD),*args,'--review-sha256',
                             REV1404,'--last','1417'],checked['result_sha256'])
    require(result['status'] == 'knot_mathematical_replay_passed_pending_review'
            and 'exception' not in result and result['audit_sha256'] == checked['audit_sha256']
            and result['stage3_review_sha256'] == prior['stage3_review_sha256']
            and result['baseline_units'] == prior['baseline_units']
            and result['loaded_units'] == prior['loaded_units']+units
            and all(result[k] == v for k,v in dict(origins,first=s.FIRST,last=s.LAST).items())
            and set(audit) == {'exports','declarations','renamings','witnesses','registrations',
                    'abbreviations','full_port_complete','proof_acceptance','callback_projections',
                    'datatype_constants','inherited_body_sha256'}
            and audit['inherited_body_sha256'] == previous.s.BODY_SHA
            and audit['callback_projections'] == s.PROJECTIONS,'different target replay')
    for name,data in files.items():
        require(p.d.read(BUILD/name,digest(data)) == data,'different staged bytes')
    for wanted,entry in zip(jobs,result['commands'],strict=True):
        require((entry['label'],entry['command'],set(entry['outputs'])) == wanted
                and entry['runner_sha256'] == decoder.PARALLEL_SHA
                and not expected.keys() & entry['outputs'].keys(),'wrong command '+wanted[0])
        expected.update(entry['outputs'])
    require(result['inputs'] == expected,'different input/output map')
    for path in BUILD.iterdir():
        if path.suffix in ('.ml','.cmi','.cmo','.cma','.so'):
            require(str(path) in expected and path.resolve(strict=True) == path,'unlisted staged file')
    log = lfp.receipts(BUILD,result,checked,len(jobs))
    return checked,result,audit,log


ABBREVIATION_SHA = 'c2a2d8f53b113e4a5fce883ca1a5bc5996ca8a6ef8372bfa851974ef8c8eac31'


def protocol(stream):
    phases = ('NAT','LFP','IRUN','DECODER','HISTORY','SPLIT','SCAN','BYTES','COMMITTED','FINAL')
    tail = {a:b+'_BEGIN' for a,b in zip(phases,phases[1:])}
    active = None
    for raw in stream:
        text = raw.decode()
        require(text.endswith('\n') and text.splitlines() == [text[:-1]] and not any(
                x in text for x in ('\0','\r','Fatal error:','Exception:','Error in included file')),
                'failed or partial raw replay')
        line = text[:-1]
        if line.startswith('CLOUD_STAGE2_STATE_'):
            parts = line.split('\t',2)
            require(len(parts) == 3 and (not active or parts[1] == active),'changed snapshot phase')
            if parts[1] in phases:
                active = parts[1]
        elif active:
            require(tail.get(active) == line,'unexpected terminal transition')
            active = None
        if line.startswith((*p.d.PREFIXES,'HISTORY_','SPLIT_','SCAN_','BYTES_','HBYTES_','COMMITTED_','FINAL_')):
            yield line


def boundary(old,new):
    lines,names,phases = [],[],[]
    for row in old:
        require(not row.startswith('FINAL_') and next(new,None) == row,'changed commitment observation')
        if row in ('LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN','HISTORY_BEGIN','SPLIT_BEGIN','SCAN_BEGIN','BYTES_BEGIN','COMMITTED_BEGIN'):
            phases.append(row)
        if row.startswith('HABS_ROW\t' + previous.s.TERMINAL + '\t'):
            _,_,index,key,value = row.split('\t')
            require(index == str(len(names)),'incorrect abbreviation sequence')
            names.append((key,value))
        if row.startswith('CLOUD_STAGE2_STATE_') and row.split('\t',2)[1] == 'COMMITTED':
            lines.append(row)
        else:
            require(not lines,'trailing commitment evidence')
    require(lines and phases == ['LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN','HISTORY_BEGIN','SPLIT_BEGIN','SCAN_BEGIN','BYTES_BEGIN','COMMITTED_BEGIN']
            and [k for k,_ in names] == [n.encode().hex() for n in s.ABBREVIATIONS]
            and digest(encoded(names)) == ABBREVIATION_SHA
            and next(new,None) == 'FINAL_BEGIN','wrong target boundary')
    return lines,names


def observer_rows(stream,names,earlier,units):
    def take(*fields):
        require(next(stream,None) == '\t'.join(map(str,fields)),'different '+str(fields[:2]))
    def abbreviation(label):
        for i,(key,raw) in enumerate(names):
            take('HABS_ROW',label,i,key,raw)
        take('HABS_END',label,len(names))
    abbreviation('BEFORE')
    records,seen = deque(),list(earlier)
    for unit in units:
        take('FINAL_LOADING',unit)
        if unit == s.AUDITOR:
            for line in stream:
                if line == 'FINAL_COMPLETE':
                    break
                fields = line.split('\t')
                require(fields[0] in ('FINAL_EXPORT','FINAL_DECLARATION','FINAL_REPARSE','FINAL_HEAD',
                                      'FINAL_WITNESS'),'unknown final observer record')
                records.append(fields)
            else:
                raise ValueError('missing observer completion')
        elif unit == s.TERMINAL:
            take('FINAL_END')
        abbreviation(unit)
        seen.append(unit)
        take('FINAL_UNITS',unit,*sorted(seen))
    return records


def raw_review(old_log,log,earlier,units):
    with old_log.open('rb') as old,log.open('rb') as new:
        require(p.d.prefix_digest(old) == p.d.prefix_digest(new),'changed HOL prefix')
        stream = protocol(new)
        lines,names = boundary(protocol(old),stream)
        before = history.read_state(lines,'COMMITTED',s.BASE)
        del lines
        records = observer_rows(stream,names,earlier,units)
        after = history.read_state(list(stream),'FINAL',s.AFTER)
    return before,after,records


def review():
    require(all(type(pin) is str and re.fullmatch('[0-9a-f]{64}',pin) for pin in (RESULT1404,REV1404)),
            'row 1404 still unverified')
    require(HERE == CLOUD/'evidence'/BUILD.name and BUILD.resolve(strict=True) == BUILD,'wrong evidence location')
    monitor,driver_hash,term_bytes,nested = checker_pins()
    decoder = history.prior_checker()
    irun = decoder.prior_checker().base
    lfp = irun.prior_checker()
    prior,boot,old_log,saved = predecessor(decoder,lfp)
    earlier = prior['baseline_units']+prior['loaded_units']
    plan,files,units,opens,block = s.recipe(previous,earlier,term_bytes,live=True)
    files[decoder.ext.BOOT] = boot+block
    jobs = schedule(prior,units,opens)
    expected = inventory(decoder,lfp,prior,old_log,saved,plan,files,driver_hash)
    checked,result,audit,log = verify_evidence(decoder,lfp,monitor,prior,files,units,jobs,expected,
                                              *lineage(decoder,irun,lfp))
    states = raw_review(old_log,log,earlier,units)
    before,after,records = states
    detail = math.mathematical_review(previous,s,nested,before,after,plan,audit,checked,records)
    return dict(first=s.FIRST,last=s.LAST,commands=len(jobs),previous_review_sha256=REV1404,
                component_replay_accepted=True,
                catalog_sha256=s.CATALOG_SHA,scheduled_orders_sha256=s.SCHEDULE_SHA,
                original_exports_sha256=s.EXPORTS_SHA,original_declarations_sha256=s.DECLARATIONS_SHA,
                checked_catalog_rows=1417,closed_target_modules=13,mathematical_prefix_before=1745,mathematical_prefix_after=1758,
                mathematical_sources_before=1745,mathematical_sources_after=1758,
                mathematical_sources_added=checked['sources'],**s.summary(),
                closed_exports=checked['exports'],declarations=checked['declarations'],new_type_operators=1,
                type_witnesses=2,
                registered_units_before=len(earlier),registered_units_after=checked['registered_units'],
                new_constants=checked['new_constants'],new_basic_definitions=checked['new_definitions'],
                abbreviations=audit['abbreviations'],preserved_axioms=3,preserved_rewrites=34,
                snapshots=dict(COMMITTED=s.BASE,FINAL=s.AFTER),command_inputs=len(result['inputs']),
                review_sha256=lfp.sha(HERE/'checked-replay.json'),result_sha256=checked['result_sha256'],
                runtime_log_sha256=checked['runtime_log_sha256'],audit_sha256=checked['audit_sha256'],
                plan_sha256=checked['plan_sha256'],bootstrap_sha256=digest(boot+block),
                observer_sha256=s.OBSERVER_SHA,**detail,full_port_complete=False,proof_acceptance=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--offline',action='store_true')
    parser.add_argument('--last',type=int,choices=[1417],default=1417)
    parser.add_argument('--version',type=int,choices=[1],default=1)
    if parser.parse_args().offline:
        _,_,term_bytes,_ = checker_pins()
        history.prior_checker().prior_checker().base.prior_checker()
        value = s.fixture(previous,term_bytes)
    else:
        value = review()
    print(json.dumps(value,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
