#!/usr/bin/env python3
"""Authenticate the byte pipeline independently of the installer driver.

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
PRIOR = Path('/workspace/.proof-native/hol-rows-1351-1363-v2')
BUILD = PRIOR.with_name('hol-rows-1364-1392-v2')
FOLDER = CLOUD/'evidence'/PRIOR.name
OLD = FOLDER/'component-review.json'

RESULT1363 = None
REV1363 = None
SOURCE_PIN = '0174127eab71f9e08b705afaaac504d5f9e040f497cebb6ff4aa1807942e274a'
TERM_PIN = '55b800b7c5c53e7cfaca4d321be325bb3a6d82e9653e21151f78b559699f12c3'
PREVIOUS_TEMPLATE = '2b3e81ef85b6384dc37d0e1c5c69bb9e0b6aa9f8858c7e59be0aa9a4d40d78e2'
DRIVER_TEMPLATE = 'd2f1311c57b8bcbb073962af732af0f3dc5ab91ca788b60ac88d4c791138a9cd'
DRIVER = CLOUD/'hol_knot_bytes_retry.py'
MONITOR = CLOUD/'hol_bytes_retry_exit.py'


def load(label,path,raw):
    module = importlib.util.module_from_spec(importlib.util.spec_from_file_location(label,path))
    exec(compile(raw,str(path),'exec'),vars(module))
    return module


def prior_checker():
    """Allow only the two expected prior-review pins to change."""
    path = FOLDER/'review.py'
    raw = path.read_bytes()
    missing = re.sub(rb"^(RESULT1350|REV1350) = '[0-9a-f]{64}'$",rb'\1 = None',raw,flags=re.M)
    if path.resolve(strict=True) != path or sha256(missing).hexdigest() != PREVIOUS_TEMPLATE:
        raise ValueError('changed scan reviewer')
    previous = load('_scan_review',path,raw)
    history = previous.history
    history.require(previous.HERE == FOLDER and previous.BUILD == PRIOR
                    and history.template(path,1350,PREVIOUS_TEMPLATE) ==
                    (raw,[previous.RESULT1350,previous.REV1350]),'wrong scan pins')
    return previous,history


previous,history = prior_checker()
p = previous.p
require,digest,encoded = p.require,p.digest,p.encoded
s = load('_bytes_sources',HERE/'bytes_review.py',p.d.read(HERE/'bytes_review.py',SOURCE_PIN))
math = load('_bytes_math',HERE/'bytes_terms.py',p.d.read(HERE/'bytes_terms.py',TERM_PIN))
PINS = {
    MONITOR:'64ab053f38dd7b0c9ede8422da459a0ae9782cbfa2701ff5ed3e242ad38332af',
    CLOUD/'hol_knot_bytes_schedule.py': '83d7942dfb8eff509aa75dedc4010cee6c497547802294361c819663d1d91ca4',
    CLOUD/'hol_bytes_schedule_exit.py': '26abd8db1b2fbafe51699815234e0cbb14b80d8b8beeabf7cd968a47ca93a0bb',
    CLOUD/'hol_knot_bytes_segment.py':'fe6c36b180d8bb67d183a3bb67724ad30bade7b769c01a0474579a8ecacd67d0',
    CLOUD/'hol_knot_bytes_types.py':'e57284ced559957e72a58dbcd94952ac13c0f985a9a2ce651b90ee1a6c2ecc2d',
    CLOUD/'hol_knot_bytes_prepared.py':'35ce9c9e34f7cc498ad9cb099c3f920ce13296d3233a4ef4b97eeadbddf2421d',
    CLOUD/'hol_knot_prelude.py':'8ccff221e3e45e3f33b4e7001141e1360a16422f824ee48088500aa36de289ba',
    CLOUD/'hol_knot_hoist_binding.py':'4f95f5088e1b7b8b9510a31220256a6db0b42ef851c4a53154a630433f667c1e',
    CLOUD/'hol_knot_bytes_arithmetic.ml':s.ARITH_PIN,
}


def checker_pins():
    raw,pair = history.template(DRIVER,1363,DRIVER_TEMPLATE)
    require(pair == [RESULT1363,REV1363],'different driver pins')
    data = {k.name:p.d.read(k,v) for k,v in PINS.items()}
    monitor = load('_bytes_monitor',MONITOR,data[MONITOR.name])
    require(monitor.MONITOR == 'verification/cloud/'+MONITOR.name
            and monitor.DRIVER == 'verification/cloud/'+DRIVER.name,'different monitor')
    p.d.read(CLOUD/'driver_exit.py',monitor.BASE_HASH)
    _,_,terms,nested = previous.checker_pins()
    data['hol_knot_scan_terms.py'] = terms[0]
    return monitor,digest(raw),data,nested


def predecessor(decoder,lfp):
    require(all(history.valid(pin) for pin in (RESULT1363,REV1363,previous.RESULT1350,previous.REV1350,
                   previous.previous.RESULT1128,previous.previous.REV1128,
                   history.RESULT1001,history.REV1001,decoder.RESULT715,decoder.REV715)),'unverified predecessor')
    require(PRIOR.resolve(strict=True) == PRIOR and OLD.resolve(strict=True) == OLD,'aliased scan evidence')
    saved = lfp.read(OLD,REV1363)
    require(saved['component_replay_accepted'] is True and saved['result_sha256'] == RESULT1363
            and saved['mathematical_prefix_after'] == saved['mathematical_sources_after'] == 1704
            and saved['registered_units_after'] == 1826 and saved['deferred_orders'] == []
            and saved['contiguous_through'] == 1363 and saved['checked_history_heads'] == sorted(p.d.PENDING_HEADS)
            and saved['observer_sha256'] == previous.s.OBSERVER_SHA and saved['commands'] == 10
            and saved['scan_value_sha256'] == '55874f89325ebe9ddaa6be3114a9319318b7b4b0658ce4df89cdb8b8a25d0561'
            and saved['source_changes'] == saved['statements_changed'] == 0,'wrong previous component')
    require(encoded(saved) == encoded(previous.review()),'different reproduced scan review')
    result = lfp.read(PRIOR/'knot-result.json',RESULT1363)
    boot = p.d.read(PRIOR/decoder.ext.BOOT,saved['bootstrap_sha256'])
    log = Path(result['commands'][-1]['attempt'])/'command.log'
    require(lfp.sha(log) == saved['runtime_log_sha256'] and len(result['baseline_units']) == 428
            and len(result['loaded_units']) == 1398 and result['loaded_units'][-2:] == s.PREVIOUS,
            'different scan log or registry')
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
    require(units == list(opens)+[s.AUDITOR,s.TERMINAL] and units[0] == s.ARITH,
            'wrong byte arithmetic, observer or source order')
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
    require(len(jobs) == 12,'wrong successor schedule')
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
            if i >= 1383:  # Scan compiled 15 units after split.
                put(src,pin)
    for name,pin in plan['inputs'].items():
        put(name,pin)
    for leaf,pin in p.d.CHECKERS.items():
        put(CLOUD/leaf,pin)
    for path,pin in PINS.items():
        put(path,pin)
    for control,pin in previous.PINS.items():
        require(prior['inputs'].get(str(control)) == pin, 'changed scan control')
    put(s.pin_path(previous),s.UPSTREAM)
    put(previous.DRIVER,previous.checker_pins()[1])
    put(DRIVER,driver_hash)
    put(PRIOR/'knot-result.json',RESULT1363)
    put(PRIOR/'knot-audit.json',prior['audit_sha256'])
    put(old_log,saved['runtime_log_sha256'])
    put(OLD,REV1363)
    put(FOLDER/'checked-replay.json',saved['review_sha256'])
    receipts = ['driver-start.json','driver-exit.json','launch-tool-return.json','driver.log']
    if (FOLDER/'terminal-tool-return.json').exists():
        receipts.append('terminal-tool-return.json')
    for leaf in receipts:
        path = FOLDER/leaf
        require(path.resolve(strict=True) == path,'aliased scan receipt')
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
    require(expected[str(BUILD/(s.ARITH.lower()+'.ml'))] == s.ARITH_PIN,'wrong new arithmetic')
    for i,pin in s.STAGED.items():
        row = rows[i-1]
        path = p.d.catalog.base.local(row['host_source'])
        require(expected[str(path)] == row['host_source_sha256']
                and expected[str(BUILD/path.name)] == pin,'missing hoist source or staging')
    return expected


def lineage(decoder,irun,lfp):
    earlier,args = previous.lineage(decoder,irun,lfp)
    return (dict(earlier,knot1363_result_sha256=RESULT1363,knot1363_review_sha256=REV1363),
            args+['--through1363',str(PRIOR),RESULT1363])


def check_summary(checked,origins):
    core = dict(first=s.FIRST,last=s.LAST,sources=29,commands=12,registered_units=1858,exports=213,
                declarations=62,new_types=s.TYPES,new_constants=84,new_definitions=78,
                type_witnesses=6,audit_reproduced=True,plan_sha256=s.PLAN_SHA,**s.summary(),
                proof_acceptance=False,full_port_complete=False,**origins)
    extra = {'result_sha256','audit_sha256','runtime_log_sha256'}
    require(set(checked) == set(core)|extra|{'renamings'} and all(
            encoded(checked[k]) == encoded(v) for k,v in core.items())
            and all(type(checked[k]) is str and re.fullmatch('[0-9a-f]{64}',checked[k]) for k in extra)
            and type(checked['renamings']) is int and checked['renamings'] >= 0,'wrong byte summary')


def verify_evidence(decoder,lfp,monitor,prior,files,units,jobs,expected,origins,args):
    checked = lfp.read(HERE/'checked-replay.json')
    check_summary(checked,origins)
    result = lfp.read(BUILD/'knot-result.json',checked['result_sha256'])
    audit = lfp.read(BUILD/'knot-audit.json',checked['audit_sha256'])
    lfp.flags(checked,result,audit)
    lfp.exit_status(monitor,[monitor.DRIVER,'--build',str(BUILD),*args,'--review-sha256',
                             REV1363,'--last','1392'],checked['result_sha256'])
    require(result['status'] == 'knot_mathematical_replay_passed_pending_review'
            and 'exception' not in result and result['audit_sha256'] == checked['audit_sha256']
            and result['stage3_review_sha256'] == prior['stage3_review_sha256']
            and result['baseline_units'] == prior['baseline_units']
            and result['loaded_units'] == prior['loaded_units']+units
            and all(result[k] == v for k,v in dict(origins,first=s.FIRST,last=s.LAST).items())
            and set(audit) == {'exports','declarations','renamings','witnesses','registrations',
                    'abbreviations','full_port_complete','proof_acceptance','prepared_closures','hoist','prelude'},
            'different byte replay')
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


def protocol(stream):
    phases = ('NAT','LFP','IRUN','DECODER','HISTORY','SPLIT','SCAN','BYTES')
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
        if line.startswith((*p.d.PREFIXES,'HISTORY_','SPLIT_','SCAN_','BYTES_','HBYTES_')):
            yield line


def boundary(old,new):
    lines,names,phases = [],[],[]
    for row in old:
        require(not row.startswith(('BYTES_','HBYTES_')) and next(new,None) == row,'changed scan observation')
        if row in ('LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN','HISTORY_BEGIN','SPLIT_BEGIN','SCAN_BEGIN'):
            phases.append(row)
        if row.startswith('HABS_ROW\t' + previous.s.TERMINAL + '\t'):
            _,_,index,key,value = row.split('\t')
            require(index == str(len(names)),'incorrect abbreviation sequence')
            names.append((key,value))
        if row.startswith('CLOUD_STAGE2_STATE_') and row.split('\t',2)[1] == 'SCAN':
            lines.append(row)
        else:
            require(not lines,'trailing scan evidence')
    require(lines and phases == ['LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN','HISTORY_BEGIN','SPLIT_BEGIN','SCAN_BEGIN']
            and [k for k,_ in names] == [n.encode().hex() for n in ('nat_pin_set','source_promise_payload','string')]
            and next(new,None) == 'BYTES_BEGIN','wrong bytes boundary')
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
        take('BYTES_LOADING',unit)
        if unit == s.AUDITOR:
            for line in stream:
                if line == 'BYTES_COMPLETE':
                    break
                fields = line.split('\t')
                require(fields[0] in ('BYTES_EXPORT','BYTES_DECLARATION','BYTES_REPARSE','BYTES_HEAD',
                                      'BYTES_WITNESS','BYTES_PREPARED','HBYTES_GENERATED','HBYTES_QUOTED'),'unknown bytes observer record')
                records.append(fields)
            else:
                raise ValueError('missing observer completion')
        elif unit == s.TERMINAL:
            take('BYTES_END')
        abbreviation(unit)
        seen.append(unit)
        take('BYTES_UNITS',unit,*sorted(seen))
    return records


def raw_review(old_log,log,earlier,units):
    with old_log.open('rb') as old,log.open('rb') as new:
        require(p.d.prefix_digest(old) == p.d.prefix_digest(new),'changed HOL prefix')
        stream = protocol(new)
        lines,names = boundary(protocol(old),stream)
        before = history.read_state(lines,'SCAN',s.BASE)
        del lines
        records = observer_rows(stream,names,earlier,units)
        after = history.read_state(list(stream),'BYTES',s.AFTER)
    return before,after,records


def review():
    require(all(type(pin) is str and re.fullmatch('[0-9a-f]{64}',pin) for pin in (RESULT1363,REV1363)),
            'row 1363 still unverified')
    require(HERE == CLOUD/'evidence'/BUILD.name and BUILD.resolve(strict=True) == BUILD,'wrong evidence location')
    monitor,driver_hash,term_bytes,nested = checker_pins()
    decoder = history.prior_checker()
    irun = decoder.prior_checker().base
    lfp = irun.prior_checker()
    prior,boot,old_log,saved = predecessor(decoder,lfp)
    earlier = prior['baseline_units']+prior['loaded_units']
    plan,files,units,opens,block = s.recipe(previous,earlier,term_bytes)
    files[decoder.ext.BOOT] = boot+block
    jobs = schedule(prior,units,opens)
    expected = inventory(decoder,lfp,prior,old_log,saved,plan,files,driver_hash)
    checked,result,audit,log = verify_evidence(decoder,lfp,monitor,prior,files,units,jobs,expected,
                                              *lineage(decoder,irun,lfp))
    states = raw_review(old_log,log,earlier,units)
    before,after,records = states
    upstream = p.d.read(s.pin_path(previous),s.UPSTREAM)
    detail = math.mathematical_review(previous,s,nested,before,after,plan,audit,checked,records,upstream)
    return dict(first=s.FIRST,last=s.LAST,commands=len(jobs),previous_review_sha256=REV1363,
                component_replay_accepted=True,mathematical_prefix_before=1704,mathematical_prefix_after=1733,
                mathematical_sources_before=1704,mathematical_sources_after=1733,
                mathematical_sources_added=checked['sources'],**s.summary(),
                closed_exports=checked['exports'],declarations=checked['declarations'],new_type_operators=3,
                type_witnesses=6,
                registered_units_before=len(earlier),registered_units_after=checked['registered_units'],
                new_constants=checked['new_constants'],new_basic_definitions=checked['new_definitions'],
                abbreviations=audit['abbreviations'],preserved_axioms=3,preserved_rewrites=34,
                snapshots=dict(SCAN=s.BASE,BYTES=s.AFTER),command_inputs=len(result['inputs']),
                review_sha256=lfp.sha(HERE/'checked-replay.json'),result_sha256=checked['result_sha256'],
                runtime_log_sha256=checked['runtime_log_sha256'],audit_sha256=checked['audit_sha256'],
                plan_sha256=checked['plan_sha256'],bootstrap_sha256=digest(boot+block),
                observer_sha256=s.OBSERVER_SHA,**detail,full_port_complete=False,proof_acceptance=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--offline',action='store_true')
    parser.add_argument('--last',type=int,choices=[1392],default=1392)
    parser.add_argument('--version',type=int,choices=[2],default=2)
    if parser.parse_args().offline:
        _,_,term_bytes,_ = checker_pins()
        history.prior_checker().prior_checker().base.prior_checker()
        value = s.fixture(previous,term_bytes)
    else:
        value = review()
    print(json.dumps(value,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
