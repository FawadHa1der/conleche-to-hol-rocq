#!/usr/bin/env python3
"""Authenticate the committed relation independently of the installer driver.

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
PRIOR = Path('/workspace/.proof-native/hol-rows-1364-1392-v2')
BUILD = PRIOR.with_name('hol-rows-1393-1404-v3')
FOLDER = CLOUD/'evidence'/PRIOR.name
OLD = FOLDER/'component-review.json'

RESULT1392 = None
REV1392 = None
SOURCE_PIN = 'b08c999238e20abfc2558406a963b76fc68d54f0ff9ac00a9521f228c81d42a8'
TERM_PIN = 'ae12b4b43fca247078962829b0f7a64054a94bfa1343a5a4d5c1480c4c0247b2'
PREVIOUS_TEMPLATE = '14d2e0656aee3a4d3efdafa1eeca71cd6334eb59f034633af77949d212d14c78'
DRIVER_TEMPLATE = '290554255d15c5336a0a0f7a95f488039bafae1af19eb2da40efa0c799502b65'
DRIVER = CLOUD/'hol_knot_committed_retry.py'
MONITOR = CLOUD/'hol_committed_retry_exit.py'


def load(label,path,raw):
    module = importlib.util.module_from_spec(importlib.util.spec_from_file_location(label,path))
    exec(compile(raw,str(path),'exec'),vars(module))
    return module


def prior_checker():
    """Allow only the two expected prior-review pins to change."""
    path = FOLDER/'review.py'
    raw = path.read_bytes()
    missing = re.sub(rb"^(RESULT1363|REV1363) = '[0-9a-f]{64}'$",rb'\1 = None',raw,flags=re.M)
    if path.resolve(strict=True) != path or sha256(missing).hexdigest() != PREVIOUS_TEMPLATE:
        raise ValueError('changed byte reviewer')
    previous = load('_byte_review',path,raw)
    history = previous.history
    history.require(previous.HERE == FOLDER and previous.BUILD == PRIOR
                    and history.template(path,1363,PREVIOUS_TEMPLATE) ==
                    (raw,[previous.RESULT1363,previous.REV1363]),'wrong byte pins')
    return previous,history


previous,history = prior_checker()
p = previous.p
require,digest,encoded = p.require,p.digest,p.encoded
s = load('_committed_sources',HERE/'committed_review.py',p.d.read(HERE/'committed_review.py',SOURCE_PIN))
math = load('_committed_math',HERE/'committed_terms.py',p.d.read(HERE/'committed_terms.py',TERM_PIN))
PINS = {
    MONITOR:'b6789f71038f86ddf968c6d52a9a368f6ea3c279509e46d7c9d785127dd2407b',
    CLOUD/'hol_knot_committed_normalized_schedule.py':'de5e74e13b4d208837d69969ceef27d2cff0d8d01dd928d5d1c29e082633305d',
    CLOUD/'hol_committed_normalized_schedule_exit.py':'d3c9d46f39f0d870f08eaeb6bc385ba89b2189ce2650b66a11ccb98d45ff3b0f',
    CLOUD/'hol_knot_committed_normalized.py':'934aa26180aadbfc216f65a15452215bf82fef3b6135ab19b30609a3366f5d1c',
    CLOUD/'hol_committed_publication.py':'e8ee58787e678f814214da0e872d36cafd741d017ac4587e2f6a80bc6468feda',
    CLOUD/'hol_knot_committed_schedule.py':'638d325d25c20ad630592ddb62928704b969b7adc528b795f9e2deaff0c009b3',
    CLOUD/'hol_committed_schedule_exit.py':'2eb30f074eae5e2d6d972f22e56f74115cf0ecfcede6c3a727639df46b98f8a6',
    CLOUD/'hol_knot_committed_segment.py':'9a36fcc22db4745e1dc60f955ef53d84bbfca6301164496aad8a0b41c5c210c9',
    CLOUD/'hol_committed_model.py':'028ec08ef3a0e6b9e461539cbbcc2c12a757149dbe81d8426b96d0cbf9081d1a',
    CLOUD/'hol_committed_registration.py':'2147445dfdca5137ca95849277128b2f665c0aa1a8573cb79ba538676e972362',
    CLOUD/'hol_committed_normalization.py':'aea5987264db25dcc66a2fb5df8b2ab6d1c3b8a8b9d1190ea1fa63b7bb5158cf',
    CLOUD/'hol_committed_tactics.py':'97a77ca85ef0b18a4035aab2edc95c3cbe448135e9cdd4b7885597a80a5e3b87',
}


def checker_pins():
    raw,pair = history.template(DRIVER,1392,DRIVER_TEMPLATE)
    require(pair == [RESULT1392,REV1392],'different driver pins')
    data = {k.name:p.d.read(k,v) for k,v in PINS.items()}
    monitor = load('_committed_monitor',MONITOR,data[MONITOR.name])
    require(monitor.MONITOR == 'verification/cloud/'+MONITOR.name
            and monitor.DRIVER == 'verification/cloud/'+DRIVER.name,'different monitor')
    p.d.read(CLOUD/'driver_exit.py',monitor.BASE_HASH)
    _,_,terms,nested = previous.checker_pins()
    data['hol_knot_scan_terms.py'] = terms['hol_knot_scan_terms.py']
    return monitor,digest(raw),data,nested


def predecessor(decoder,lfp):
    require(all(history.valid(pin) for pin in (RESULT1392,REV1392,previous.RESULT1363,previous.REV1363,
                   previous.previous.RESULT1350,previous.previous.REV1350,
                   previous.previous.previous.RESULT1128,previous.previous.previous.REV1128,
                   history.RESULT1001,history.REV1001,decoder.RESULT715,decoder.REV715)),'unverified predecessor')
    require(PRIOR.resolve(strict=True) == PRIOR and OLD.resolve(strict=True) == OLD,'aliased byte evidence')
    saved = lfp.read(OLD,REV1392)
    require(saved['component_replay_accepted'] is True and saved['result_sha256'] == RESULT1392
            and saved['mathematical_prefix_after'] == saved['mathematical_sources_after'] == 1733
            and saved['registered_units_after'] == 1858 and saved['deferred_orders'] == []
            and saved['contiguous_through'] == 1392 and saved['checked_history_heads'] == sorted(p.d.PENDING_HEADS)
            and saved['observer_sha256'] == previous.s.OBSERVER_SHA and saved['commands'] == 12
            and saved['prelude']['upstream_sha256'] == previous.s.UPSTREAM
            and all(saved[k] == v for k,v in previous.s.summary().items()),'wrong previous component')
    require(encoded(saved) == encoded(previous.review()),'different reproduced byte review')
    result = lfp.read(PRIOR/'knot-result.json',RESULT1392)
    boot = p.d.read(PRIOR/decoder.ext.BOOT,saved['bootstrap_sha256'])
    log = Path(result['commands'][-1]['attempt'])/'command.log'
    require(lfp.sha(log) == saved['runtime_log_sha256'] and len(result['baseline_units']) == 428
            and len(result['loaded_units']) == 1430 and result['loaded_units'][-2:] == s.PREVIOUS,
            'different byte log or registry')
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
    require(units == list(opens)+[s.AUDITOR,s.TERMINAL] and units[0] == s.TRACE,
            'wrong trace, observer or source order')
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
            if i >= 1398:  # Byte replay compiled 32 units after Scan.
                put(src,pin)
    for name,pin in plan['inputs'].items():
        put(name,pin)
    for leaf,pin in p.d.CHECKERS.items():
        put(CLOUD/leaf,pin)
    for path,pin in PINS.items():
        put(path,pin)
    for path,pin in previous.PINS.items():
        require(prior['inputs'].get(str(path)) == pin,'changed byte control')
    put(previous.s.pin_path(previous.previous),previous.s.UPSTREAM)
    put(previous.DRIVER,previous.checker_pins()[1])
    put(DRIVER,driver_hash)
    put(PRIOR/'knot-result.json',RESULT1392)
    put(PRIOR/'knot-audit.json',prior['audit_sha256'])
    put(old_log,saved['runtime_log_sha256'])
    put(OLD,REV1392)
    put(FOLDER/'checked-replay.json',saved['review_sha256'])
    receipts = ['driver-start.json','driver-exit.json','launch-tool-return.json','driver.log']
    if (FOLDER/'terminal-tool-return.json').exists():
        receipts.append('terminal-tool-return.json')
    for leaf in receipts:
        path = FOLDER/leaf
        require(path.resolve(strict=True) == path,'aliased byte receipt')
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
    require(expected[str(BUILD/(previous.s.ARITH.lower()+'.ml'))] == previous.s.ARITH_PIN,'wrong new arithmetic')
    for i,pin in previous.s.STAGED.items():
        row = rows[i-1]
        path = p.d.catalog.base.local(row['host_source'])
        require(expected[str(path)] == row['host_source_sha256']
                and expected[str(BUILD/path.name)] == pin,'missing hoist source or staging')
    path = p.d.catalog.base.local(rows[s.FIRST-1]['host_source'])
    require(expected[str(path)] == s.ORIGINAL and expected[str(BUILD/path.name)] == s.STAGED[True],
            'wrong original or staged trace')
    path = p.d.catalog.base.local(rows[s.FIRST]['host_source'])
    require(expected[str(path)] == s.PUBLIC_ORIGINAL and expected[str(BUILD/path.name)] == s.PUBLIC_STAGED,
            'wrong original or staged publication')
    return expected


def lineage(decoder,irun,lfp):
    earlier,args = previous.lineage(decoder,irun,lfp)
    return (dict(earlier,knot1392_result_sha256=RESULT1392,knot1392_review_sha256=REV1392),
            args+['--through1392',str(PRIOR),RESULT1392])


def check_summary(checked,origins):
    core = dict(first=s.FIRST,last=s.LAST,sources=12,commands=7,registered_units=1872,exports=99,
                declarations=82,new_types=s.TYPES,new_constants=121,new_definitions=115,
                type_witnesses=6,audit_reproduced=True,plan_sha256=s.PLAN_SHA[True],**s.summary(),
                proof_acceptance=False,full_port_complete=False,**origins)
    extra = {'result_sha256','audit_sha256','runtime_log_sha256'}
    require(set(checked) == set(core)|extra|{'renamings'} and all(
            encoded(checked[k]) == encoded(v) for k,v in core.items())
            and all(type(checked[k]) is str and re.fullmatch('[0-9a-f]{64}',checked[k]) for k in extra)
            and type(checked['renamings']) is int and checked['renamings'] >= 0,'wrong commitment summary')


def verify_evidence(decoder,lfp,monitor,prior,files,units,jobs,expected,origins,args):
    checked = lfp.read(HERE/'checked-replay.json')
    check_summary(checked,origins)
    result = lfp.read(BUILD/'knot-result.json',checked['result_sha256'])
    audit = lfp.read(BUILD/'knot-audit.json',checked['audit_sha256'])
    lfp.flags(checked,result,audit)
    lfp.exit_status(monitor,[monitor.DRIVER,'--build',str(BUILD),*args,'--review-sha256',
                             REV1392,'--last','1404'],checked['result_sha256'])
    require(result['status'] == 'knot_mathematical_replay_passed_pending_review'
            and 'exception' not in result and result['audit_sha256'] == checked['audit_sha256']
            and result['stage3_review_sha256'] == prior['stage3_review_sha256']
            and result['baseline_units'] == prior['baseline_units']
            and result['loaded_units'] == prior['loaded_units']+units
            and all(result[k] == v for k,v in dict(origins,first=s.FIRST,last=s.LAST).items())
            and set(audit) == {'exports','declarations','renamings','witnesses','registrations',
                    'abbreviations','full_port_complete','proof_acceptance','diagnostic_normalization','auxiliary_witnesses',
                    'relation','registered_body_sha256'}
            and audit['diagnostic_normalization'] is True
            and audit['registered_body_sha256'] == audit['registrations']['registered_body_sha256'] == s.BODY_SHA,
            'different committed replay')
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
    phases = ('NAT','LFP','IRUN','DECODER','HISTORY','SPLIT','SCAN','BYTES','COMMITTED')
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
        if line.startswith((*p.d.PREFIXES,'HISTORY_','SPLIT_','SCAN_','BYTES_','HBYTES_','COMMITTED_')):
            yield line


def boundary(old,new):
    lines,names,phases = [],[],[]
    for row in old:
        require(not row.startswith('COMMITTED_') and next(new,None) == row,'changed byte observation')
        if row in ('LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN','HISTORY_BEGIN','SPLIT_BEGIN','SCAN_BEGIN','BYTES_BEGIN'):
            phases.append(row)
        if row.startswith('HABS_ROW\t' + previous.s.TERMINAL + '\t'):
            _,_,index,key,value = row.split('\t')
            require(index == str(len(names)),'incorrect abbreviation sequence')
            names.append((key,value))
        if row.startswith('CLOUD_STAGE2_STATE_') and row.split('\t',2)[1] == 'BYTES':
            lines.append(row)
        else:
            require(not lines,'trailing byte evidence')
    require(lines and phases == ['LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN','HISTORY_BEGIN','SPLIT_BEGIN','SCAN_BEGIN','BYTES_BEGIN']
            and [k for k,_ in names] == [n.encode().hex() for n in ('nat_pin_set','source_promise_payload','string')]
            and next(new,None) == 'COMMITTED_BEGIN','wrong commitment boundary')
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
        take('COMMITTED_LOADING',unit)
        if unit == s.TRACE:
            fields = next(stream,'').split('\t')
            require(len(fields) == 5 and fields[:2] == ['COMMITTED_REGISTER',unit],'missing registered relation')
            records.append(fields)
        if unit == s.PUBLICATION:
            packet = b't4:prod[t3:num[]t4:prod[t17:source_pub_result[]t4:bool[]]]'.hex()
            names = sorted([*names,(s.PACKET.encode().hex(),packet)])
        if unit == s.AUDITOR:
            for line in stream:
                if line == 'COMMITTED_COMPLETE':
                    break
                fields = line.split('\t')
                require(fields[0] in ('COMMITTED_EXPORT','COMMITTED_DECLARATION','COMMITTED_REPARSE','COMMITTED_HEAD',
                                      'COMMITTED_WITNESS','COMMITTED_RULES'),'unknown committed observer record')
                records.append(fields)
            else:
                raise ValueError('missing observer completion')
        elif unit == s.TERMINAL:
            take('COMMITTED_END')
        abbreviation(unit)
        seen.append(unit)
        take('COMMITTED_UNITS',unit,*sorted(seen))
    return records


def raw_review(old_log,log,earlier,units):
    with old_log.open('rb') as old,log.open('rb') as new:
        require(p.d.prefix_digest(old) == p.d.prefix_digest(new),'changed HOL prefix')
        stream = protocol(new)
        lines,names = boundary(protocol(old),stream)
        before = history.read_state(lines,'BYTES',s.BASE)
        del lines
        records = observer_rows(stream,names,earlier,units)
        after = history.read_state(list(stream),'COMMITTED',s.AFTER)
    return before,after,records


def review():
    require(all(type(pin) is str and re.fullmatch('[0-9a-f]{64}',pin) for pin in (RESULT1392,REV1392)),
            'row 1392 still unverified')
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
    detail = math.mathematical_review(previous,s,nested,before,after,plan,audit,checked,records)
    return dict(first=s.FIRST,last=s.LAST,commands=len(jobs),previous_review_sha256=REV1392,
                component_replay_accepted=True,mathematical_prefix_before=1733,mathematical_prefix_after=1745,
                mathematical_sources_before=1733,mathematical_sources_after=1745,
                mathematical_sources_added=checked['sources'],**s.summary(),
                closed_exports=checked['exports'],declarations=checked['declarations'],new_type_operators=3,
                type_witnesses=6,
                registered_units_before=len(earlier),registered_units_after=checked['registered_units'],
                new_constants=checked['new_constants'],new_basic_definitions=checked['new_definitions'],
                abbreviations=audit['abbreviations'],preserved_axioms=3,preserved_rewrites=34,
                snapshots=dict(BYTES=s.BASE,COMMITTED=s.AFTER),command_inputs=len(result['inputs']),
                review_sha256=lfp.sha(HERE/'checked-replay.json'),result_sha256=checked['result_sha256'],
                runtime_log_sha256=checked['runtime_log_sha256'],audit_sha256=checked['audit_sha256'],
                plan_sha256=checked['plan_sha256'],bootstrap_sha256=digest(boot+block),
                observer_sha256=s.OBSERVER_SHA[True],**detail,full_port_complete=False,proof_acceptance=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--offline',action='store_true')
    parser.add_argument('--last',type=int,choices=[1404],default=1404)
    parser.add_argument('--version',type=int,choices=[3],default=3)
    if parser.parse_args().offline:
        _,_,term_bytes,_ = checker_pins()
        history.prior_checker().prior_checker().base.prior_checker()
        value = s.fixture(previous,term_bytes)
    else:
        value = review()
    print(json.dumps(value,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
