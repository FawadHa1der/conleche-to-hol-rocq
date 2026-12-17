#!/usr/bin/env python3
"""Authenticate the frontend independently of the installer driver.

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
PRIOR = Path('/workspace/.proof-native/hol-rows-1129-1350-v2')
BUILD = PRIOR.with_name('hol-rows-1351-1363-v2')
FOLDER = CLOUD/'evidence'/PRIOR.name
OLD = FOLDER/'component-review.json'

RESULT1350 = None
REV1350 = None
SOURCE_PIN = 'd9d8f07985af79a40e91a6b22a5fe3524849a20e4839ce489eaabe110f68b3d3'
TERM_PIN = '0ef357dc8787de198dd1d5015f40163ec60067cf74da44d3d368999fa2a060aa'
PREVIOUS_TEMPLATE = 'e253d2b54003a5fd069d5c9061efbfce989b7e14ab28e7ceb3bc30a54d076741'
DRIVER_TEMPLATE = '2b9f62e361f430eaf79bad538ff7fb97033d805e09abae25029f8656b21a993d'
DRIVER = CLOUD/'hol_knot_scan_retry.py'
MONITOR = CLOUD/'hol_scan_retry_exit.py'


def load(label,path,raw):
    module = importlib.util.module_from_spec(importlib.util.spec_from_file_location(label,path))
    exec(compile(raw,str(path),'exec'),vars(module))
    return module


def prior_checker():
    """Allow only the two expected prior-review pins to change."""
    path = FOLDER/'review.py'
    raw = path.read_bytes()
    missing = re.sub(rb"^(RESULT1128|REV1128) = '[0-9a-f]{64}'$",rb'\1 = None',raw,flags=re.M)
    if path.resolve(strict=True) != path or sha256(missing).hexdigest() != PREVIOUS_TEMPLATE:
        raise ValueError('changed split reviewer')
    previous = load('_split_review',path,raw)
    history = previous.prior_checker()
    history.require(previous.HERE == FOLDER and previous.BUILD == PRIOR
                    and history.template(path,1128,PREVIOUS_TEMPLATE) ==
                    (raw,[previous.RESULT1128,previous.REV1128]),'wrong split pins')
    previous.checker_pins(history)
    return previous,history


previous,history = prior_checker()
p = previous.s
require,digest,encoded = p.require,p.digest,p.encoded
s = load('_scan_sources',HERE/'scan_review.py',p.d.read(HERE/'scan_review.py',SOURCE_PIN))
math = load('_scan_math',HERE/'scan_terms.py',p.d.read(HERE/'scan_terms.py',TERM_PIN))
PINS = {
    MONITOR:'c0cc4663d2757cc2d75967ae3acc521d7a68a00e643f1831b81866489d26525c',
    CLOUD/'hol_knot_scan_schedule.py': '9ee023bd63f2932a939936c88c808561693118552ca6d9ae8b9739df6ceb2aa6',
    CLOUD/'hol_scan_schedule_exit.py': 'dcf2e72660f9c969d347222ee7d1d0fb5edc13e2c0858ef9d5411790a72aa00a',
    CLOUD/'hol_knot_scan_terms.py':'13c8567478e1f12037bb6aa3c16b0c190d89afaf261ae1e9f49201e4932b4931',
    CLOUD/'hol_knot_scan_types.py':'530ca214e3ac76e3c2b81a3aa9e80ac80cdafdfab281a21f5e035d9fcec76e74',
    CLOUD/'hol_knot_scan_value.py':'4b262b193ed631f19e598d0a34d7b5f78dec0226679fc9da331258cd68358ce6',
    CLOUD/'hol_knot_scan_segment.py':'120309da080b5a02997b10b69e725bccf406cbd3d8242fe1edde6ac5694cdbac',
    CLOUD/'hol_knot_scan_sorted.py':'b22c38195dafe5edd54b74fe64b19cc7256ea0167038c422827d5d5b479a74f2',
    CLOUD/'hol_knot_tail_sources.py':s.TAIL_PIN,
}


def checker_pins():
    raw,pair = history.template(DRIVER,1350,DRIVER_TEMPLATE)
    require(pair == [RESULT1350,REV1350],'different driver pins')
    data = {k.name:p.d.read(k,v) for k,v in PINS.items()}
    monitor = load('_scan_monitor',MONITOR,data[MONITOR.name])
    require(monitor.MONITOR == 'verification/cloud/'+MONITOR.name
            and monitor.DRIVER == 'verification/cloud/'+DRIVER.name,'different monitor')
    p.d.read(CLOUD/'driver_exit.py',monitor.BASE_HASH)
    path = CLOUD/'hol_knot_scan_value.py'
    nested = load('_scan_nested',path,data[path.name])
    return monitor,digest(raw),(data['hol_knot_scan_terms.py'],data['hol_knot_scan_sorted.py']),nested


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
            and len(result['loaded_units']) == 1383 and result['loaded_units'][-2:] == s.PREVIOUS,
            'different split log or registry')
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
    require(units == list(opens)+[s.AUDITOR,s.TERMINAL] and units[0] == 'Scan',
            'wrong frontend, observer or source order')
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
    require(len(jobs) == 10,'wrong successor schedule')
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
            if i >= 1158:  # The split replay compiled 225 units after history.
                put(src,pin)
    for name,pin in plan['inputs'].items():
        put(name,pin)
    for leaf,pin in p.d.CHECKERS.items():
        put(CLOUD/leaf,pin)
    for path,pin in PINS.items():
        put(path,pin)
    for control,pin in previous.PINS.items():
        require(prior['inputs'].get(str(control)) == pin, 'changed split control')
    put(previous.DRIVER,previous.checker_pins(history)[1])
    put(DRIVER,driver_hash)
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
    return expected


def lineage(decoder,irun,lfp):
    earlier,args = previous.lineage(history,decoder,irun,lfp)
    return (dict(earlier,knot1350_result_sha256=RESULT1350,knot1350_review_sha256=REV1350),
            args+['--through1350',str(PRIOR),RESULT1350])


def check_summary(checked,origins):
    types = checked['new_types']
    require(len(types) == 9 and all(type(v) is int and v == s.TYPES.get(k,0) for k,v in types.items())
            and s.TYPES.keys() <= types.keys() and all(re.fullmatch(r'(list|prod)_[0-9]+',k)
                                                      for k in types.keys()-s.TYPES.keys()),
            'wrong type summary')
    core = dict(first=s.FIRST,last=s.LAST,sources=13,commands=10,registered_units=1826,exports=82,
                declarations=208,new_types=types,new_constants=280,new_definitions=262,
                type_witnesses=12,inductive_relations=[],relation_witnesses=0,contiguous_through=s.LAST,
                deferred_orders=[],audit_reproduced=True,plan_sha256=s.PLAN_SHA,
                proof_acceptance=False,full_port_complete=False,source_changes=0,statements_changed=0,**origins)
    extra = {'result_sha256','audit_sha256','runtime_log_sha256'}
    require(set(checked) == set(core)|extra|{'renamings'} and all(
            encoded(checked[k]) == encoded(v) for k,v in core.items())
            and all(type(checked[k]) is str and re.fullmatch('[0-9a-f]{64}',checked[k]) for k in extra)
            and type(checked['renamings']) is int and checked['renamings'] >= 0,'wrong frontend summary')


def verify_evidence(decoder,lfp,monitor,prior,files,units,jobs,expected,origins,args):
    checked = lfp.read(HERE/'checked-replay.json')
    check_summary(checked,origins)
    result = lfp.read(BUILD/'knot-result.json',checked['result_sha256'])
    audit = lfp.read(BUILD/'knot-audit.json',checked['audit_sha256'])
    lfp.flags(checked,result,audit)
    lfp.exit_status(monitor,[monitor.DRIVER,'--build',str(BUILD),*args,'--review-sha256',
                             REV1350,'--last','1363'],checked['result_sha256'])
    require(result['status'] == 'knot_mathematical_replay_passed_pending_review'
            and 'exception' not in result and result['audit_sha256'] == checked['audit_sha256']
            and result['stage3_review_sha256'] == prior['stage3_review_sha256']
            and result['baseline_units'] == prior['baseline_units']
            and result['loaded_units'] == prior['loaded_units']+units
            and all(result[k] == v for k,v in dict(origins,first=s.FIRST,last=s.LAST).items())
            and set(audit) == {'exports','declarations','renamings','witnesses','registrations',
                    'abbreviations','full_port_complete','proof_acceptance','sorted_closure'},'different frontend replay')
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
    phases = ('NAT','LFP','IRUN','DECODER','HISTORY','SPLIT','SCAN')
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
        if line.startswith((*p.d.PREFIXES,'HISTORY_','SPLIT_','SCAN_')):
            yield line


def boundary(old,new):
    lines,names,phases = [],[],[]
    for row in old:
        require(not row.startswith('SCAN_') and next(new,None) == row,'changed split observation')
        if row in ('LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN','HISTORY_BEGIN','SPLIT_BEGIN'):
            phases.append(row)
        if row.startswith('HABS_ROW\t'+p.TERMINAL+'\t'):
            _,_,index,key,value = row.split('\t')
            require(index == str(len(names)),'incorrect abbreviation sequence')
            names.append((key,value))
        if row.startswith('CLOUD_STAGE2_STATE_') and row.split('\t',2)[1] == 'SPLIT':
            lines.append(row)
        else:
            require(not lines,'trailing split evidence')
    require(lines and phases == ['LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN','HISTORY_BEGIN','SPLIT_BEGIN']
            and [k for k,_ in names] == [n.encode().hex() for n in ('nat_pin_set','source_promise_payload','string')]
            and next(new,None) == 'SCAN_BEGIN','wrong scan boundary')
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
        take('SCAN_LOADING',unit)
        if unit == s.AUDITOR:
            for line in stream:
                if line == 'SCAN_COMPLETE':
                    break
                fields = line.split('\t')
                require(fields[0] in ('SCAN_EXPORT','SCAN_DECLARATION','SCAN_REPARSE','SCAN_HEAD',
                                      'SCAN_WITNESS','SCAN_SORTED'),'unknown scan observer record')
                records.append(fields)
            else:
                raise ValueError('missing observer completion')
        elif unit == s.TERMINAL:
            take('SCAN_END')
        abbreviation(unit)
        seen.append(unit)
        take('SCAN_UNITS',unit,*sorted(seen))
    return records


def raw_review(old_log,log,earlier,units):
    with old_log.open('rb') as old,log.open('rb') as new:
        require(p.d.prefix_digest(old) == p.d.prefix_digest(new),'changed HOL prefix')
        stream = protocol(new)
        lines,names = boundary(protocol(old),stream)
        before = history.read_state(lines,'SPLIT',s.BASE)
        del lines
        records = observer_rows(stream,names,earlier,units)
        after = history.read_state(list(stream),'SCAN',s.AFTER)
    return before,after,records


def review():
    require(all(type(pin) is str and re.fullmatch('[0-9a-f]{64}',pin) for pin in (RESULT1350,REV1350)),
            'row 1350 still unverified')
    require(HERE == CLOUD/'evidence'/BUILD.name and BUILD.resolve(strict=True) == BUILD,'wrong evidence location')
    monitor,driver_hash,term_bytes,nested = checker_pins()
    decoder = history.prior_checker()
    irun = decoder.prior_checker().base
    lfp = irun.prior_checker()
    prior,boot,old_log,saved = predecessor(decoder,lfp)
    earlier = prior['baseline_units']+prior['loaded_units']
    plan,files,units,opens,block = s.recipe(p,earlier,term_bytes)
    files[decoder.ext.BOOT] = boot+block
    jobs = schedule(prior,units,opens)
    expected = inventory(decoder,lfp,prior,old_log,saved,plan,files,driver_hash)
    checked,result,audit,log = verify_evidence(decoder,lfp,monitor,prior,files,units,jobs,expected,
                                              *lineage(decoder,irun,lfp))
    states = raw_review(old_log,log,earlier,units)
    before,after,records = states
    detail = math.mathematical_review(p,s,nested,before,after,plan,audit,checked,records)
    return dict(first=s.FIRST,last=s.LAST,commands=len(jobs),previous_review_sha256=REV1350,
                component_replay_accepted=True,mathematical_prefix_before=1691,mathematical_prefix_after=1704,
                mathematical_sources_before=1691,mathematical_sources_after=1704,
                mathematical_sources_added=checked['sources'],deferred_orders=[],contiguous_through=s.LAST,
                closed_exports=checked['exports'],declarations=checked['declarations'],new_type_operators=9,
                type_witnesses=12,inductive_relations=[],relation_witnesses=0,
                registered_units_before=len(earlier),registered_units_after=checked['registered_units'],
                new_constants=checked['new_constants'],new_basic_definitions=checked['new_definitions'],
                abbreviations=audit['abbreviations'],preserved_axioms=3,preserved_rewrites=34,
                snapshots=dict(SPLIT=s.BASE,SCAN=s.AFTER),command_inputs=len(result['inputs']),
                review_sha256=lfp.sha(HERE/'checked-replay.json'),result_sha256=checked['result_sha256'],
                runtime_log_sha256=checked['runtime_log_sha256'],audit_sha256=checked['audit_sha256'],
                plan_sha256=checked['plan_sha256'],bootstrap_sha256=digest(boot+block),
                observer_sha256=s.OBSERVER_SHA,source_changes=0,statements_changed=0,**detail,full_port_complete=False,proof_acceptance=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--offline',action='store_true')
    parser.add_argument('--last',type=int,choices=[1363],default=1363)
    parser.add_argument('--version',type=int,choices=[2],default=2)
    if parser.parse_args().offline:
        _,_,term_bytes,_ = checker_pins()
        history.prior_checker().prior_checker().base.prior_checker()
        value = s.fixture(p,term_bytes)
    else:
        value = review()
    print(json.dumps(value,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
