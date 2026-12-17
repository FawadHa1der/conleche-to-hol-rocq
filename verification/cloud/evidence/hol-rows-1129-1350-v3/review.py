#!/usr/bin/env python3
"""Authenticate the split successor independently of the installer driver.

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
PRIOR = Path('/workspace/.proof-native/hol-rows-1002-1128-v3')
BUILD = PRIOR.with_name('hol-rows-1129-1350-v3')
FOLDER = CLOUD/'evidence'/PRIOR.name
OLD = FOLDER/'component-review.json'

RESULT1128 = '8e532ac66afcc1723dc8dbab13a9f77e9c2a849a7c10a5fc3eeff5c94027366d'
REV1128 = 'e31098d1b19f8bace83446fe814c708a8a020ee2a76c21240f0f5c2fae43ea1f'
SOURCE_PIN = 'a7e0f1e2d354c0d3234ff60c04c0aa2ec81025496949d2d8549bf61765762517'
TERM_PIN = '606a8152d8d6f5f093bcbc7158ff6f3687dfb8f4fddb589f1aba4bb768ec0ed2'
PREVIOUS_TEMPLATE = '42d4c1de26190c6a129e6ff8851a9f1bf89548100e6b7499457df877f4518e30'
DRIVER_TEMPLATE = 'fb27cfdd6a980ba889309942bd9460494f84d64816709cbfefdc9ff1b27d5228'
DRIVER = CLOUD/'hol_knot_split_long.py'
MONITOR = CLOUD/'hol_split_long_exit.py'


def load(label,path,raw):
    module = importlib.util.module_from_spec(importlib.util.spec_from_file_location(label,path))
    exec(compile(raw,str(path),'exec'),vars(module))
    return module


def source():
    path = HERE/'split_review.py'
    data = path.read_bytes()
    if sha256(data).hexdigest() != SOURCE_PIN or path.resolve(strict=True) != path:
        raise ValueError('changed split sources auditor')
    return load('_split_source',path,data)


s = source()
require,digest,encoded = s.require,s.digest,s.encoded
math = load('_split_math',HERE/'split_terms.py',s.d.read(HERE/'split_terms.py',TERM_PIN))
PINS = {
    MONITOR:'08b6ae49821f1042ddf447c8ebd52fa2ed035f1227ad8c5a742acf0e842da770',
    CLOUD/'hol_knot_split_retry.py': '9f9531752b82f5614eec54ba1b6e94a0871be6d5dfb6aaa7c82fa954d9ddcaca',
    CLOUD/'hol_split_retry_exit.py': '518697ce6b9e649ce74cf08f903ace1221d2ff5b010760cf7dfbbb2650ded748',
    CLOUD/'hol_knot_split_schedule.py': '3c80248a1959a3b6e0d67892bffab1a441f6a4e79c981946de449836ee1b1054',
    CLOUD/'hol_split_schedule_exit.py': '613aea017f14ea5c2a4252c0c1f48bd73726cd1b52229cbb1c7d39f4e31989fa',
    CLOUD/'hol_split_tactics.py':'f51d4e4cea4c578658a277419d823b9a4457fb7890ce37d35d36be2d04b022a5',
    CLOUD/'hol_knot_split_segment.py':'e023e56e6132a7da20a1230daa473a9de5af6312113372159dd9354ab89a3c16',
    s.ARITHMETIC:s.ARITH_PIN,
}


def prior_checker():
    """Check the previous reviewer before loading either of its installed digests."""
    path = FOLDER/'review.py'
    require(path.resolve(strict=True) == path,'aliased history reviewer')
    raw = path.read_bytes()
    missing = re.sub(rb"^(RESULT1001|REV1001) = '[0-9a-f]{64}'$",rb'\1 = None',raw,flags=re.M)
    require(digest(missing) == PREVIOUS_TEMPLATE,'different history reviewer')
    previous = load('_history_review',path,raw)
    require(previous.BUILD == PRIOR and previous.HERE == FOLDER
            and previous.template(path,1001,PREVIOUS_TEMPLATE) ==
            (raw,[previous.RESULT1001,previous.REV1001]),'different history pins')
    previous.checker_pins()
    return previous


def checker_pins(previous):
    raw,pair = previous.template(DRIVER,1128,DRIVER_TEMPLATE)
    require(pair == [RESULT1128,REV1128],'different driver pins')
    for path,pin in PINS.items():
        s.d.read(path,pin)
    monitor = load('_split_monitor',MONITOR,s.d.read(MONITOR,PINS[MONITOR]))
    require(monitor.MONITOR == 'verification/cloud/'+MONITOR.name
            and monitor.DRIVER == 'verification/cloud/'+DRIVER.name,'different monitor')
    s.d.read(CLOUD/'driver_exit.py',monitor.BASE_HASH)
    return monitor,digest(raw)


def predecessor(previous,decoder,lfp):
    require(all(previous.valid(pin) for pin in (RESULT1128,REV1128,previous.RESULT1001,previous.REV1001,
                                               decoder.RESULT715,decoder.REV715)),'unverified predecessor')
    require(PRIOR.resolve(strict=True) == PRIOR and OLD.resolve(strict=True) == OLD,'aliased history')
    saved = lfp.read(OLD,REV1128)
    require(saved['component_replay_accepted'] is True and saved['result_sha256'] == RESULT1128
            and saved['mathematical_prefix_after'] == saved['mathematical_sources_after'] == 1469
            and saved['registered_units_after'] == 1586 and saved['restored_orders'] == list(s.h.RESTORED)
            and saved['deferred_orders'] == [] and saved['contiguous_through'] == 1128
            and saved['observer_sha256'] == s.h.OBSERVER_SHA and saved['commands'] == 124,
            'wrong previous component')
    require(encoded(saved) == encoded(previous.review()),'different reproduced history review')
    result = lfp.read(PRIOR/'knot-result.json',RESULT1128)
    boot = s.d.read(PRIOR/decoder.ext.BOOT,saved['bootstrap_sha256'])
    log = Path(result['commands'][-1]['attempt'])/'command.log'
    require(lfp.sha(log) == saved['runtime_log_sha256'] and len(result['baseline_units']) == 428
            and len(result['loaded_units']) == 1158 and result['loaded_units'][-2:] == s.PREVIOUS,
            'different history log or registry')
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
            'wrong arithmetic, observer or source order')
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
    require(len(jobs) == 114,'wrong successor schedule')
    return jobs


def inventory(previous,decoder,lfp,prior,old_log,saved,plan,files,driver_hash):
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
            if i >= 1025:  # The history replay compiled 133 units after the decoder.
                put(src,pin)
    for name,pin in plan['inputs'].items():
        put(name,pin)
    for leaf,pin in s.d.CHECKERS.items():
        put(CLOUD/leaf,pin)
    for path,pin in PINS.items():
        put(path,pin)
    require(prior['inputs'].get(str(CLOUD/'hol_parallel_hashes.py'))
            == lfp.DRIVERS['hol_parallel_hashes.py'], 'different generation deadline control')
    for control,pin in previous.PINS.items():
        require(prior['inputs'].get(str(control)) == pin, 'changed history control')
    put(previous.DRIVER,previous.checker_pins()[1])
    put(DRIVER,driver_hash)
    put(PRIOR/'knot-result.json',RESULT1128)
    put(PRIOR/'knot-audit.json',prior['audit_sha256'])
    put(old_log,saved['runtime_log_sha256'])
    put(OLD,REV1128)
    put(FOLDER/'checked-replay.json',saved['review_sha256'])
    receipts = ['driver-start.json','driver-exit.json','launch-tool-return.json','driver.log']
    if (FOLDER/'terminal-tool-return.json').exists():
        receipts.append('terminal-tool-return.json')
    for leaf in receipts:
        path = FOLDER/leaf
        require(path.resolve(strict=True) == path,'aliased history receipt')
        put(path,lfp.sha(path))
    for name,data in files.items():
        put(BUILD/name,digest(data))
    arith = s.ARITH_BASE.lower()+'.ml'
    require(expected.get(str(CLOUD/arith)) == expected.get(str(BUILD/arith)) == s.BASE_ARITH_PIN
            and expected[str(BUILD/s.ARITHMETIC.name)] == s.ARITH_PIN,'wrong arithmetic inheritance')
    for i,pin in s.STAGED.items():
        row = plan['ordered_sources'][i-s.FIRST]
        path = s.d.catalog.base.local(row['source']['path'])
        require(expected[str(path)] == row['source']['historical_sha256']
                and expected[str(BUILD/path.name)] == pin,'missing original or staged proof')
    return expected


def lineage(previous,decoder,irun,lfp):
    earlier,args = previous.lineage(decoder,irun,lfp)
    return (dict(earlier,knot1128_result_sha256=RESULT1128,knot1128_review_sha256=REV1128),
            args+['--through1128',str(PRIOR),RESULT1128])


def check_summary(checked,origins):
    core = dict(first=s.FIRST,last=s.LAST,sources=222,commands=114,registered_units=1811,exports=780,
                declarations=187,new_types={s.TYPE:0},new_constants=194,new_definitions=192,
                type_witnesses=2,inductive_relations=s.HEADS,relation_witnesses=9,contiguous_through=s.LAST,
                deferred_orders=[],audit_reproduced=True,plan_sha256=s.PLAN_SHA,
                proof_acceptance=False,full_port_complete=False,**s.changes(),**origins)
    extra = {'result_sha256','audit_sha256','runtime_log_sha256'}
    require(set(checked) == set(core)|extra|{'renamings'} and all(
            encoded(checked[k]) == encoded(v) for k,v in core.items())
            and all(type(checked[k]) is str and re.fullmatch('[0-9a-f]{64}',checked[k]) for k in extra)
            and type(checked['renamings']) is int and checked['renamings'] >= 0,'wrong split summary')


def receipts(lfp,root,result,checked,count):
    """Use the reviewed parallel receipt checks with 3600 seconds for ocamlrun only.

    Earlier components retain the original 2400-second checker. The pinned
    hol_parallel_hashes.py still bounds all jobs in one 7200-second window.
    """
    runner = lfp.DRIVERS['linux_job_parallel.py']
    commands = result['commands']
    require(root not in (lfp.PRIOR,PRIOR) and len(commands)==checked['commands']==count
            and [e['label'] for e in commands[-3:]] == ['link','ocamlobjinfo','ocamlrun']
            and not any(e['label'] in ('ocamlobjinfo','ocamlrun') for e in commands[:-3]),
            'wrong commands')
    # All output names are known before we start. Require the exact running
    # map at every step without retaining hundreds of copies of each input.
    generated = [name for command in commands for name in command['outputs']]
    names = set(generated)
    require(len(names)==len(generated),'reused output')
    inputs = {p:h for p,h in result['inputs'].items() if p not in names}
    cache = {}
    for i,e in enumerate(commands):
        attempt = Path(e['attempt'])
        require(attempt.parent==root/'evidence' and attempt.resolve()==attempt and e['cwd']==str(root),
                'wrong attempt')
        r = lfp.knot.hol_evidence.verify_command(e,runner,cache)
        lfp.flags(r)
        require(r['inputs']==inputs and not inputs.keys() & r['outputs'].keys(),
                'incomplete or reordered command inputs')
        require(not any((attempt/f).is_symlink() for f in ('receipt.json',*r['evidence_files'])),
                'aliased receipt evidence')
        inputs.update(r['outputs'])
        p=r['policy']
        require(p['rss_cap_bytes']==2**30 and p['reserve_bytes']==7*2**30 and
                p['sampling_seconds']==0.1 and type(p['timeout_seconds']) is int
                and p['timeout_seconds']=={count-1:3600,count-2:30}.get(i,90)
                and r['sampled_peak_group_rss_bytes']<=2**30 and r['minimum_headroom_bytes']>=7*2**30
                and lfp.read(attempt/'admission.json')['effective_headroom_bytes']>=8*2**30,
                'wrong resources '+e['label'])
    require(inputs==result['inputs'],'incomplete final input chain')
    require(lfp.ext.s2.linked_units((Path(commands[-2]['attempt'])/'command.log').read_text())
            == result['baseline_units'],'changed baseline')
    require(r['evidence_files']['command.log']==checked['runtime_log_sha256'],'changed log')
    return Path(commands[-1]['attempt'])/'command.log'


def verify_evidence(decoder,lfp,monitor,prior,files,units,jobs,expected,origins,args):
    checked = lfp.read(HERE/'checked-replay.json')
    check_summary(checked,origins)
    result = lfp.read(BUILD/'knot-result.json',checked['result_sha256'])
    audit = lfp.read(BUILD/'knot-audit.json',checked['audit_sha256'])
    lfp.flags(checked,result,audit)
    lfp.exit_status(monitor,[monitor.DRIVER,'--build',str(BUILD),*args,'--review-sha256',
                             REV1128,'--last','1350'],checked['result_sha256'])
    require(result['status'] == 'knot_mathematical_replay_passed_pending_review'
            and 'exception' not in result and result['audit_sha256'] == checked['audit_sha256']
            and result['stage3_review_sha256'] == prior['stage3_review_sha256']
            and result['baseline_units'] == prior['baseline_units']
            and result['loaded_units'] == prior['loaded_units']+units
            and all(result[k] == v for k,v in dict(origins,first=s.FIRST,last=s.LAST).items())
            and set(audit) == {'exports','declarations','renamings','witnesses','registrations',
                    'abbreviations','full_port_complete','proof_acceptance','ordinary_registrations',
                    'combined_registrations','auxiliary_witnesses'},'different split replay')
    for name,data in files.items():
        require(s.d.read(BUILD/name,digest(data)) == data,'different staged bytes')
    for wanted,entry in zip(jobs,result['commands'],strict=True):
        require((entry['label'],entry['command'],set(entry['outputs'])) == wanted
                and entry['runner_sha256'] == decoder.PARALLEL_SHA
                and not expected.keys() & entry['outputs'].keys(),'wrong command '+wanted[0])
        expected.update(entry['outputs'])
    require(result['inputs'] == expected,'different input/output map')
    for path in BUILD.iterdir():
        if path.suffix in ('.ml','.cmi','.cmo','.cma','.so'):
            require(str(path) in expected and path.resolve(strict=True) == path,'unlisted staged file')
    log = receipts(lfp,BUILD,result,checked,len(jobs))
    return checked,result,audit,log


def protocol(stream):
    phases = ('NAT','LFP','IRUN','DECODER','HISTORY','SPLIT')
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
        if line.startswith((*s.d.PREFIXES,'HISTORY_','SPLIT_')):
            yield line


def boundary(old,new):
    lines,names,phases = [],[],[]
    for row in old:
        require(not row.startswith('SPLIT_') and next(new,None) == row,'changed history observation')
        if row in ('LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN','HISTORY_BEGIN'):
            phases.append(row)
        if row.startswith('HABS_ROW\t'+s.h.TERMINAL+'\t'):
            _,_,index,key,value = row.split('\t')
            require(index == str(len(names)),'incorrect abbreviation sequence')
            names.append((key,value))
        if row.startswith('CLOUD_STAGE2_STATE_') and row.split('\t',2)[1] == 'HISTORY':
            lines.append(row)
        else:
            require(not lines,'trailing history evidence')
    require(lines and phases == ['LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN','HISTORY_BEGIN']
            and [k for k,_ in names] == [n.encode().hex() for n in ('nat_pin_set','source_promise_payload','string')]
            and next(new,None) == 'SPLIT_BEGIN','wrong split boundary')
    return lines,names


def observer_rows(stream,names,earlier,units):
    def take(*fields):
        require(next(stream,None) == '\t'.join(map(str,fields)),'different '+str(fields[:2]))
    def abbreviation(label):
        for i,(key,raw) in enumerate(names):
            take('HABS_ROW',label,i,key,raw)
        take('HABS_END',label,len(names))
    abbreviation('BEFORE')
    registered,records,seen = {},deque(),list(earlier)
    for unit in units:
        take('SPLIT_LOADING',unit)
        if unit in s.REGISTRY:
            row = next(stream,'').split('\t')
            require(row[:2] == ['SPLIT_REGISTER',unit] and len(row) == 5 and unit not in registered,
                    'incorrect registration event')
            registered[unit] = row[2:]
        elif unit == s.AUDITOR:
            for line in stream:
                if line == 'SPLIT_COMPLETE':
                    break
                fields = line.split('\t')
                require(fields[0] in ('SPLIT_EXPORT','SPLIT_DECLARATION','SPLIT_RENAME','SPLIT_HEAD',
                                      'SPLIT_RULES','SPLIT_WITNESS'),'unknown split observer record')
                records.append(fields)
            else:
                raise ValueError('missing observer completion')
        elif unit == s.TERMINAL:
            take('SPLIT_END')
        abbreviation(unit)
        seen.append(unit)
        take('SPLIT_UNITS',unit,*sorted(seen))
    require(list(registered) == list(s.REGISTRY),'different registration sequence')
    return registered,records


def raw_review(previous,old_log,log,earlier,units):
    with old_log.open('rb') as old,log.open('rb') as new:
        require(s.d.prefix_digest(old) == s.d.prefix_digest(new),'changed HOL prefix')
        stream = protocol(new)
        lines,names = boundary(protocol(old),stream)
        before = previous.read_state(lines,'HISTORY',s.BASE)
        del lines
        registered,records = observer_rows(stream,names,earlier,units)
        after = previous.read_state(list(stream),'SPLIT',s.AFTER)
    return before,after,registered,records


def review():
    require(all(type(pin) is str and re.fullmatch('[0-9a-f]{64}',pin) for pin in (RESULT1128,REV1128)),
            'row 1128 still unverified')
    require(HERE == CLOUD/'evidence'/BUILD.name and BUILD.resolve(strict=True) == BUILD,'wrong evidence location')
    previous = prior_checker()
    monitor,driver_hash = checker_pins(previous)
    decoder = previous.prior_checker()
    irun = decoder.prior_checker().base
    lfp = irun.prior_checker()
    prior,boot,old_log,saved = predecessor(previous,decoder,lfp)
    earlier = prior['baseline_units']+prior['loaded_units']
    plan,files,units,opens,block = s.recipe(earlier)
    files[decoder.ext.BOOT] = boot+block
    jobs = schedule(prior,units,opens)
    expected = inventory(previous,decoder,lfp,prior,old_log,saved,plan,files,driver_hash)
    checked,result,audit,log = verify_evidence(decoder,lfp,monitor,prior,files,units,jobs,expected,
                                              *lineage(previous,decoder,irun,lfp))
    states = raw_review(previous,old_log,log,earlier,units)
    before,after,registered,records = states
    detail = math.mathematical_review(s,before,after,plan,audit,checked,registered,records)
    return dict(first=s.FIRST,last=s.LAST,commands=len(jobs),previous_review_sha256=REV1128,
                component_replay_accepted=True,mathematical_prefix_before=1469,mathematical_prefix_after=1691,
                mathematical_sources_before=1469,mathematical_sources_after=1691,
                mathematical_sources_added=checked['sources'],deferred_orders=[],contiguous_through=s.LAST,
                closed_exports=checked['exports'],declarations=checked['declarations'],new_type_operators=1,
                type_witnesses=2,inductive_relations=s.HEADS,relation_witnesses=9,
                registered_units_before=len(earlier),registered_units_after=checked['registered_units'],
                new_constants=checked['new_constants'],new_basic_definitions=checked['new_definitions'],
                abbreviations=audit['abbreviations'],preserved_axioms=3,preserved_rewrites=34,
                snapshots=dict(HISTORY=s.BASE,SPLIT=s.AFTER),command_inputs=len(result['inputs']),
                review_sha256=lfp.sha(HERE/'checked-replay.json'),result_sha256=checked['result_sha256'],
                runtime_log_sha256=checked['runtime_log_sha256'],audit_sha256=checked['audit_sha256'],
                plan_sha256=checked['plan_sha256'],bootstrap_sha256=digest(boot+block),
                observer_sha256=s.OBSERVER_SHA,**s.changes(),**detail,full_port_complete=False,proof_acceptance=False)


def main():
    p = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    p.add_argument('--offline',action='store_true')
    p.add_argument('--last',type=int,choices=[1350],default=1350)
    p.add_argument('--version',type=int,choices=[3],default=3)
    if p.parse_args().offline:
        previous = prior_checker()
        checker_pins(previous)
        previous.prior_checker().prior_checker().base.prior_checker()
        value = s.source_fixture()
    else:
        value = review()
    print(json.dumps(value,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
