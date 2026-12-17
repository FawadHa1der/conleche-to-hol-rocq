#!/usr/bin/env python3
"""Independent reviewer of the history replay. No subprocesses.

Review only after a completed decoder component and the new --check pass.
--offline needs installed source controls only. The live review reproduces
the decoder review once, compares its entire protocol to the new log, and
checks the appended obligations against independently reconstructed inputs.
"""
import argparse
from collections import Counter, deque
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
NATIVE = Path('/workspace/.proof-native')
PRIOR = NATIVE/'hol-rows-716-1001-v3'
BUILD = NATIVE/'hol-rows-1002-1128-v3'
FOLDER = CLOUD/'evidence'/PRIOR.name
OLD = FOLDER/'component-review.json'

# Bind only to a successfully reviewed actual decoder replay.
RESULT1001 = '6468eabf79dc25d1e1b5543dab689dce5bbf4feaf40f57b432cab49a39cdf3e1'
REV1001 = '7c65f46546b11ea182351808c12226f5d049b2152b6363e2acd790f04e0f73a9'
CONTROL = 'a91031044f5ad50fb49a8838042e065c93b8022fef0edb29d3a259b18c39507e'
PREVIOUS_TEMPLATE = '0dc406158d1e82aebc9af054540175a71a8d10ac83fd37351e82489b4cc49c6e'
DRIVER_TEMPLATE = 'be7b5a6973e2cc95be7cae881211e731ee5e9a86fe6f2eb2ccb0e05986a88bab'
DRIVER = CLOUD/'hol_knot_history_retry.py'
MONITOR = CLOUD/'hol_history_retry_exit.py'
PINS = {
    MONITOR:'3772821a9e94aadca4475259cd92d52bd70a14c671016366a87041bc0bded014',
    CLOUD/'hol_knot_history_schedule.py': 'fa5bece8556940fd4cbd4ad3ee4d27e2d0162f41dc66e442cb310b96297d9f81',
    CLOUD/'hol_history_schedule_exit.py': 'c62a39b70e2ce3cc708e66f18cab5107dd5523bc5620bca2cb9cac7b746ea4dd',
    CLOUD/'hol_knot_decoder_retry.py': '3a5cfa8d846fc7f586376c98a5a08267dfccf21458a0a982f061e3f4be450195',
    CLOUD/'hol_decoder_retry_exit.py': '244b2c19d83751d1f9475c4220ab525e6426c42e8ddbc1cccf8d422906f125af',
    CLOUD/'hol_decoder_fresh.py': '04a13c99916de5594078b13628db20e5a12cdd09b19994b318e4864acdbb855a',
    CLOUD/'evidence/hol-rows-716-1001-v3/review.py': '7ad5d0078c4777f3f228b11e20b27d8c10afb411aeaf180ec78ad52835ec0698',
    CLOUD/'evidence/hol-rows-716-1001-v3/decoder_review.py': 'fe78326b355a97b3717628180bbdfbb6cba967960809820d10838a430ed312d9',
    CLOUD/'evidence/hol-rows-716-1001-v2/decoder_review.py': '55b74d526574a2ea034a7ee1ef2be969065428ace520717a77406476fd17a1c3',
    CLOUD/'hol_knot_history_segment.py':'b8404811144a4366e5403ed63b75b9667788d996adadd8bd0091c6b995d1d417',
    CLOUD/'hol_knot_successor.py':'b9d0df51d82b620d0ace947a7daa92b1e60ce033e8bebca79a01153c6c5a5e0c',
    CLOUD/'hol_knot_semantic_order.py':'3ecd66f2b8dfe975ec5301be985ae296d4bb8e3a493062ef3b5df40c147c0414',
}


def load(label,path,raw):
    spec = importlib.util.spec_from_file_location(label,path)
    module = importlib.util.module_from_spec(spec)
    exec(compile(raw,str(path),'exec'),vars(module))
    return module


def controls():
    from hashlib import sha256
    path = HERE/'history_review.py'
    data = path.read_bytes()
    if path.resolve(strict=True) != path or sha256(data).hexdigest() != CONTROL:
        raise ValueError('unexpected source checker')
    return load('_history_source',path,data)


h = controls()
d = h.decoder
require, digest, encoded = h.require,h.digest,h.encoded


def valid(pin):
    return type(pin) is str and re.fullmatch('[a-f0-9]{64}',pin) is not None


def template(path,last,expected):
    """Authenticate code before import. Only a pair of digest literals can differ."""
    require(path.resolve(strict=True) == path,'aliased control')
    data = base = path.read_bytes()
    pair = []
    for label in ('RESULT','REV'):
        key = label+str(last)
        values = re.findall(rb'^'+key.encode()+rb" = (None|'[0-9a-f]{64}')$",base,re.M)
        require(len(values) == 1,'changed digest field')
        value, = values
        pair.append(None if value == b'None' else value[1:-1].decode())
        line = key.encode()+b' = '+value
        base = base.replace(b'\n'+line+b'\n',b'\n'+key.encode()+b' = None\n')
    require(digest(base) == expected and (pair == [None,None] or all(map(valid,pair))),
            'unexpected template or partial pins')
    return data,pair


def prior_checker():
    data,pair = template(FOLDER/'review.py',715,PREVIOUS_TEMPLATE)
    require(data == d.read(FOLDER/'review.py', PINS[FOLDER/'review.py']), 'changed decoder review')
    previous = load('_decoder_verifier',FOLDER/'review.py',data)
    require([previous.RESULT715,previous.REV715] == pair and previous.HERE == FOLDER
            and previous.PRIOR.name == 'hol-rows-568-715-v3' and previous.LAST == 1001
            and previous.controls.V2_OBSERVER_SHA == d.OBSERVER_SHA
            and previous.controls.OBSERVER_SHA == '8cb263b4ff1a2f2c410da5c0d4433cb2666d2a511626ae3d220beae4dcbda0a7'
            and previous.controls.PLAN_SHA == d.PLAN_SHA and previous.DRIVER == CLOUD/'hol_knot_decoder_retry.py'
            and previous.MONITOR == CLOUD/'hol_decoder_retry_exit.py',
            'unexpected decoder review')
    previous.checker_pins()
    return previous


def checker_pins():
    source,pair = template(DRIVER,1001,DRIVER_TEMPLATE)
    require(pair == [RESULT1001,REV1001],'mismatched decoder review pins')
    for path,pin in PINS.items():
        d.read(path,pin)
    monitor = load('_history_monitor',MONITOR,d.read(MONITOR,PINS[MONITOR]))
    require(monitor.MONITOR == 'verification/cloud/'+MONITOR.name
            and monitor.DRIVER == 'verification/cloud/'+DRIVER.name,'wrong monitor')
    d.read(CLOUD/'driver_exit.py',monitor.BASE_HASH)
    return monitor,digest(source)


def predecessor(previous,lfp):
    require(all(map(valid,(RESULT1001,REV1001,previous.RESULT715,previous.REV715))),
            'unverified predecessor')
    require(PRIOR.resolve(strict=True) == PRIOR and OLD.resolve(strict=True) == OLD,'aliased decoder')
    saved = lfp.read(OLD,REV1001)
    require(saved['result_sha256'] == RESULT1001 and saved['component_replay_accepted'] is True
            and saved['registered_units_after'] == 1453 and saved['mathematical_prefix_after'] == 943
            and saved['mathematical_sources_after'] == 1338 and saved['commands'] == 284
            and saved['deferred_orders'] == list(h.RESTORED) and saved['contiguous_through'] == 602,
            'wrong predecessor component')
    fresh = previous.review(1001,3)
    require(encoded(fresh) == encoded(saved),'decoder review did not reproduce')
    result = lfp.read(PRIOR/'knot-result.json',RESULT1001)
    boot = d.read(PRIOR/previous.ext.BOOT,saved['bootstrap_sha256'])
    log = Path(result['commands'][-1]['attempt'])/'command.log'
    require(lfp.sha(log) == saved['runtime_log_sha256'] and len(result['baseline_units']) == 428
            and len(result['loaded_units']) == 1025 and result['loaded_units'][-2:] == h.PREVIOUS,
            'different decoder log or registry')
    return result,boot,log,saved


def schedule(prior,units,opens):
    """Use only authenticated compiler templates, preserving the parser and open order."""
    commands = prior['commands']
    require([r['label'] for r in commands[-5:]] ==
            ['compile_'+u for u in h.PREVIOUS]+['link','ocamlobjinfo','ocamlrun'],
            'unexpected decoder templates')
    def move(args):
        return [s.replace(str(PRIOR),str(BUILD)) for s in args]
    def fixed(index):
        entry = commands[index]
        return entry['label'],move(entry['command']),set(move(entry['outputs']))
    jobs = [fixed(0)]
    batches = []
    for u in units:
        prefix = move(commands[-4 if u == h.TERMINAL else -5]['command'][:-4])
        if u in opens:
            j = prefix.index('-pp')
            prefix[j:j] = [x for op in opens[u] for x in ('-open',op)]
        if u not in opens or not batches or prefix != batches[-1][0] or len(batches[-1][1]) == 16:
            batches.append((prefix,[]))
        batches[-1][1].append(u)
    for args,batch in batches:
        label = 'compile_'+batch[0]
        args = args+['-c']+[u.lower()+'.ml' for u in batch]
        if len(batch) == 1:
            args += ['-o',batch[0].lower()+'.cmo']
        else:
            label += '_through_'+batch[-1]
        outputs = {str(BUILD/(u.lower()+x)) for u in batch for x in ('.cmi','.cmo')}
        jobs.append((label,args,outputs))
    jobs += [fixed(i) for i in (-3,-2,-1)]
    require(len(jobs) == 124 and units == list(opens)+[h.AUDITOR,h.TERMINAL],
            'wrong history schedule')
    return jobs


def inventory(previous,lfp,result,old_log,saved,plan,files,driver_hash):
    old = result['inputs']
    expected = {}
    def put(k,v):
        require(expected.setdefault(str(k),v) == v, 'input conflict '+str(k))
    for name,pin in old.items():
        path = Path(name)
        if path.parent != PRIOR:
            put(path,pin)
        elif path.suffix == '.ml' and path.name != previous.ext.BOOT:
            put(BUILD/path.name,pin)
    for i,u in enumerate(result['loaded_units']):
        for ext in ('.cmi','.cmo'):
            path = PRIOR/(u.lower()+ext)
            pin = old[str(path)]
            put(BUILD/path.name,pin)
            if i >= 737:  # Only the last 288 units were emitted by the decoder.
                put(path,pin)
    for k,v in plan['inputs'].items():
        put(k,v)
    for k,v in PINS.items():
        put(k,v)
    for k,v in previous.ORIGINAL.items():
        require(old.get(str(k)) == v, 'different original decoder checker')
    require(old.get(str(previous.DRIVER)) == previous.DRIVER_SHA
            and old.get(str(previous.MONITOR)) == previous.MONITOR_SHA,
            'missing decoder retry driver or monitor')
    put(DRIVER,driver_hash)
    put(previous.DRIVER,previous.checker_pins())
    put(PRIOR/'knot-result.json',RESULT1001)
    put(PRIOR/'knot-audit.json',result['audit_sha256'])
    put(old_log,saved['runtime_log_sha256'])
    put(OLD,REV1001)
    put(FOLDER/'checked-replay.json',saved['review_sha256'])
    receipts = ['driver-start.json','driver-exit.json','launch-tool-return.json','driver.log']
    if (FOLDER/'terminal-tool-return.json').exists():
        receipts.append('terminal-tool-return.json')
    for name in receipts:
        path = FOLDER/name
        require(path.resolve(strict=True) == path,'aliased decoder receipt')
        put(path,lfp.sha(path))
    for name,data in files.items():
        put(BUILD/name,digest(data))
    return expected


def lineage(previous,irun,lfp):
    origins = dict(lfp.PRIOR_ORIGINS)
    args = list(lfp.THROUGH)
    for last,path,result,review in ((355,lfp.PRIOR,lfp.RESULT355,lfp.REV355),
                                    (567,irun.PRIOR,irun.RESULT567,irun.REV567),
                                    (715,previous.PRIOR,previous.RESULT715,previous.REV715),
                                    (1001,PRIOR,RESULT1001,REV1001)):
        origins['knot'+str(last)+'_result_sha256'] = result
        origins['knot'+str(last)+'_review_sha256'] = review
        args += ['--through'+str(last),str(path),result]
    return origins,args


def check_summary(checked,origins,earlier,units):
    core = dict(first=1002,last=1128,commands=124,registered_units=1586,sources=131,
                exports=261,declarations=16,new_definitions=16,new_constants=16,
                deferred_orders=[],restored_orders=list(h.RESTORED),contiguous_through=1128,
                type_witnesses=0,relation_witnesses=0,new_types={},inductive_relations=[],
                audit_reproduced=True,plan_sha256=h.PLAN_SHA,proof_acceptance=False,
                full_port_complete=False,**origins)
    require(len(earlier) == 1453 and len(units) == 133 and
            all(encoded(checked[k]) == encoded(v) for k,v in core.items())
            and type(checked['renamings']) is int and checked['renamings'] >= 0
            and all(valid(checked[k]) for k in ('result_sha256','audit_sha256','runtime_log_sha256'))
            and set(checked) == set(core)|{'renamings','result_sha256','audit_sha256','runtime_log_sha256'},
            'wrong checked history coverage')


def verify_evidence(previous,irun,lfp,monitor,prior,files,units,jobs,expected):
    checked = lfp.read(HERE/'checked-replay.json')
    origins,args = lineage(previous,irun,lfp)
    check_summary(checked,origins,prior['baseline_units']+prior['loaded_units'],units)
    result = lfp.read(BUILD/'knot-result.json',checked['result_sha256'])
    audit = lfp.read(BUILD/'knot-audit.json',checked['audit_sha256'])
    lfp.flags(checked,result,audit)
    lfp.exit_status(monitor,[monitor.DRIVER,'--build',str(BUILD),*args,'--review-sha256',
                             REV1001,'--last','1128'],checked['result_sha256'])
    require(result['status'] == 'knot_mathematical_replay_passed_pending_review'
            and 'exception' not in result and result['audit_sha256'] == checked['audit_sha256']
            and result['stage3_review_sha256'] == prior['stage3_review_sha256']
            and result['baseline_units'] == prior['baseline_units']
            and result['loaded_units'] == prior['loaded_units']+units
            and all(result[k] == v for k,v in dict(origins,first=1002,last=1128).items())
            and set(audit) == {'exports','declarations','renamings','witnesses','registrations',
                               'abbreviations','proof_acceptance','full_port_complete',
                               'auxiliary_witnesses','combined_registrations'},'wrong history result')
    for name,data in files.items():
        require(d.read(BUILD/name,digest(data)) == data,'changed staged file')
    for wanted,entry in zip(jobs,result['commands'],strict=True):
        require((entry['label'],entry['command'],set(entry['outputs'])) == wanted
                and entry['runner_sha256'] == previous.PARALLEL_SHA
                and not expected.keys() & entry['outputs'].keys(),'wrong job '+wanted[0])
        expected.update(entry['outputs'])
    require(result['inputs'] == expected,'missing or unexpected input or output')
    for path in BUILD.iterdir():
        if path.suffix in ('.ml','.cmi','.cmo','.cma','.so'):
            require(str(path) in expected and path.resolve(strict=True) == path,'unexpected staged provider')
    log = lfp.receipts(BUILD,result,checked,len(jobs))
    return checked,result,audit,log


def protocol(stream):
    stages = ('NAT','LFP','IRUN','DECODER','HISTORY')
    next_label = {a:b+'_BEGIN' for a,b in zip(stages,stages[1:])}
    active = None
    for raw in stream:
        text = raw.decode()
        require(text.endswith('\n') and text.splitlines() == [text[:-1]] and not any(
                s in text for s in ('Fatal error:','Exception:','Error in included file','\r','\0')),
                'failed or partial raw replay')
        line = text[:-1]
        if line.startswith('CLOUD_STAGE2_STATE_'):
            parts = line.split('\t',2)
            require(len(parts) == 3 and (active is None or active == parts[1]),'changed snapshot')
            if parts[1] in stages:
                active = parts[1]
        elif active:
            require(next_label.get(active) == line,'unexpected terminal transition')
            active = None
        if line.startswith((*d.PREFIXES,'HISTORY_')):
            yield line


def boundary(old,new):
    """Authenticate every inherited observation and retain the last checked type abbreviations."""
    final,abbrevs,begins = [],[],[]
    for row in old:
        require(not row.startswith('HISTORY_') and next(new,None) == row,
                'changed predecessor observation')
        if row in ('LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN'):
            begins.append(row)
        if row.startswith('HABS_ROW\t'+d.TERMINAL+'\t'):
            _,_,i,name,raw = row.split('\t')
            require(i == str(len(abbrevs)),'wrong previous abbreviation order')
            abbrevs.append((name,raw))
        if row.startswith('CLOUD_STAGE2_STATE_') and row.split('\t',2)[1] == 'DECODER':
            final.append(row)
        else:
            require(not final,'trailing decoder record')
    names = ['nat_pin_set','source_promise_payload','string']
    require(final and begins == ['LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN']
            and [key for key,_ in abbrevs] == [x.encode().hex() for x in names]
            and next(new,None) == 'HISTORY_BEGIN','wrong history boundary')
    return final,abbrevs


def read_state(lines,stage,size):
    require(lines and lines[-1].split('\t') == ['CLOUD_STAGE2_STATE_END',stage,*map(str,size)],
            'unexpected terminal state size')
    state = d.final_state(lines,stage)
    require('nat_pin_set' not in state['types'],'parser abbreviation became a type')
    return state


def observer_rows(events,abbrevs,earlier,units):
    def take(*fields):
        require(next(events,None) == '\t'.join(map(str,fields)),'wrong '+str(fields[:2]))
    def snapshot(label):
        for i,(key,raw) in enumerate(abbrevs):
            take('HABS_ROW',label,i,key,raw)
        take('HABS_END',label,len(abbrevs))
    snapshot('BEFORE')
    seen = list(earlier)
    records = deque()
    for name in units:
        take('HISTORY_LOADING',name)
        if name == h.AUDITOR:
            for row in events:
                if row == 'HISTORY_COMPLETE':
                    break
                pieces = row.split('\t')
                require(pieces[0] in ('HISTORY_EXPORT','HISTORY_DECLARATION','HISTORY_HEAD','HISTORY_RENAME'),
                        'unexpected history observer event')
                records.append(pieces)
            else:
                raise ValueError('missing observer completion')
        if name == h.TERMINAL:
            take('HISTORY_END')
        snapshot(name)
        seen.append(name)
        take('HISTORY_UNITS',name,*sorted(seen))
    return records


def raw_review(old_log,log,earlier,units,plan):
    with old_log.open('rb') as old,log.open('rb') as new:
        require(d.prefix_digest(old) == d.prefix_digest(new),'different Linux HOL prefix')
        events = protocol(new)
        lines,abbrevs = boundary(protocol(old),events)
        middle = read_state(lines,'DECODER',h.BASE)
        del lines
        records = observer_rows(events,abbrevs,earlier,units)
        state = read_state(list(events),'HISTORY',h.after_counts(plan))
    return middle,state,records


def history_delta(middle,state,plan,declarations):
    """The registered formulas must have exactly the observed primitive bodies and order."""
    old,new = middle['constants'],state['constants']
    require(d.PENDING_HEADS.isdisjoint(old) and d.PENDING_HEADS <= new.keys()
            and all((name in old) == (owner <= 1001) and name in new
                    for name,owner in h.history.OWNERS.items()),'wrong history provider boundary')
    require(middle['type_rows'] == state['type_rows']
            and all(middle['terms'][k] == state['terms'][k] for k in ('AXIOM','REWRITE'))
            and middle['terms']['DEFINITION'] == state['terms']['DEFINITION'][16:],
            'changed earlier kernel terms')
    delta = d.check_delta(middle,state,plan,declarations,{})
    bodies = Counter(delta['declaration_bodies'].values())
    require(delta['new_definitions'] == delta['new_constants'] == 16
            and not any(delta[k] for k in ('constructor_links','bijections','witnesses','new_types'))
            and delta['full_port_complete'] is False
            and bodies == Counter(new_definition=14,new_recursive_definition=2),'wrong registration delta')
    return delta,bodies


def mathematical_review(middle,state,plan,audit,checked,records):
    def take(*fields,n=0):
        require(records,'missing raw formula')
        row = records.popleft()
        require(len(row) == len(fields)+n and row[:len(fields)] == list(fields),'different observer record')
        return row[len(fields):]
    def term(raw,free=0):
        return d.terms._term(raw,state['types'],state['constants'],free)
    declarations,binders,renamed = {},{},[]
    for key,kind,table in (('exports','HISTORY_EXPORT','expected_exact_exports'),
                           ('declarations','HISTORY_DECLARATION','expected_exact_declaration_bindings')):
        binders[key] = []
        entries = []
        for binding in plan[table]:
            name = binding['name']
            opened = rename = None
            if binding.get('kind') == 'new_recursive_definition':
                opened, = take('HISTORY_HEAD',name,binding['head'],n=1)
            if records and records[0][0] == 'HISTORY_RENAME':
                a,b,original = take('HISTORY_RENAME',name,n=3)
                rename = a,b
                renamed.append({'name':name,'from':a,'to':b,'raw':original})
            expected,observed = [term(raw) for raw in take(kind,name,'0','0',n=2)]
            require(expected['alpha'] == observed['alpha'],'changed proposition '+name)
            if rename:
                before = term(original)['alpha']
                require(d.rename(before,a,b) == expected['alpha']
                        and d.rename(observed['alpha'],b,a) == before,'irreversible type substitution')
            if opened is not None:
                head = binding['head']
                tree = term(opened,1)['alpha']
                if rename:
                    before = tree
                    tree = d.rename(before,a,b)
                    require(d.rename(tree,b,a) == before,'irreversible recursive parse')
                require(d.recursive_body(tree,head,state['constants'][head]) == observed['alpha'],
                        'different recursive head '+name)
            if key == 'declarations':
                declarations[name] = observed['hex']
            if expected['hex'] != observed['hex']:
                binders[key].append(name)
            entries.append(dict(name=name,quotation_sha256=binding['quotation_sha256'],
                        expected=d.terms._public_term(expected),actual=d.terms._public_term(observed)))
        require(len(entries) == checked[key] and encoded(entries) == encoded(audit[key]),
                'different recorded formulas')
    require(not records and renamed == audit['renamings'] and len(renamed) == checked['renamings'],
            'extra observer events or wrong type substitutions')
    delta,bodies = history_delta(middle,state,plan,declarations)
    expected = dict(witnesses={},auxiliary_witnesses={},registrations=delta,
                    combined_registrations=dict(new_constants=16,new_definitions=16,auxiliaries=[],types=[],relations=[]),
                    abbreviations=dict(snapshots=134,added=[],full_port_complete=False,
                                        final_names=['nat_pin_set','source_promise_payload','string']))
    require(all(encoded(audit[k]) == encoded(v) for k,v in expected.items()),'different registration audit')
    return dict(bodies=bodies,binder_changes=binders,alpha_renamed_exports=len(binders['exports']),
                alpha_renamed_declarations=len(binders['declarations']),
                generated_type_renamings=[r['name'] for r in renamed],
                checked_history_heads=[x['head'] for x in plan['expected_exact_declaration_bindings'][-5:]],
                checked_history_dependencies=h.history.OWNERS,checked_union_heads=list(d.UNION))


def review():
    require(valid(RESULT1001) and valid(REV1001),'row 1001 still unverified')
    require(HERE == CLOUD/'evidence'/BUILD.name and BUILD.resolve(strict=True) == BUILD,
            'wrong evidence location')
    monitor,driver_hash = checker_pins()
    previous = prior_checker()
    irun = previous.prior_checker().base
    lfp = irun.prior_checker()
    prior,boot,old_log,saved = predecessor(previous,lfp)
    earlier = prior['baseline_units']+prior['loaded_units']
    plan,files,units,opens,block = h.recipe(earlier)
    files[previous.ext.BOOT] = boot+block
    jobs = schedule(prior,units,opens)
    expected = inventory(previous,lfp,prior,old_log,saved,plan,files,driver_hash)
    checked,result,audit,log = verify_evidence(previous,irun,lfp,monitor,prior,files,units,jobs,expected)
    middle,state,records = raw_review(old_log,log,earlier,units,plan)
    detail = mathematical_review(middle,state,plan,audit,checked,records)
    return dict(first=h.FIRST,last=h.LAST,commands=len(jobs),previous_review_sha256=REV1001,
                component_replay_accepted=True,mathematical_prefix_before=943,mathematical_prefix_after=1469,
                mathematical_sources_before=1338,mathematical_sources_after=1469,
                mathematical_sources_added=checked['sources'],restored_orders=list(h.RESTORED),
                deferred_orders=[],contiguous_through=h.LAST,closed_exports=checked['exports'],
                declarations=checked['declarations'],new_type_operators=0,type_witnesses=0,
                inductive_relations=[],relation_witnesses=0,registered_units_before=len(earlier),
                registered_units_after=checked['registered_units'],new_constants=checked['new_constants'],
                new_basic_definitions=checked['new_definitions'],abbreviations=audit['abbreviations'],
                preserved_axioms=3,preserved_rewrites=34,snapshots=dict(DECODER=h.BASE,HISTORY=h.after_counts(plan)),
                source_changes=0,command_inputs=len(result['inputs']),**detail,
                review_sha256=lfp.sha(HERE/'checked-replay.json'),result_sha256=checked['result_sha256'],
                runtime_log_sha256=checked['runtime_log_sha256'],audit_sha256=checked['audit_sha256'],
                plan_sha256=checked['plan_sha256'],bootstrap_sha256=digest(boot+block),
                observer_sha256=h.OBSERVER_SHA,full_port_complete=False,proof_acceptance=False)


def main():
    p = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    p.add_argument('--offline',action='store_true')
    p.add_argument('--last',type=int,choices=[1128],default=1128)
    p.add_argument('--version',type=int,choices=[3],default=3)
    if p.parse_args().offline:
        checker_pins()
        prior_checker().prior_checker().base.prior_checker()
        value = h.source_fixture()
    else:
        value = review()
    print(json.dumps(value,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
