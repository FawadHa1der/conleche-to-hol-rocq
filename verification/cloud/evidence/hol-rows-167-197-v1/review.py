#!/usr/bin/env python3
"""Independent component review of the 167-197 production replay.

Run at the source revision of the build, after hol_knot_pins.py --check
has written checked-replay.json. This script never launches a proof command.
It independently compares the source, protocol and receipts, reusing the
typed kernel-term decoder and the registration validators.
"""
from collections import Counter, deque
import hashlib
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
sys.setrecursionlimit(10000)
HERE = Path(__file__).resolve().parent
CLOUD = (HERE.parents[1] if HERE.parent.name == 'evidence'
         else Path('/workspace/conleche-to-hol-rocq/verification/cloud'))
sys.path.insert(0, str(CLOUD))
import driver_exit
import hol_knot_extension as ext
from replay_hol_knot import terms, final_state, require, rename, recursive_body
from hol_knot_extension import knot

NATIVE = Path('/workspace/.proof-native')
NAME = HERE.name if HERE.parent.name == 'evidence' else 'hol-rows-167-197-v1'
EVIDENCE = CLOUD / 'evidence' / NAME
BUILD = NATIVE / NAME
PRIOR110 = NATIVE / 'hol-linux-knot-65-110-v9'
OLD110_REVIEW = 'd775b322fe72868d198c58700c7a61222982f52baf2eb07344ab9caf8e6f1cd1'
OLD110 = 'a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9'
import hol_knot_pins as stage
import hol_pins_exit
from hol_stage2_inductives import _type, _fun, _nested
from check_hol_stage2_delta import applications

PRIOR = NATIVE/'hol-rows-111-166-v8'
OLD = CLOUD/'evidence'/PRIOR.name/'component-review.json'
OLD_HASH = 'ace94d03b6b4fd32c3932f9b538289f614dc80abaaa5d2aa64fb4ae89fbe193c'
OLD_RESULT = '8e91b39bb52c303eba1396aed8ce5109a92756a958764db0f1b052b6206dea5d'
PLAN_HASH = '6229dc777607bfdbb7b9cf99858c2cadae9e018f8600ebc1ce3c6cb76c8b8719'
OBSERVER_HASH = 'ffda449196500e7480e4882d43148b9a795b5db8935decffc436f36418e98653'
BOOT_HASH = 'cf791ea90c15d5d6362b4335ba0407ba2e57c5bc500987ba926666b08062889a'
DRIVER_HASH = '1cbfaf906567c0d0c1464f997ae89c0628abe4e90358c68557e7aa15beee4625'
AUDITOR, TERMINAL = 'Native_pins_export_audit','Native_pins_end'
COUNTS = {'NEXT':(3,2334,34,82,2492),'PINS':(3,2394,34,82,2552)}
TYPES = {}
QUOTED = knot.sources.QUOTED
CONSTRUCTOR = 'Source_nat_wf_pins.SOURCE_NAT_PIN_CONSTRUCTOR'
HEAD = 'source_mkNatPinSet'

def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def read(path, expected=None):
    data = path.read_bytes()
    require(not path.is_symlink() and (expected is None or digest(data) == expected),
            'wrong evidence ' + str(path))
    return json.loads(data)


def flags(*records):
    for entry in records:
        require(entry['full_port_complete'] is False and entry['proof_acceptance'] is False,
                'unexpected acceptance or completion')


def source_review(plan, read_staged):
    """Match every original quotation and exported binding without repairs."""
    rows = plan['ordered_sources']
    require([r['order'] for r in rows] == list(range(167,198)), 'wrong source range')
    sources = [r['unit'] for r in rows]
    require(len(set(sources)) == 31, 'repeated unit')
    for table, key, count, repairs in [('expected_exact_exports','expected_exports',155,0),
                                       ('expected_exact_declaration_bindings','declaration_bindings',60,0)]:
        entries = plan[table]
        roster = [n for r in rows for n in r[key]]
        require(len(entries) == len(set(roster)) == count and [x['name'] for x in entries] == roster,
                'wrong coverage ' + table)
        require(sum('historical_quotation' in x for x in entries) == repairs, 'wrong corrected quotations')
        for item in entries:
            q = item['quotation']
            require(digest(q.encode()) == item['quotation_sha256'], 'changed observer quote')
    quotes = {x['name']: x for key in ('expected_exact_exports','expected_exact_declaration_bindings')
              for x in plan[key]}
    abbreviations=[]
    for r in rows:
        u, spec = r['unit'], r['source']
        original = knot.sources.local(spec['path']).read_bytes()
        staged = read_staged(u.lower()+'.ml')
        require(digest(original) == spec['historical_sha256'] == spec['sha256']
                and digest(staged) == spec.get('staged_sha256', spec['sha256']), 'wrong source ' + u)
        array, = r['original_export_arrays']
        require(array['textual_name_value_identity'] and [u+'.'+n for n in array['named_exports']]
                == r['expected_exports'], 'wrong export list ' + u)
        expected_types = [t for t in plan['expected_type_bindings'] if t['unit'] == u]
        require(r['type_bindings'] == [t['name'] for t in expected_types]
                and knot.sources.DATATYPE.findall(staged.decode('ascii')) ==
                [(t['name']+'_INDUCT',t['name']+'_RECURSION',t['quotation']) for t in expected_types],
                'wrong datatype quotation ' + u)
        require(original == staged, 'unexpected edit')
        seen = []
        for q in QUOTED.finditer(original.decode('ascii')):
            name = u+'.'+q[1]
            row = quotes[name]
            require(q[3] == row['quotation'] and q[1] == row['local_name']
                    and (q[2].startswith('prove') if name in r['expected_exports']
                         else q[2].split()[0] == row['kind']), 'wrong quoted binding ' + name)
            seen.append(name)
        require(Counter(seen) == Counter(r['expected_exports'] + r['declaration_bindings']),
                'missing declaration or proof ' + u)
        abbreviations.extend((u,line) for line in original.decode().splitlines()
                             if 'new_type_abbrev' in line)
        body, = re.findall(r'^let\s+'+re.escape(array['array'])+r'\s*=\s*\[([^\]]*)\]\s*;;',
                           original.decode(),re.M)
        require(';'.join('"'+n+'",'+n for n in array['named_exports']) ==
                re.sub(r'\s','',body).strip(';'),'array differs '+u)
    a, = plan['expected_abbreviations']
    require(a['name']=='nat_pin_set' and a['order']==167 and a['unit']==sources[0] and
            digest(a['quotation'].encode())==a['quotation_sha256']==
            'a30ede0a3fad13ad43d65cfa21fad5fdfce53f33e32987eacbd18a9693bd464c','wrong abbreviation')
    require(abbreviations==[(sources[0],'new_type_abbrev("nat_pin_set",`'+a['quotation']+'`);;')],
            'changed source abbreviation')
    return sources+[AUDITOR,TERMINAL]


def receipts(root,result,checked,count):
    commands = result['commands']
    require(len(commands)==checked['commands']==count,'wrong commands')
    chain, cache = [], {}
    for i,e in enumerate(commands):
        attempt = Path(e['attempt'])
        require(attempt.parent==root/'evidence' and attempt.resolve()==attempt and e['cwd']==str(root),
                'wrong attempt')
        r = knot.hol_evidence.verify_command(e,ext.s2.RUNNER_SHA,cache)
        flags(r)
        chain.append(r)
        p=r['policy']
        require(p['rss_cap_bytes']==2**30 and p['reserve_bytes']==7*2**30 and
                p['sampling_seconds']==0.1 and p['timeout_seconds']=={count-1:2400,count-2:30}.get(i,90)
                and r['sampled_peak_group_rss_bytes']<=2**30 and r['minimum_headroom_bytes']>=7*2**30
                and read(attempt/'admission.json')['effective_headroom_bytes']>=8*2**30,
                'wrong resources '+e['label'])
    knot.hol_evidence.verify_input_chain(chain,result['inputs'])
    require(ext.s2.linked_units((Path(commands[-2]['attempt'])/'command.log').read_text())
            == result['baseline_units'],'changed baseline')
    require(chain[-1]['evidence_files']['command.log']==checked['runtime_log_sha256'],'changed log')
    return Path(commands[-1]['attempt'])/'command.log'


def predecessor():
    os.chdir(CLOUD.parents[1])
    old110=read(CLOUD/'evidence'/PRIOR110.name/'component-review.json',OLD110_REVIEW)
    require(old110['result_sha256']==OLD110 and old110['component_replay_accepted'] is True,
            'unchained row 110 replay')
    flags(old110)
    previous=read(OLD,OLD_HASH)
    old=read(OLD.with_name('checked-replay.json'),previous['review_sha256'])
    prior=read(PRIOR/'knot-result.json',OLD_RESULT)
    flags(previous,old,prior)
    require(previous['component_replay_accepted'] is True and previous['mathematical_prefix_after']==507
            and previous['registered_units_after']==610 and previous['previous_review_sha256']==OLD110_REVIEW
            and old['audit_reproduced'] is True and old['result_sha256']==OLD_RESULT and
            prior['audit_sha256']==old['audit_sha256'] and len(prior['inputs'])==3247,'wrong predecessor')
    end=driver_exit.verify([sys.executable,'-B','-u','verification/cloud/hol_knot_extension.py',
                            '--build',str(PRIOR),'--predecessor',str(PRIOR110),'--result-sha256',OLD110,
                            '--last','166','--execute'])
    require(end['wait_status']==end['exit_code']==0 and end['signal'] is None and
            end['result_sha256']==OLD_RESULT,'bad predecessor exit')
    return prior,receipts(PRIOR,prior,old,23)


def evidence(prior,old_log):
    checked=read(EVIDENCE/'checked-replay.json')
    result=read(BUILD/'knot-result.json',checked['result_sha256'])
    audit=read(BUILD/'knot-audit.json',checked['audit_sha256'])
    plan=read(BUILD/'knot-plan.json',PLAN_HASH)
    flags(checked,result,plan,audit)
    end=hol_pins_exit.verify([sys.executable,'-B','-u','verification/cloud/hol_knot_pins.py',
        '--build',str(BUILD),'--through110',str(PRIOR110),OLD110,'--through166',str(PRIOR),
        OLD_RESULT,'--review-sha256',OLD_HASH,'--last','197','--execute'])
    require(end['wait_status']==end['exit_code']==0 and end['signal'] is None and
            end['result_sha256']==checked['result_sha256'],'bad exit')
    require(all((x['first'],x['last'])==(167,197) for x in (checked,result,plan)) and
            all(x['knot110_result_sha256']==OLD110 and x['knot166_result_sha256']==OLD_RESULT and
                x['knot166_review_sha256']==OLD_HASH for x in (checked,result)) and
            result['status']=='knot_mathematical_replay_passed_pending_review' and 'exception' not in result
            and checked['audit_reproduced'] is True and checked['plan_sha256']==PLAN_HASH
            and checked['audit_sha256']==result['audit_sha256']
            and prior['stage3_review_sha256']==result['stage3_review_sha256'],'wrong replay')
    earlier=prior['baseline_units']+prior['loaded_units']
    added={}
    rebuilt,files,units,opens=stage.pins.extension(earlier,added,197)
    require(plan==rebuilt and units==source_review(plan,lambda f:(BUILD/f).read_bytes())
            and len(earlier)==610 and checked['sources']==31 and len(set(earlier+units))==643==
            checked['registered_units'] and result['baseline_units']==prior['baseline_units']
            and result['loaded_units']==prior['loaded_units']+units,'wrong source or unit inventory')
    stage.source_bindings(BUILD,plan)
    files[ext.BOOT]=(PRIOR/ext.BOOT).read_bytes()+stage.pins.continuation(units)
    inputs=result['inputs']
    pinned={**stage.CHECKERS,Path(stage.__file__):DRIVER_HASH,OLD:OLD_HASH,
            PRIOR/'knot-result.json':OLD_RESULT,PRIOR/'knot-audit.json':prior['audit_sha256'],
            old_log:sha(old_log),BUILD/'knot-plan.json':PLAN_HASH,BUILD/ext.BOOT:BOOT_HASH,
            BUILD/'native_pins_export_audit.ml':OBSERVER_HASH}
    require(len(inputs)==3546 and all(inputs[str(k)]==h==sha(k) for k,h in pinned.items())
            and all(inputs[k]==h for k,h in plan['inputs'].items())
            and all((BUILD/k).read_bytes()==v and inputs[str(BUILD/k)]==digest(v) for k,v in files.items()),
            'wrong inputs '+str(len(inputs)))
    check_schedule(prior,result['commands'],units,opens)
    inventory(prior,added,files,pinned,result)
    return checked,result,audit,plan,earlier,units,receipts(BUILD,result,checked,25)


def inventory(prior,added,files,pinned,result):
    # Independently derive the whole command input map from predecessor artifacts.
    old=prior['inputs']
    expected={k:v for k,v in old.items() if Path(k).parent!=PRIOR}
    expected.update(added)
    for k,v in old.items():
        if Path(k).parent==PRIOR and Path(k).suffix=='.ml' and Path(k).name!=ext.BOOT:
            expected[str(BUILD/Path(k).name)]=v
    # Rows through 110 already staged 120 pairs. The final 62 are from row 166.
    for i,u in enumerate(prior['loaded_units']):
        for suffix in ('.cmi','.cmo'):
            f=u.lower()+suffix
            expected[str(BUILD/f)]=old[str(PRIOR/f)]
            if i>=120:
                expected[str(PRIOR/f)]=old[str(PRIOR/f)]
    expected.update({str(k):v for k,v in pinned.items()})
    expected.update({str(BUILD/k):digest(v) for k,v in files.items()})
    expected[str(CLOUD/'evidence'/PRIOR110.name/'component-review.json')]=OLD110_REVIEW
    for f in ('checked-replay.json','driver-start.json','driver-exit.json','launch-tool-return.json','driver.log'):
        expected[str(OLD.with_name(f))]=sha(OLD.with_name(f))
    require(len(expected)==3477,'wrong base inventory '+str(len(expected)))
    for j in result['commands']:
        require(not expected.keys() & j['outputs'].keys(),'overwritten input')
        expected.update(j['outputs'])
    require(expected==result['inputs'],'unexpected replay input or output')


def check_schedule(prior,commands,units,opens):
    old=prior['commands']
    def move(xs):
        return [str(x).replace(str(PRIOR),str(BUILD)) for x in xs]
    def fixed(i):
        job=old[i]
        return job['label'],move(job['command']),set(move(job['outputs']))
    groups=[]
    for u in units:
        prefix=move(old[-4 if u==TERMINAL else -5]['command'][:-4])
        if u not in (AUDITOR,TERMINAL):
            idx=prefix.index('-pp')
            prefix[idx:idx]=[a for name in opens[u] for a in ('-open',name)]
        if u in (AUDITOR,TERMINAL) or not groups or prefix!=groups[-1][0] or len(groups[-1][1])==16:
            groups.append((prefix,[]))
        groups[-1][1].append(u)
    jobs=[fixed(0)]
    for prefix,names in groups:
        label='compile_'+names[0]
        args=['-c',*(u.lower()+'.ml' for u in names)]
        if len(names)==1:
            args.extend(['-o',names[0].lower()+'.cmo'])
        else:
            label+='_through_'+names[-1]
        outputs={str(BUILD/(u.lower()+x)) for u in names for x in ('.cmi','.cmo')}
        jobs.append((label,prefix+args,outputs))
    jobs.extend(map(fixed,[-3,-2,-1]))
    for want,actual in zip(jobs,commands,strict=True):
        require(want==(actual['label'],actual['command'],set(actual['outputs'])),'wrong command '+want[0])


def protocol(path):
    prefixes=tuple(s.encode() for s in ext.PROTOCOL+('PINS_','HABS_'))
    with path.open('rb') as f:
        for line in f:
            require(line.endswith(b'\n') and not any(x in line for x in
                    (b'\r',b'\0',b'Fatal error:',b'Exception:',b'Error in included file')),'bad raw log')
            if line.startswith(prefixes):
                yield line[:-1].decode()


def raw_review(old_log,log,prior,units,audit):
    with old_log.open('rb') as f, log.open('rb') as g:
        require(ext.s2.prefix_digest(f)==ext.s2.prefix_digest(g),'changed HOL prefix')
    now=protocol(log)
    old_rows=[]
    for old in protocol(old_log):
        require(next(now)==old,'changed predecessor protocol')
        if old.startswith('CLOUD_STAGE2_STATE_') and old.split('\t',2)[1]=='NEXT':
            old_rows.append(old)
    def snapshot(rows,phase):
        require(rows[-1].split('\t')[2:]==list(map(str,COUNTS[phase])),'wrong registry size')
        return final_state(rows,phase)
    middle=snapshot(old_rows,'NEXT')
    old_rows.clear()
    require(next(now)=='PINS_BEGIN','missing continuation')
    seq=lambda key: _type('list',_type(key))
    table={'source_promise_payload':_type('prod',seq('constant_info'),seq('source_proj_table')),
           'string':seq('char')}
    expr,name=_type('kexpr'),_type('kname')
    fields=[expr,seq('kexpr'),_type('list',_type('prod',name,expr))]
    pin=_nested('prod',seq('num'),*[_nested('prod',*fields) for _ in range(8)])
    def abbreviations(phase):
        for i,(key,ty) in enumerate(sorted(table.items())):
            row=next(now).split('\t')
            require(len(row)==5 and row[:4]==['HABS_ROW',phase,str(i),key.encode().hex()],
                    'wrong abbreviation '+phase)
            d=terms.Decoder(terms.unhex(row[4]),middle['types'])
            require(d.ty()==ty,'changed expansion '+key)
            d.finish()
        require(next(now).split('\t')==['HABS_END',phase,str(len(table))],'missing snapshot')
    abbreviations('BEFORE')
    table['nat_pin_set']=pin
    formulas=deque()
    seen=list(prior)
    for u in units:
        require(next(now)=='PINS_LOADING\t'+u,'wrong load '+u)
        if u==AUDITOR:
            for line in now:
                if line=='PINS_COMPLETE':
                    break
                formulas.append(line.split('\t'))
        if u==TERMINAL:
            require(next(now)=='PINS_END','wrong terminal')
        abbreviations(u)
        seen.append(u)
        require(next(now).split('\t')==['PINS_UNITS',u,*sorted(seen)],'wrong registry '+u)
    state=snapshot(list(now),'PINS')
    require(state['types']==middle['types'] and 'nat_pin_set' not in state['types'] and
            audit['abbreviations']==dict(snapshots=34,added=['nat_pin_set'],final_names=sorted(table),
                                         full_port_complete=False),'wrong abbreviation audit')
    constants=state['constants']
    require(constants['source_natPin_toolchain']==_fun(pin,seq('num')),'wrong toolchain projection')
    for op in ('div','mod','gcd','land','lor','xor','shiftLeft','shiftRight'):
        for suffix,ty in zip(('Pin','Proofs','TypePins'),fields,strict=True):
            require(constants['source_natPin_'+op+suffix]==_fun(pin,ty),'wrong accessor')
    for suffix,ty in zip(('DeclPin','CertProofs','TypePins'),fields,strict=True):
        require(constants['source_divMod'+suffix]==_fun(pin,name,ty),'wrong selector')
    return middle,state,formulas


def constructor(tree):
    """Recover field types from the 25 terms, checking the entire product layout."""
    for i in range(25):
        require(tree[0]=='a' and tree[1][:2]==('c','!') and tree[2][0]=='l','wrong binder')
        tree=tree[2][2]
    eq,(lhs,rhs)=applications(tree)
    head,args=applications(lhs)
    require(eq[:2]==('c','=') and head[:2]==('c',HEAD) and all(x[0]=='bound' for x in args)
            and sorted(x[1] for x in args)==list(range(25)),'wrong pin arguments')
    fields=[x[2] for x in args]
    require(len(set(fields))==25 and all(x[0]=='var' and re.fullmatch(r'\?[0-9]+',x[1]) for x in fields),
            'specialized pin fields')
    def unpack(tree,width):
        for _ in range(width-1):
            comma,(left,tree)=applications(tree)
            require(comma[:2]==('c',','),'not a pair')
            yield left
        yield tree
    first,*blocks=unpack(rhs,9)
    require(first==args[0] and all(list(unpack(b,3))==[args[i],args[i+8],args[i+16]]
            for i,b in enumerate(blocks,1)),'wrong pin field position')
    product=_nested('prod',fields[0],*[_nested('prod',fields[i],fields[i+8],fields[i+16])
                                      for i in range(1,9)])
    require(head[2]==_fun(*fields,product),'wrong head schema')
    return head[2],{v[1] for v in fields}


def compare(source,rhs,schema):
    """Infer both variable maps from all paired terms and types in the two trees."""
    _,src=constructor(source)
    actual,dst=constructor(rhs)
    require(schema==actual and src.isdisjoint(dst),'wrong registered scheme or freshness')
    name=CONSTRUCTOR
    forward,reverse = {},{}
    def walk(x,y):
        if not isinstance(x,tuple):
            require(x == y, 'changed term atom ' + name)
            return
        require(isinstance(y,tuple) and len(x) == len(y), 'changed syntax shape ' + name)
        if x[:1] == ('var',):
            require(y[:1] == ('var',) and x[1] in src and y[1] in dst
                    and forward.setdefault(x[1],y[1]) == y[1]
                    and reverse.setdefault(y[1],x[1]) == x[1], 'non-bijective types ' + name)
            return
        for a,b in zip(x,y,strict=True):
            walk(a,b)
    walk(source,rhs)
    require(set(forward) == src and set(reverse) == dst, 'partial type mapping ' + name)
    return forward


def mathematical_review(middle, state, plan, audit, checked, records):
    """Reconcile typed terms directly against the raw matching protocol rows."""
    def take(*expected, extra=0):
        row = records.popleft()
        require(len(row) == len(expected)+extra and row[:len(expected)] == list(expected),
                'unexpected observer record ' + str(expected[:2]))
        return row[len(expected):]

    def decode(raw, free=0):
        return terms._term(raw, state['types'], state['constants'], free)

    binders, fresh, declarations, witnesses = {}, [], {}, {}
    for key, kind, table, count in (('exports','PINS_EXPORT','expected_exact_exports',155),
                                    ('declarations','PINS_DECLARATION','expected_exact_declaration_bindings',60)):
        require(len(audit[key]) == len(plan[table]) == checked[key] == count, 'wrong coverage ' + key)
        binders[key] = []
        for binding, row in zip(plan[table],audit[key],strict=True):
            name = binding['name']
            require(name == row['name'] and row['quotation_sha256'] == binding['quotation_sha256'],
                    'wrong proposition identity ' + name)
            if name == CONSTRUCTOR:
                require(key == 'declarations' and not declarations and binding['head'] == HEAD and
                        binding['quotation_sha256']=='ee1093daad8a7aa4b1926a5cdcd762a57d7a6a7fb7b0a5e26051365548f11c36',
                        'wrong constructor quotation')
                pin_raw, = take('PINS_PIN_PARSE',name,extra=1)
            opened = None
            if binding.get('kind') == 'new_recursive_definition':
                opened, = take('PINS_HEAD',name,binding['head'],extra=1)
            generated = None
            if records[0][0] == 'PINS_RENAME':
                a,b,raw = take('PINS_RENAME',name,extra=3)
                fresh.append({'name':name,'from':a,'to':b,'raw':raw})
                generated = (a,b)
            left,right = [decode(x) for x in take(kind,name,'0','0',extra=2)]
            require(terms._public_term(left) == row['expected'] and terms._public_term(right) == row['actual'],
                    'audit bytes differ from runtime ' + name)
            terms._same(left,right,'non-alpha-equivalent term ' + name)
            if name == CONSTRUCTOR:
                require(not generated,'duplicate type renaming')
                mapping = compare(decode(pin_raw)['alpha'],right['alpha'],state['constants'][HEAD])
                require(audit['pin_parse']==dict(name=name,raw=pin_raw,mapping=mapping),'wrong type map')
            if left['hex'] != right['hex']:
                binders[key].append(name)
            if generated:
                original = decode(raw)['alpha']
                require(rename(original,a,b) == left['alpha'] and rename(left['alpha'],b,a) == original,
                        'generated type substitution is not reversible ' + name)
            if opened is not None:
                head = binding['head']
                tree = decode(opened,1)['alpha']
                if generated:
                    tree = rename(tree,*generated)
                require(recursive_body(tree,head,state['constants'][head]) == right['alpha'],
                        'recursive registration mismatch ' + name)
            if key == 'declarations':
                declarations[name] = right['hex']
    require(fresh == audit['renamings'] and len(fresh) == checked['renamings'], 'fresh type coverage')
    for name in plan['expected_type_witnesses']:
        raw, = take('PINS_WITNESS',name,'0','0',extra=1)
        witnesses[name] = decode(raw)['hex']
    require(not records and witnesses == audit['witnesses'] and len(witnesses) == checked['type_witnesses'] == 0,
            'witness coverage or trailing records')
    for kind in ('AXIOM','REWRITE'):
        require(middle['terms'][kind] == state['terms'][kind], 'changed ' + kind)
    require(state['terms']['DEFINITION'][60:] == middle['terms']['DEFINITION'],
            'changed pre-existing definition')
    delta = knot.check_delta(middle,state,plan,declarations,witnesses)
    require(delta == audit['registrations'] and delta['full_port_complete'] is False,
            'registration report differs from typed state')
    bodies = Counter(delta['declaration_bodies'].values())
    require(bodies == {'new_definition':49,'new_recursive_definition':11}
            and delta['new_types'] == checked['new_types'] == TYPES
            and len(delta['constructor_links']) == len(delta['bijections']) == len(delta['witnesses']) == 0
            and delta['new_constants'] == checked['new_constants'] == 60
            and delta['new_definitions'] == checked['new_definitions'] == 60,
            'unexpected registration counts')
    return dict(bodies=bodies, alpha_renamed_declarations=len(binders['declarations']),
                alpha_renamed_exports=len(binders['exports']), binder_changes=binders,
                generated_type_renamings=[r['name'] for r in fresh])


def main():
    prior,old_log=predecessor()
    checked,result,audit,plan,earlier,units,log=evidence(prior,old_log)
    middle,state,formulas=raw_review(old_log,log,earlier,units,audit)
    semantic=mathematical_review(middle,state,plan,audit,checked,formulas)
    out=dict(component_replay_accepted=True, mathematical_prefix_before=507,
             mathematical_sources_added=31, mathematical_prefix_after=538,
             full_port_complete=False, proof_acceptance=False, closed_exports=155,
             declarations=60, new_type_operators=0, type_witnesses=0,
             registered_units_after=643, registered_units_before=610,
             new_constants=60, new_basic_definitions=60, abbreviations=audit['abbreviations'],
             preserved_axioms=3, preserved_rewrites=34, snapshots=COUNTS, source_changes=0,
             pin_constructor=dict(name=CONSTRUCTOR,mapping=audit['pin_parse']['mapping'],
                                  raw_sha256=digest(terms.unhex(audit['pin_parse']['raw']))),
             commands=25, command_inputs=len(result['inputs']), **semantic,
             previous_review_sha256=OLD_HASH, review_sha256=sha(EVIDENCE/'checked-replay.json'),
             result_sha256=checked['result_sha256'], runtime_log_sha256=checked['runtime_log_sha256'],
             plan_sha256=PLAN_HASH, audit_sha256=checked['audit_sha256'])
    print(json.dumps(out,sort_keys=True,indent=2))


if __name__=='__main__':
    main()
