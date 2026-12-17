#!/usr/bin/env python3
"""Independent component review of contiguous HOL rows beginning at 198.

Run at the source revision of the build, after hol_knot_post.py --check
has written checked-replay.json. This script never launches a proof command.
It independently compares the source, protocol and receipts, reusing the
typed kernel-term decoder and the registration validators.
"""
import argparse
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
import hol_knot_after_sources as sources
import hol_knot_extension as ext
import hol_pins_exit
from hol_stage2_inductives import _type, _fun, _nested
from replay_hol_knot import terms, final_state, require, rename, recursive_body
from hol_knot_extension import knot

NATIVE = Path('/workspace/.proof-native')
PRIOR110 = NATIVE / 'hol-linux-knot-65-110-v9'
OLD110_REVIEW = 'd775b322fe72868d198c58700c7a61222982f52baf2eb07344ab9caf8e6f1cd1'
OLD110 = 'a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9'
PRIOR166 = NATIVE/'hol-rows-111-166-v8'
OLD166_REVIEW = 'ace94d03b6b4fd32c3932f9b538289f614dc80abaaa5d2aa64fb4ae89fbe193c'
OLD166 = '8e91b39bb52c303eba1396aed8ce5109a92756a958764db0f1b052b6206dea5d'
PRIOR = NATIVE/'hol-rows-167-197-v1'
OLD = CLOUD/'evidence'/PRIOR.name/'component-review.json'
OLD_HASH = '7c644ac3342e18ccfbce4bb5ef418ab5fb51cedafc31dfb98e8edba5ddb67452'
OLD_RESULT = 'cb7287bd77aded3dd06820bf6d632b49c5901aa2b51948050818a8493d47ad42'
OLD_LOG = '8f76f9cc3422c332b48881fa79af1e4dbb24cc7e5a9a0eaa034050e479e05a64'
OLD_BOOT = 'cf791ea90c15d5d6362b4335ba0407ba2e57c5bc500987ba926666b08062889a'
ORIGINS = dict(knot166_review_sha256=OLD166_REVIEW, knot110_result_sha256=OLD110, knot166_result_sha256=OLD166,
               knot197_result_sha256=OLD_RESULT, knot197_review_sha256=OLD_HASH)
AUDITOR, TERMINAL = 'Native_post_export_audit', 'Native_post_end'
DIRECT = {220: 'Source_argument_point.SOURCE_RED_ARGUMENT_NONPOINT',
          223: 'Source_nat_knot_reduction.SOURCE_NAT_KNOT_RUN_SOUND',
          225: 'Source_argument_certified.SOURCE_RED_ARGUMENT_CERTIFIED',
          235: 'Source_quot_knot_reduction.SOURCE_QUOT_LIFT_KNOT_RUN_SOUND'}
BASE = (3,2394,34,82,2552)
QUOTED = knot.sources.QUOTED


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


def encode_json(obj):
    return (json.dumps(obj,indent=2,sort_keys=True)+'\n').encode()


def after_counts(plan):
    decls = len(plan['expected_exact_declaration_bindings'])
    # Row 534 introduces a single datatype with one constructor, its model,
    # and two bijection constants. Only model and constructor add definitions.
    n = int(plan['last'] >= 534)
    return 3, BASE[1]+decls+2*n, 34, 82+n, BASE[4]+decls+4*n


def visibility(row, text, vis):
    """Check the five ambiguous provider choices independently of the selector."""
    u,order = row['unit'],row['order']
    opens = vis['candidate_additional_opens']
    require(not vis['unresolved'] and set(opens)<=set(row['dependency_units']),'wrong opens '+u)
    choice = vis.get('resolution')
    if order in (198,372,386,391):
        symbol = 'SOURCE_CHECK_CONSTANT_UNIT'
        chosen, other = 'Source_trust_stage','Source_block_formers'
        def statement(unit):
            src = (CLOUD.parents[1]/'hol-light'/(unit.lower()+'.ml')).read_text()
            quote, = [m[3] for m in QUOTED.finditer(src) if m[1]==symbol and m[2].startswith('prove')]
            return quote
        require(chosen in opens and other not in opens and statement(chosen)==statement(other)
                and 'SOURCE_CHECK_OPAQUE_STAGE_RUN' in text,'wrong shared provider')
    elif order==208:
        symbol = 'SOURCE_READ_CTOR_NO_HOLES'
        chosen, other = 'Source_constructor_reading_parts','Source_hole_telescope'
        require(u==chosen and other in opens and text.index('let '+symbol) <
                text.index('let source_constructor_reading_parts_theorems') < text.rindex(symbol),
                'unexpected theorem shadowing')
    else:
        require(choice is None,'unreviewed collision '+u)
        return
    require((choice['symbol'],choice['chosen'],choice['other'])==(symbol,chosen,other),
            'wrong conflict record '+u)


def source_review(plan, files):
    """Check the order, unchanged source bytes, every quotation and original export array."""
    rows,last = plan['ordered_sources'],plan['last']
    frozen = read(sources.PLAN,'aee92daa2b854e9c0c8f1218bd8cf7ea224ab9422ffe10e081ee3a03b3cdcdf5')
    require(plan['first']==198 and 198<=last<=567 and not plan['expected_abbreviations']
            and [r['order'] for r in rows]==list(range(198,last+1)),'wrong source range')
    quotes = {}
    for table,key in [('expected_exact_exports','expected_exports'),
                      ('expected_exact_declaration_bindings','declaration_bindings')]:
        entries = plan[table]
        roster = [n for r in rows for n in r[key]]
        require(len(entries)==len(set(roster)) and [x['name'] for x in entries]==roster,
                'wrong coverage '+table)
        for item in entries:
            require('historical_quotation' not in item and item['name'] not in quotes
                    and digest(item['quotation'].encode())==item['quotation_sha256'],'changed quotation')
            quotes[item['name']]=item
    for r,ref in zip(rows,frozen['ordered_units'][197:last],strict=True):
        u,spec = r['unit'],r['source']
        require(u==ref['unit'] and r['original_export_arrays']==ref['export_arrays']
                and r['dependency_units']==ref['dependency_units'] and spec['path']==ref['host_source'],
                'changed source identity '+u)
        original = knot.sources.local(spec['path']).read_bytes()
        require(digest(original)==spec['sha256']==spec['historical_sha256']==ref['host_source_sha256']
                and original==files[u.lower()+'.ml'],'changed source '+u)
        text = original.decode('ascii')
        visibility(r,text,plan['interface_plan']['source_visibility_candidates'][u])
        expected_types = [t for t in plan['expected_type_bindings'] if t['unit']==u]
        require(r['type_bindings']==[t['name'] for t in expected_types]
                and knot.sources.DATATYPE.findall(text)==
                [(t['name']+'_INDUCT',t['name']+'_RECURSION',t['quotation']) for t in expected_types]
                and not re.search(r'\b(?:new|remove)_type_abbrev\b',text),'unexpected type change '+u)
        seen = []
        for q in QUOTED.finditer(text):
            name = u+'.'+q[1]
            row = quotes[name]
            require(q[3]==row['quotation'] and q[1]==row['local_name'] and row['unit']==u
                    and (q[2].startswith('prove') if name in r['expected_exports']
                         else q[2].split()[0]==row['kind']),'wrong quoted binding '+name)
            seen.append(name)
        require(Counter(seen)==Counter(r['expected_exports']+r['declaration_bindings']),
                'missing declaration or proof '+u)
        if r['order'] in DIRECT:
            name = DIRECT[r['order']]
            local = name.split('.')[1]
            require(not r['original_export_arrays'] and r['expected_exports']==seen==[name]
                    and quotes[name]['export_array'] is None and text.count('if hyp '+local+'<>[]')==1,
                    'wrong singleton export '+u)
            continue
        array, = r['original_export_arrays']
        require(array['textual_name_value_identity'] and [u+'.'+n for n in array['named_exports']]
                ==r['expected_exports'],'wrong export list '+u)
        body, = re.findall(r'^let\s+'+re.escape(array['array'])+r'\s*=\s*\[([^\]]*)\]\s*;;',text,re.M)
        require(';'.join('"'+n+'",'+n for n in array['named_exports'])==
                re.sub(r'\s','',body).strip(';'),'array differs '+u)


def observer(plan):
    """Expand the authenticated original template directly, including singleton exports."""
    template = CLOUD/'hol_knot_audit.ml.in'
    require(sha(template)=='8530da97c40168fa2bc4bab7307b615f0d08fe93b8b9b049f93570eb8fc81241',
            'changed audit template')
    text = template.read_text().replace('KNOT_', 'POST_')
    expected,arrays,decls,witnesses = [],[],[],[]
    for item in plan['expected_exact_exports']:
        expected.append('("%s", %s)'%(item['name'],json.dumps(item['quotation'])))
    for row in plan['ordered_sources']:
        u = row['unit']
        if row['order'] in DIRECT:
            name = DIRECT[row['order']]
            arrays.append('[("%s", %s)]'%(name,name))
        else:
            [array] = row['original_export_arrays']
            arrays.append('List.map (fun (n,th) -> "%s." ^ n,th) %s.%s'%(u,u,array['array']))
    for item in plan['expected_exact_declaration_bindings']:
        name = item['name']
        head = item['head'] if item['kind']=='new_recursive_definition' else ''
        decls.append('("%s", "%s", %s, %s)'%(name,head,json.dumps(item['quotation']),name))
    for name in plan['expected_type_witnesses']:
        witnesses.append('("%s", %s)'%(name,name))
    for marker,items in zip(('EXPECTED','ARRAYS','DECLARATIONS','WITNESSES'),
                            (expected,arrays,decls,witnesses),strict=True):
        text = text.replace('@@'+marker+'@@',';\n'.join(items))
    return text.encode()


def bootstrap(units):
    """Derive a fresh continuation from the approved preceding raw bootstrap."""
    base = (PRIOR/ext.BOOT).read_bytes()
    require(digest(base)==OLD_BOOT,'changed preceding bootstrap')
    marker = b'\nlet checked_abbrevs phase ='
    require(base.count(marker)==1,'wrong monitor count')
    block = base[base.index(marker):]
    before,after = block.split(b'(Dynlink.all_units ()) [')
    _,tail = after.split(b']);',1)
    require(tail==b'\n  emit_state "PINS"\n','unexpected terminal')
    names = ';'.join(map(json.dumps,units)).encode()
    return (base + before.replace(b'PINS_',b'POST_').replace(b'pins registry',b'post registry')
            + b'(Dynlink.all_units ()) ['+names+b']);\n  emit_state "POST"\n')


def recipe(prior,last):
    earlier = prior['baseline_units']+prior['loaded_units']
    plan = sources.select(198,last,earlier)
    files,units,opens = {},[],{}
    for r in plan['ordered_sources']:
        unit = r['unit']
        units.append(unit)
        files[unit.lower()+'.ml'] = knot.sources.local(r['source']['path']).read_bytes()
        opens[unit] = plan['interface_plan']['source_visibility_candidates'][unit]['candidate_additional_opens']
    source_review(plan,files)
    units.extend([AUDITOR,TERMINAL])
    require(len(set(u.lower() for u in earlier+units))==len(earlier)+len(units),'repeated unit')
    files.update({ext.BOOT:bootstrap(units), AUDITOR.lower()+'.ml':observer(plan),
                  TERMINAL.lower()+'.ml':b'let () = print_endline "POST_END"\n',
                  'knot-plan.json':encode_json(plan)})
    return plan,files,units,opens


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


def schedule(prior,units,opens,build):
    old=prior['commands']
    def move(xs):
        return [str(x).replace(str(PRIOR),str(build)) for x in xs]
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
        outputs={str(build/(u.lower()+x)) for u in names for x in ('.cmi','.cmo')}
        jobs.append((label,prefix+args,outputs))
    jobs.extend(map(fixed,[-3,-2,-1]))
    return jobs


DRIVERS = {
    'hol_knot_post.py':'b375ea8ed45651c0f686663527a92924c980027e7ed809c7c331df9cdaf47884',
    'hol_knot_post_pins.py':'e4657aec7988b5c63fbceb318f616b285f9fe0cd6ab8dca04f3c0c8776dcf4cb',
    'hol_post_exit.py':'6f63596c4792dc4b442052afabea42465438fc8f8258e2be908ff731bfd3e830',
}
THROUGH = ['--through110',str(PRIOR110),OLD110,'--through166',str(PRIOR166),OLD166]


def exit_status(monitor,argv,digest):
    end = monitor.verify([sys.executable,'-B','-u',*argv,'--execute'])
    require(end['wait_status']==end['exit_code']==0 and end['signal'] is None
            and end['result_sha256']==digest,'bad exit or changed replay result')


def predecessor():
    os.chdir(CLOUD.parents[1])
    old110 = read(CLOUD/'evidence'/PRIOR110.name/'component-review.json',OLD110_REVIEW)
    old166 = read(CLOUD/'evidence'/PRIOR166.name/'component-review.json',OLD166_REVIEW)
    old197 = read(OLD,OLD_HASH)
    require(old166['previous_review_sha256']==OLD110_REVIEW and
            old197['previous_review_sha256']==OLD166_REVIEW,'broken review chain')
    for rev,h,through in [(old110,OLD110,451),(old166,OLD166,507),(old197,OLD_RESULT,538)]:
        flags(rev)
        require(rev['component_replay_accepted'] is True and rev['result_sha256']==h and
                rev['mathematical_prefix_after']==through,'incomplete predecessor')
    prior = read(PRIOR/'knot-result.json',OLD_RESULT)
    checked = read(OLD.with_name('checked-replay.json'),old197['review_sha256'])
    flags(prior,checked)
    require(checked['audit_reproduced'] is True and checked['result_sha256']==OLD_RESULT
            and prior['audit_sha256']==checked['audit_sha256']==old197['audit_sha256']
            and checked['runtime_log_sha256']==OLD_LOG and len(prior['inputs'])==3546
            and len(prior['baseline_units'])==428 and len(prior['loaded_units'])==215
            and old197['registered_units_after']==643,'wrong predecessor')
    exit_status(hol_pins_exit,['verification/cloud/hol_knot_pins.py','--build',str(PRIOR),*THROUGH,
                               '--review-sha256',OLD166_REVIEW,'--last','197'],OLD_RESULT)
    return prior,receipts(PRIOR,prior,checked,25)


def inventory(prior,old_log,build,plan,files):
    """Rebase the authenticated predecessor manifest and derive every new input."""
    old = prior['inputs']
    expected = {}
    def put(path,h):
        require(expected.setdefault(str(path),h)==h,'conflicting input '+str(path))
    for path,h in old.items():
        k = Path(path)
        if k.parent!=PRIOR:
            put(k,h)
        elif k.suffix=='.ml' and k.name!=ext.BOOT:
            put(build/k.name,h)
    for i,u in enumerate(prior['loaded_units']):
        for suffix in ('.cmi','.cmo'):
            f = u.lower()+suffix
            put(build/f,old[str(PRIOR/f)])
            if i>=182:  # The final 33 object pairs first appeared at row 197.
                put(PRIOR/f,old[str(PRIOR/f)])
    for k,h in plan['inputs'].items():
        put(k,h)
    for f,h in DRIVERS.items():
        require(sha(CLOUD/f)==h,'different source '+f)
        put(CLOUD/f,h)
    put(PRIOR/'knot-result.json',OLD_RESULT)
    put(PRIOR/'knot-audit.json',prior['audit_sha256'])
    put(old_log,OLD_LOG)
    put(OLD,OLD_HASH)
    for name in ('checked-replay.json','driver-start.json','driver-exit.json',
                 'launch-tool-return.json','terminal-tool-return.json','driver.log'):
        p = OLD.with_name(name)
        put(p,sha(p))
    for name,data in files.items():
        put(build/name,digest(data))
    return expected


def verify_evidence(prior,earlier,build,plan,files,units,jobs,expected):
    import hol_post_exit
    folder = CLOUD/'evidence'/build.name
    last = plan['last']
    checked = read(folder/'checked-replay.json')
    result = read(build/'knot-result.json',checked['result_sha256'])
    audit = read(build/'knot-audit.json',checked['audit_sha256'])
    require(set(audit)=={'exports','declarations','renamings','witnesses','registrations',
                         'abbreviations','proof_acceptance','full_port_complete'},'unknown audit fields')
    flags(checked,result,audit,plan)
    exit_status(hol_post_exit,['verification/cloud/hol_knot_post.py','--build',str(build),*THROUGH,
                '--through197',str(PRIOR),OLD_RESULT,'--review-sha256',OLD_HASH,'--last',str(last)],
                checked['result_sha256'])
    require(all((x['first'],x['last'])==(198,last) and all(x[k]==h for k,h in ORIGINS.items())
                for x in (checked,result)) and result['status']=='knot_mathematical_replay_passed_pending_review'
            and 'exception' not in result and checked['audit_reproduced'] is True
            and checked['plan_sha256']==digest(files['knot-plan.json'])
            and checked['audit_sha256']==result['audit_sha256']
            and prior['stage3_review_sha256']==result['stage3_review_sha256'],'wrong replay')
    require(checked['sources']==last-197 and checked['registered_units']==len(earlier)+len(units)
            and prior['baseline_units']==result['baseline_units']
            and result['loaded_units']==prior['loaded_units']+units,'wrong source inventory')
    for name,data in files.items():
        require(not (build/name).is_symlink() and (build/name).read_bytes()==data,'wrong staged file '+name)
    for want,job in zip(jobs,result['commands'],strict=True):
        require(want==(job['label'],job['command'],set(job['outputs']))
                and not expected.keys()&job['outputs'].keys(),'wrong job '+want[0])
        expected.update(job['outputs'])
    require(expected==result['inputs'],'unexpected replay input or output')
    log = receipts(build,result,checked,len(jobs))
    return checked,result,audit,log


def protocol(path):
    """Compare full inherited protocol, including every earlier HABS and PINS row."""
    prefixes = ext.PROTOCOL+('PINS_','HABS_','POST_')
    phase = None
    with path.open('rb') as f:
        for raw in f:
            line = raw.decode()
            require(line.endswith('\n') and line.splitlines()==[line[:-1]] and not any(x in line for x in
                    ('\r','\0','Fatal error:','Exception:','Error in included file')),'bad raw log')
            line = line[:-1]
            if phase=='PINS' and line=='POST_BEGIN':
                phase = None
            if line.startswith(('CLOUD_STAGE2_STATE_TERM\tPINS\t','CLOUD_STAGE2_STATE_TERM\tPOST\t')):
                phase = line.split('\t',2)[1]
            require(phase is None or line.startswith('CLOUD_STAGE2_STATE_'),'interrupted terminal state')
            if line.startswith(prefixes):
                yield line


def raw_review(old_log,log,prior,units,audit,plan):
    counts = dict(PINS=BASE,POST=after_counts(plan))
    with old_log.open('rb') as f, log.open('rb') as g:
        require(ext.s2.prefix_digest(f)==ext.s2.prefix_digest(g),'changed HOL prefix')
    now=protocol(log)
    old_rows=[]
    for old in protocol(old_log):
        require(next(now)==old,'changed predecessor protocol')
        if old.startswith('CLOUD_STAGE2_STATE_') and old.split('\t',2)[1]=='PINS':
            old_rows.append(old)
    def snapshot(rows,phase):
        require(rows[-1].split('\t')[2:]==list(map(str,counts[phase])),'wrong registry size')
        return final_state(rows,phase)
    middle=snapshot(old_rows,'PINS')
    old_rows.clear()
    require(next(now)=='POST_BEGIN','missing continuation')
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
    table['nat_pin_set']=pin
    abbreviations('BEFORE')
    formulas=deque()
    seen=list(prior)
    for u in units:
        require(next(now)=='POST_LOADING\t'+u,'wrong load '+u)
        if u==AUDITOR:
            for line in now:
                if line=='POST_COMPLETE':
                    break
                formulas.append(line.split('\t'))
        if u==TERMINAL:
            require(next(now)=='POST_END','wrong terminal')
        abbreviations(u)
        seen.append(u)
        require(next(now).split('\t')==['POST_UNITS',u,*sorted(seen)],'wrong registry '+u)
    state=snapshot(list(now),'POST')
    require(all('nat_pin_set' not in x['types'] for x in (state,middle)) and
            audit['abbreviations']==dict(snapshots=len(units)+1,added=[],final_names=sorted(table),
                                         full_port_complete=False),'wrong abbreviation audit')
    constants=state['constants']
    require(constants['source_natPin_toolchain']==_fun(pin,seq('num')),'wrong toolchain projection')
    for op in ('div','mod','gcd','land','lor','xor','shiftLeft','shiftRight'):
        for suffix,ty in zip(('Pin','Proofs','TypePins'),fields,strict=True):
            require(constants['source_natPin_'+op+suffix]==_fun(pin,ty),'wrong accessor')
    for suffix,ty in zip(('DeclPin','CertProofs','TypePins'),fields,strict=True):
        require(constants['source_divMod'+suffix]==_fun(pin,name,ty),'wrong selector')
    return middle,state,formulas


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
    n = int(plan['last']>=534)
    number = len(plan['expected_exact_declaration_bindings'])
    for key, kind, table in (('exports','POST_EXPORT','expected_exact_exports'),
                                    ('declarations','POST_DECLARATION','expected_exact_declaration_bindings')):
        require(len(audit[key]) == len(plan[table]) == checked[key], 'wrong coverage ' + key)
        binders[key] = []
        for binding, row in zip(plan[table],audit[key],strict=True):
            name = binding['name']
            require(name == row['name'] and row['quotation_sha256'] == binding['quotation_sha256'],
                    'wrong proposition identity ' + name)
            opened = None
            if binding.get('kind') == 'new_recursive_definition':
                opened, = take('POST_HEAD',name,binding['head'],extra=1)
            generated = None
            if records[0][0] == 'POST_RENAME':
                a,b,raw = take('POST_RENAME',name,extra=3)
                fresh.append({'name':name,'from':a,'to':b,'raw':raw})
                generated = (a,b)
            left,right = [decode(x) for x in take(kind,name,'0','0',extra=2)]
            require(terms._public_term(left) == row['expected'] and terms._public_term(right) == row['actual'],
                    'audit bytes differ from runtime ' + name)
            terms._same(left,right,'non-alpha-equivalent term ' + name)
            if left['hex'] != right['hex']:
                binders[key].append(name)
            if generated:
                original = decode(raw)['alpha']
                require(rename(original,a,b) == left['alpha'] and rename(right['alpha'],b,a) == original,
                        'generated type substitution is not reversible ' + name)
            if opened is not None:
                head = binding['head']
                tree = decode(opened,1)['alpha']
                if generated:
                    original = tree
                    tree = rename(original,*generated)
                    require(rename(tree,*reversed(generated)) == original,'irreversible recursive parse')
                require(recursive_body(tree,head,state['constants'][head]) == right['alpha'],
                        'recursive registration mismatch ' + name)
            if key == 'declarations':
                declarations[name] = right['hex']
    require(fresh == audit['renamings'] and len(fresh) == checked['renamings'], 'fresh type coverage')
    for name in plan['expected_type_witnesses']:
        raw, = take('POST_WITNESS',name,'0','0',extra=1)
        witnesses[name] = decode(raw)['hex']
    require(not records and witnesses == audit['witnesses'] and len(witnesses) == checked['type_witnesses'] == 2*n,
            'witness coverage or trailing records')
    for kind in ('AXIOM','REWRITE'):
        require(middle['terms'][kind] == state['terms'][kind], 'changed ' + kind)
    require(state['terms']['DEFINITION'][number+2*n:] == middle['terms']['DEFINITION'],
            'changed pre-existing definition')
    delta = knot.check_delta(middle,state,plan,declarations,witnesses)
    require(delta == audit['registrations'] and delta['full_port_complete'] is False,
            'registration report differs from typed state')
    bodies = Counter(delta['declaration_bodies'].values())
    require(bodies == Counter(x['kind'] for x in plan['expected_exact_declaration_bindings'])
            and delta['new_types'] == checked['new_types'] == ({'source_lfp_datum':0} if n else {})
            and len(delta['constructor_links']) == n and len(delta['bijections']) == len(delta['witnesses']) == 2*n
            and delta['new_constants'] == checked['new_constants'] == number+4*n
            and delta['new_definitions'] == checked['new_definitions'] == number+2*n,
            'unexpected registration counts')
    return dict(bodies=bodies, alpha_renamed_declarations=len(binders['declarations']),
                alpha_renamed_exports=len(binders['exports']), binder_changes=binders,
                generated_type_renamings=[r['name'] for r in fresh])


def main():
    parser = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--last',type=int,default=286)
    parser.add_argument('--version',type=int,default=1)
    parser.add_argument('--offline',action='store_true',
                        help='Check only predecessor evidence and expected recipe, without a new result.')
    args = parser.parse_args()
    require(198<=args.last<=567 and args.version>=1,'invalid review selection')
    build = NATIVE/f'hol-rows-198-{args.last}-v{args.version}'
    folder = CLOUD/'evidence'/build.name
    require(HERE.parent.name!='evidence' or HERE==folder,'wrong evidence directory')
    prior,old_log = predecessor()
    earlier = prior['baseline_units']+prior['loaded_units']
    plan,files,units,opens = recipe(prior,args.last)
    jobs = schedule(prior,units,opens,build)
    expected = inventory(prior,old_log,build,plan,files)
    common = dict(first=198,last=args.last,commands=len(jobs),previous_review_sha256=OLD_HASH,
                  full_port_complete=False,proof_acceptance=False,
                  plan_sha256=digest(files['knot-plan.json']),bootstrap_sha256=digest(files[ext.BOOT]),
                  observer_sha256=digest(files[AUDITOR.lower()+'.ml']))
    if args.last==286:
        require(common['plan_sha256']=='e70b3120a5ac59d07e43e1f77af69b52caf337cb52189ce0e30a571e892075e0'
                and common['bootstrap_sha256']=='2d5842330fbb10cb84b11ac30613158cbf8f0a2e1a2a7d408c0156426472a872'
                and common['observer_sha256']=='9c237b100e39a5996787022908c69964dba53a33820e4f1f8058a706aeea8182'
                and len(jobs)==83 and len(expected)==3868,'wrong row 286 recipe')
    if args.offline:
        print(json.dumps(dict(**common,component_replay_accepted=False,preview_only=True,
                   expected_sources=len(units)-2,expected_exports=len(plan['expected_exact_exports']),
                   expected_declarations=len(plan['expected_exact_declaration_bindings']),
                   expected_registered_units=len(earlier)+len(units),expected_state=after_counts(plan),
                   expected_inputs=len(expected)+sum(len(job[2]) for job in jobs)),
                   sort_keys=True,indent=2))
        return
    checked,result,audit,log = verify_evidence(prior,earlier,build,plan,files,units,jobs,expected)
    middle,state,formulas = raw_review(old_log,log,earlier,units,audit,plan)
    semantic = mathematical_review(middle,state,plan,audit,checked,formulas)
    out = dict(component_replay_accepted=True, mathematical_prefix_before=538,
               mathematical_sources_added=checked['sources'], mathematical_prefix_after=538+checked['sources'],
               closed_exports=checked['exports'], declarations=checked['declarations'],
               new_type_operators=len(checked['new_types']), type_witnesses=checked['type_witnesses'],
               registered_units_after=checked['registered_units'], registered_units_before=643,
               new_constants=checked['new_constants'], new_basic_definitions=checked['new_definitions'],
               abbreviations=audit['abbreviations'], singleton_exports=[v for k,v in DIRECT.items() if k<=args.last],
               preserved_axioms=3, preserved_rewrites=34, snapshots=dict(PINS=BASE,POST=after_counts(plan)),
               source_changes=0, command_inputs=len(result['inputs']), **semantic, **common,
               review_sha256=sha(folder/'checked-replay.json'), result_sha256=checked['result_sha256'],
               runtime_log_sha256=checked['runtime_log_sha256'], audit_sha256=checked['audit_sha256'])
    print(json.dumps(out,sort_keys=True,indent=2))


if __name__=='__main__':
    main()
