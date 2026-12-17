#!/usr/bin/env python3
"""Independent component review of contiguous HOL rows beginning at 287.

Run at the source revision of the build, after hol_knot_nat.py --check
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
import hol_post_exit
from hol_stage2_inductives import _type, _fun, _nested
from replay_hol_knot import terms, final_state, require, rename
from hol_knot_extension import knot

NATIVE = Path('/workspace/.proof-native')
PRIOR110 = NATIVE / 'hol-linux-knot-65-110-v9'
OLD110_REVIEW = 'd775b322fe72868d198c58700c7a61222982f52baf2eb07344ab9caf8e6f1cd1'
OLD110 = 'a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9'
PRIOR166 = NATIVE/'hol-rows-111-166-v8'
OLD166_REVIEW = 'ace94d03b6b4fd32c3932f9b538289f614dc80abaaa5d2aa64fb4ae89fbe193c'
OLD166 = '8e91b39bb52c303eba1396aed8ce5109a92756a958764db0f1b052b6206dea5d'
PRIOR197 = NATIVE/'hol-rows-167-197-v1'
OLD197_REVIEW = '7c644ac3342e18ccfbce4bb5ef418ab5fb51cedafc31dfb98e8edba5ddb67452'
OLD197 = 'cb7287bd77aded3dd06820bf6d632b49c5901aa2b51948050818a8493d47ad42'
# Set only after the real preceding replay and independent review have passed.
RESULT286 = '393bc17bfa040b60ead8c8c66f15d27a26a32aeabd54d6f59d3fb0788c6e8997'
REV286 = 'f8637596fc496b45974422ce1f9b0b02519484aee84f5c1fd14484c96c0ee418'
PRIOR = NATIVE/'hol-rows-198-286-v1'
OLD = CLOUD/'evidence'/PRIOR.name/'component-review.json'
OLD_PLAN = 'e70b3120a5ac59d07e43e1f77af69b52caf337cb52189ce0e30a571e892075e0'
OLD_BOOT = '2d5842330fbb10cb84b11ac30613158cbf8f0a2e1a2a7d408c0156426472a872'
PLAN355 = '663fa57738ea6107ef95741a8879d26f831a961568d2b1f4e9c588faeed6f657'
OBSERVER355 = 'b9133e08ea9c23f9cc3b2727118ba390dea39f4be250cec746e847eb60749910'
CONTROL355 = '54897e4a766ce5c0a88d999f29d3aa1a5967a806d6f8bade3d5e14fb7772ac63'
BASE = (3,2423,34,82,2581)
AUDITOR, TERMINAL = 'Native_nat_export_audit','Native_nat_end'
QUOTED = knot.sources.QUOTED
OP1, OP2 = ('Source_nat_recurrence.SOURCE_NAT_OP1','Source_nat_recurrence.SOURCE_NAT_OP2')
EQUATIONS = {
    OP1: ('source_natOp1','source_natOp1 app value c x=app(value c)x'),
    OP2: ('source_natOp2','source_natOp2 app value c x y=app(source_natOp1 app value c x)y'),
}
PRIOR_ORIGINS = dict(knot110_result_sha256=OLD110,knot166_result_sha256=OLD166,
                     knot166_review_sha256=OLD166_REVIEW,knot197_result_sha256=OLD197,
                     knot197_review_sha256=OLD197_REVIEW)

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
    return 3, BASE[1]+decls, 34, 82, BASE[4]+decls


def operation_bindings(plan):
    decls = plan['expected_exact_declaration_bindings']
    require([r['name'] for r in decls[:2]] == list(EQUATIONS)
            and all(r['kind']=='new_definition' for r in decls),'unexpected declarations')
    for item in decls[:2]:
        head,quote = EQUATIONS[item['name']]
        require(item['head']==head and item['quotation']==quote
                and item['quotation_sha256']==digest(quote.encode()),'changed natural equation')


def source_review(plan, files):
    """Check the order, unchanged source bytes, every quotation and original export array."""
    rows,last = plan['ordered_sources'],plan['last']
    frozen = read(sources.PLAN,'aee92daa2b854e9c0c8f1218bd8cf7ea224ab9422ffe10e081ee3a03b3cdcdf5')
    require(plan['first']==287 and 287<=last<=355 and not plan['expected_abbreviations']
            and [r['order'] for r in rows]==list(range(287,last+1)),'wrong source range')
    operation_bindings(plan)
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
    for r,ref in zip(rows,frozen['ordered_units'][286:last],strict=True):
        u,spec = r['unit'],r['source']
        require(u==ref['unit'] and r['original_export_arrays']==ref['export_arrays']
                and r['dependency_units']==ref['dependency_units'] and spec['path']==ref['host_source'],
                'changed source identity '+u)
        original = knot.sources.local(spec['path']).read_bytes()
        require(digest(original)==spec['sha256']==spec['historical_sha256']==ref['host_source_sha256']
                and original==files[u.lower()+'.ml'],'changed source '+u)
        text = original.decode('ascii')
        vis = plan['interface_plan']['source_visibility_candidates'][u]
        require(not vis['unresolved'] and 'resolution' not in vis
                and set(vis['candidate_additional_opens'])<=set(r['dependency_units']),'wrong opens '+u)
        require(not (plan['expected_type_bindings'] or plan['expected_type_witnesses'] or r['type_bindings']
                     or knot.sources.DATATYPE.findall(text) or re.search(r'\b(?:new|remove)_type_abbrev\b',text)),
                'unexpected type change '+u)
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
        array, = r['original_export_arrays']
        require(array['textual_name_value_identity'] and [u+'.'+n for n in array['named_exports']]
                ==r['expected_exports'],'wrong export list '+u)
        body, = re.findall(r'^let\s+'+re.escape(array['array'])+r'\s*=\s*\[([^\]]*)\]\s*;;',text,re.M)
        require(';'.join('"'+n+'",'+n for n in array['named_exports'])==
                re.sub(r'\s','',body).strip(';'),'array differs '+u)


def observer(plan):
    """Expand the authenticated original template directly."""
    template = CLOUD/'hol_knot_audit.ml.in'
    require(sha(template)=='8530da97c40168fa2bc4bab7307b615f0d08fe93b8b9b049f93570eb8fc81241',
            'changed audit template')
    text = template.read_text().replace('KNOT_', 'NAT_')
    # Recover the precise, authenticated OCaml branch without importing the
    # production renderer, operation verifier or replay segment.
    branch, = re.findall("BRANCH = r'''(.*?)'''",(CLOUD/'hol_knot_multi_types.py').read_text(),re.S)
    branch = branch.replace('NEXT_MULTI_PARSE','NAT_MULTI_PARSE')
    require(digest(branch.encode())=='d3445cff15c835066dd68874c88489b69745395e6d890285d5002b1f4a351016',
            'changed operation observer')
    table = ('let multi_types = [\n  ("'+OP1+'",("source_natOp1",4));\n'
             '  ("'+OP2+'",("source_natOp2",3))]\n\n')
    text = text.replace('let check kind name parsed th =',table+'let check kind name parsed th =')
    check = '    if aconv parsed actual then parsed else'
    text = text.replace(check,branch+check)
    expected,arrays,decls,witnesses = [],[],[],[]
    for item in plan['expected_exact_exports']:
        expected.append('("%s", %s)'%(item['name'],json.dumps(item['quotation'])))
    for row in plan['ordered_sources']:
        u = row['unit']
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


def continuation(units):
    """Derive the new monitor independently from a frozen source fragment."""
    import ast
    def literal(path,name):
        tree = ast.parse((CLOUD/path).read_bytes())
        node, = [n for n in tree.body if isinstance(n, ast.Assign) and len(n.targets)==1
                 and isinstance(n.targets[0],ast.Name) and n.targets[0].id==name]
        return ast.literal_eval(node.value)
    block = literal('replay_hol_stage3.py','CONTINUE').replace('stage 3','nat').replace('STAGE3_','NAT_')
    block = block.replace('  let load seen name =','  checked_abbrevs "BEFORE";\n  let load seen name =')
    loc = '    Printf.printf "NAT_UNITS'
    block = block.replace(loc,'    checked_abbrevs name;\n'+loc)
    block = block.replace('emit_state "TERMINAL"','emit_state "NAT"')
    block = block.replace('@@LOADS@@',';'.join(map(json.dumps,units)))
    return (literal('hol_knot_abbrevs.py','MONITOR')+block).encode()


def recipe(earlier,last):
    plan = sources.select(287,last,earlier)
    files,units,opens = {},[],{}
    for r in plan['ordered_sources']:
        unit = r['unit']
        units.append(unit)
        files[unit.lower()+'.ml'] = knot.sources.local(r['source']['path']).read_bytes()
        opens[unit] = plan['interface_plan']['source_visibility_candidates'][unit]['candidate_additional_opens']
    source_review(plan,files)
    units.extend([AUDITOR,TERMINAL])
    require(len(set(u.lower() for u in earlier+units))==len(earlier)+len(units),'repeated unit')
    files.update({AUDITOR.lower()+'.ml':observer(plan),
                  TERMINAL.lower()+'.ml':b'let () = print_endline "NAT_END"\n',
                  'knot-plan.json':encode_json(plan)})
    control = continuation(units)
    if last==355:
        require(digest(files['knot-plan.json'])==PLAN355 and digest(control)==CONTROL355
                and digest(files[AUDITOR.lower()+'.ml'])==OBSERVER355,'wrong row 355 controls')
    return plan,files,units,opens,control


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
    'hol_knot_nat_ops.py':'d6c957dc93afd12bab46d5f0008066dee6530a4897269f6b75bbd1178b8a8805',
    'hol_knot_nat_segment.py':'02bbd5cb49122f09ec54d79f9a4d62958cfad4c70eadd951a82ef0d880a8ba68',
    'hol_nat_exit.py':'d543b8693f6a1f64f29668ea92c8fcef95c63731b18b8205c1b7657b96297b6a',
}
THROUGH = ['--through110',str(PRIOR110),OLD110,'--through166',str(PRIOR166),OLD166,
           '--through197',str(PRIOR197),OLD197]


def driver_hash(data):
    """Match the exact draft with only two reviewed SHA-256 assignments populated."""
    source = data.decode()
    for name,pin in (('RESULT286',RESULT286),('REV286',REV286)):
        require(isinstance(pin,str) and re.fullmatch('[0-9a-f]{64}',pin),'missing '+name)
        pattern = '^'+name+r""" = (['"])"""+pin+r"""\1$"""
        source,count = re.subn(pattern,name+' = None',source,flags=re.M)
        require(count==1,'different driver pin '+name)
    require(digest(source.encode())=='6f2ed345140a87ba697b86dd5677d600f99682fa49a06ecd415784af5e6e7f17',
            'unexpected NAT driver change')
    return digest(data)


def exit_status(monitor,argv,digest):
    end = monitor.verify([sys.executable,'-B','-u',*argv,'--execute'])
    require(end['wait_status']==end['exit_code']==0 and end['signal'] is None
            and end['result_sha256']==digest,'bad exit or changed replay result')


def predecessor():
    driver_hash((CLOUD/"hol_knot_nat.py").read_bytes())
    os.chdir(CLOUD.parents[1])
    old110 = read(CLOUD/'evidence'/PRIOR110.name/'component-review.json',OLD110_REVIEW)
    old166 = read(CLOUD/'evidence'/PRIOR166.name/'component-review.json',OLD166_REVIEW)
    old197 = read(CLOUD/'evidence'/PRIOR197.name/'component-review.json',OLD197_REVIEW)
    old286 = read(OLD,REV286)
    require(old166['previous_review_sha256']==OLD110_REVIEW and old197['previous_review_sha256']==OLD166_REVIEW
            and old286['previous_review_sha256']==OLD197_REVIEW,'broken review chain')
    for rev,h,through in [(old110,OLD110,451),(old166,OLD166,507),(old197,OLD197,538),(old286,RESULT286,627)]:
        flags(rev)
        require(rev['component_replay_accepted'] is True and rev['result_sha256']==h and
                rev['mathematical_prefix_after']==through,'incomplete predecessor')
    prior = read(PRIOR/'knot-result.json',RESULT286)
    checked = read(OLD.with_name('checked-replay.json'),old286['review_sha256'])
    flags(prior,checked)
    require(checked['audit_reproduced'] is True and checked['result_sha256']==RESULT286
            and prior['audit_sha256']==checked['audit_sha256']==old286['audit_sha256']
            and checked['runtime_log_sha256']==old286['runtime_log_sha256']
            and checked['plan_sha256']==old286['plan_sha256']==OLD_PLAN
            and all(x[k]==h for x in (prior,checked) for k,h in PRIOR_ORIGINS.items())
            and len(prior['baseline_units'])==428 and len(prior['loaded_units'])==306
            and old286['registered_units_after']==734 and old286['source_changes']==0
            and old286['mathematical_sources_added']==89 and old286['mathematical_prefix_before']==538
            and old286['registered_units_before']==643 and old286['abbreviations']['snapshots']==92
            and old286['abbreviations']['added']==[] and checked['commands']==83
            and old286['closed_exports']==321 and old286['declarations']==29
            and old286['preserved_axioms']==3 and old286['preserved_rewrites']==34
            and old286['bootstrap_sha256']==OLD_BOOT and old286['command_inputs']==len(prior['inputs']),
            'wrong predecessor')
    exit_status(hol_post_exit,['verification/cloud/hol_knot_post.py','--build',str(PRIOR),*THROUGH,
                                '--review-sha256',OLD197_REVIEW,'--last','286'],RESULT286)
    return prior,receipts(PRIOR,prior,checked,83),checked['runtime_log_sha256']


def inventory(prior,old_log,log_hash,build,plan,files):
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
            if i>=215:  # The final 91 object pairs were first compiled at row 286.
                put(PRIOR/f,old[str(PRIOR/f)])
    for k,h in plan['inputs'].items():
        put(k,h)
    for f,h in DRIVERS.items():
        require(sha(CLOUD/f)==h,'different source '+f)
        put(CLOUD/f,h)
    put(PRIOR/'knot-result.json',RESULT286)
    put(PRIOR/'knot-audit.json',prior['audit_sha256'])
    put(old_log,log_hash)
    put(OLD,REV286)
    driver = CLOUD/'hol_knot_nat.py'
    put(driver,driver_hash(driver.read_bytes()))
    names = ['checked-replay.json','driver-start.json','driver-exit.json','launch-tool-return.json','driver.log']
    if OLD.with_name('terminal-tool-return.json').exists():
        names.append('terminal-tool-return.json')
    for name in names:
        p = OLD.with_name(name)
        put(p,sha(p))
    for name,data in files.items():
        put(build/name,digest(data))
    return expected


def verify_evidence(prior,earlier,build,plan,files,units,jobs,expected):
    import hol_nat_exit
    folder = CLOUD/'evidence'/build.name
    last = plan['last']
    checked = read(folder/'checked-replay.json')
    result = read(build/'knot-result.json',checked['result_sha256'])
    audit = read(build/'knot-audit.json',checked['audit_sha256'])
    require(set(audit)=={'exports','declarations','renamings','witnesses','registrations',
                         'abbreviations','multi_types','proof_acceptance','full_port_complete'},'unknown audit fields')
    flags(checked,result,audit,plan)
    origins = dict(PRIOR_ORIGINS,knot286_result_sha256=RESULT286,knot286_review_sha256=REV286)
    exit_status(hol_nat_exit,['verification/cloud/hol_knot_nat.py','--build',str(build),*THROUGH,
                '--through286',str(PRIOR),RESULT286,'--review-sha256',REV286,'--last',str(last)],
                checked['result_sha256'])
    require(all((x['first'],x['last'])==(287,last) and all(x[k]==h for k,h in origins.items())
                for x in (checked,result)) and result['status']=='knot_mathematical_replay_passed_pending_review'
            and 'exception' not in result and checked['audit_reproduced'] is True
            and checked['plan_sha256']==digest(files['knot-plan.json'])
            and checked['audit_sha256']==result['audit_sha256']
            and prior['stage3_review_sha256']==result['stage3_review_sha256'],'wrong replay')
    require(checked['sources']==last-286 and checked['registered_units']==len(earlier)+len(units)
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
    """Compare full inherited protocol, including every earlier HABS and POST row."""
    prefixes = ext.PROTOCOL+('PINS_','HABS_','POST_','NAT_')
    phase = None
    with path.open('rb') as f:
        for raw in f:
            line = raw.decode()
            require(line.endswith('\n') and line.splitlines()==[line[:-1]] and not any(x in line for x in
                    ('\r','\0','Fatal error:','Exception:','Error in included file')),'bad raw log')
            line = line[:-1]
            if phase=='POST' and line=='NAT_BEGIN':
                phase = None
            if line.startswith(('CLOUD_STAGE2_STATE_TERM\tNAT\t','CLOUD_STAGE2_STATE_TERM\tPOST\t')):
                phase = line.split('\t',2)[1]
            require(phase is None or line.startswith('CLOUD_STAGE2_STATE_'),'interrupted terminal state')
            if line.startswith(prefixes):
                yield line


def raw_review(old_log,log,prior,units,audit,plan):
    counts = dict(POST=BASE,NAT=after_counts(plan))
    with old_log.open('rb') as f, log.open('rb') as g:
        require(ext.s2.prefix_digest(f)==ext.s2.prefix_digest(g),'changed HOL prefix')
    now=protocol(log)
    old_rows=[]
    boundaries = 0
    for old in protocol(old_log):
        boundaries += int(old=='POST_BEGIN')
        require(not old.startswith('NAT_'),'unexpected prior NAT event')
        require(next(now)==old,'changed predecessor protocol')
        if old.startswith('CLOUD_STAGE2_STATE_') and old.split('\t',2)[1]=='POST':
            old_rows.append(old)
    def snapshot(rows,phase):
        require(rows and rows[-1].split('\t')[2:]==list(map(str,counts[phase])),'wrong registry size')
        return final_state(rows,phase)
    require(boundaries==1 and old_rows,'missing POST boundary or state')
    middle=snapshot(old_rows,'POST')
    old_rows.clear()
    require(next(now)=='NAT_BEGIN','missing continuation')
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
        require(next(now)=='NAT_LOADING\t'+u,'wrong load '+u)
        if u==AUDITOR:
            for line in now:
                if line=='NAT_COMPLETE':
                    break
                formulas.append(line.split('\t'))
        if u==TERMINAL:
            require(next(now)=='NAT_END','wrong terminal')
        abbreviations(u)
        seen.append(u)
        require(next(now).split('\t')==['NAT_UNITS',u,*sorted(seen)],'wrong registry '+u)
    state=snapshot(list(now),'NAT')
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


def application(tree):
    args = []
    while tree[0]=='a':
        args.append(tree[2])
        tree = tree[1]
    return tree,list(reversed(args))


def operation(tree,name):
    """Read the source equation as applications and infer types from the operands.

    In particular the inner application of Op2 must be Op1 at its specialized
    type. Its result is fed back into app, forcing the app result and first
    argument types to agree. Verify that no additional equalities were imposed.
    """
    head,_ = EQUATIONS[name]
    arity = 4 if name==OP1 else 5
    binders = []
    for _ in range(arity):
        require(tree[0]=='a' and tree[1][:2]==('c','!') and tree[2][0]=='l','missing binder '+name)
        binders.insert(0,tree[2][1])
        tree = tree[2][2]
    eq,sides = application(tree)
    require(eq[:2]==('c','=') and len(sides)==2,'wrong equation '+name)
    fn,args = application(sides[0])
    require(fn[:2]==('c',head) and len(args)==arity and
            all(x[0]=='bound' and 0<=x[1]<arity and x[2]==binders[x[1]] for x in args)
            and len({x[1] for x in args})==arity,'wrong bound arguments '+name)
    app,value,key,x,*rest = args
    operator,operands = application(sides[1])
    require(operator==app and len(operands)==2 and operands[1]==args[-1],'wrong outer application')
    inner,inputs = application(operands[0])
    require(value[2][:2]==('con','fun') and app[2][:2]==('con','fun')
            and app[2][2][1][:2]==('con','fun'),'non-function operand')
    d,a = value[2][2]
    b = x[2]
    c = app[2][2][1][2][1]
    require(key[2]==d and app[2]==_fun(a,b,c),'type mismatch on app or value')
    if name==OP1:
        require(inner==value and inputs==[key],'expected value applied to the key')
        variables = (a,b,c,d)
    else:
        require(c==a and rest[0][2]==b and inputs==args[:4]
                and inner==('c','source_natOp1',_fun(*(p[2] for p in args[:4]),a)),
                'wrong Op1 instance or argument order in Op2')
        variables = (a,b,d)
    require(len(set(variables))==len(variables)
            and all(t[0]=='var' and re.fullmatch(r'\?[0-9]+',t[1]) for t in variables),
            'specialized or merged operation types')
    schema = _fun(*(p[2] for p in args),c)
    require(fn[2]==schema and eq[2]==_fun(c,c,terms.BOOL),'wrong equation type')
    return schema,{x[1] for x in variables}


def compare_operation(name,raw,actual,schema):
    """Infer both directions from complete typed alpha trees, with no variable order assumption."""
    _,source = operation(raw,name)
    registered,target = operation(actual,name)
    require(registered==schema and source.isdisjoint(target),'wrong registration or freshness')
    forward,reverse = {},{}
    def pair(x,y):
        if not isinstance(x,tuple):
            require(x==y,'changed operation atom')
            return
        require(isinstance(y,tuple) and len(x)==len(y),'changed operation shape')
        if x[:1]==('var',):
            require(y[:1]==('var',) and x[1] in source and y[1] in target
                    and forward.setdefault(x[1],y[1])==y[1] and reverse.setdefault(y[1],x[1])==x[1],
                    'inconsistent generated variable mapping')
            return
        for a,b in zip(x,y,strict=True):
            pair(a,b)
    pair(raw,actual)
    require(set(forward)==source and set(reverse)==target,'partial generated variable mapping')
    return forward


def operation_events(state,plan,records,audit):
    """Consume only the two additional records at their exact declaration positions."""
    operation_bindings(plan)
    def decode(raw):
        return terms._term(raw,state['types'],state['constants'],0)['alpha']
    ordinary,maps = deque(),[]
    exports = declarations = 0
    for i,row in enumerate(records):
        if row[0]!='NAT_MULTI_PARSE':
            ordinary.append(row)
            exports += int(row[0]=='NAT_EXPORT')
            declarations += int(row[0]=='NAT_DECLARATION')
            continue
        require(exports==len(plan['expected_exact_exports']) and declarations==len(maps)<2
                and len(row)==3 and row[1]==list(EQUATIONS)[declarations] and i+1<len(records),
                'unexpected natural operation record')
        _,name,raw = row
        next_row = records[i+1]
        require(len(next_row)==6 and next_row[:4]==['NAT_DECLARATION',name,'0','0'],
                'expected adjacent closed declaration '+name)
        parsed,expected,actual = map(decode,(raw,next_row[4],next_row[5]))
        require(actual==expected,'altered normalized equation')
        head = EQUATIONS[name][0]
        mapping = compare_operation(name,parsed,actual,state['constants'][head])
        maps.append(dict(name=name,raw=raw,mapping=mapping))
    require(len(maps)==2 and maps==audit['multi_types'],'missing or different operation audit')
    return ordinary,[dict(name=m['name'],mapping=m['mapping'],raw_sha256=digest(terms.unhex(m['raw'])))
                     for m in maps]


def mathematical_review(middle, state, plan, audit, checked, records):
    """Reconcile typed terms directly against the raw matching protocol rows."""
    def take(*expected, extra=0):
        require(records, 'truncated audit')
        row = records.popleft()
        require(len(row) == len(expected)+extra and row[:len(expected)] == list(expected),
                'unexpected observer record ' + str(expected[:2]))
        return row[len(expected):]

    def decode(raw, free=0):
        return terms._term(raw, state['types'], state['constants'], free)

    binders, fresh, declarations = {}, [], {}
    require(not plan['expected_type_witnesses'] and not plan['expected_type_bindings'],
            'unexpected type extension')
    number = len(plan['expected_exact_declaration_bindings'])
    for key, kind, table in (('exports','NAT_EXPORT','expected_exact_exports'),
                                    ('declarations','NAT_DECLARATION','expected_exact_declaration_bindings')):
        require(len(audit[key]) == len(plan[table]) == checked[key], 'wrong coverage ' + key)
        binders[key] = []
        for binding, row in zip(plan[table],audit[key],strict=True):
            name = binding['name']
            require(name == row['name'] and row['quotation_sha256'] == binding['quotation_sha256'],
                    'wrong proposition identity ' + name)
            generated = None
            require(records, 'truncated term stream')
            if records[0][0] == 'NAT_RENAME':
                a,b,raw = take('NAT_RENAME',name,extra=3)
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
            if key == 'declarations':
                declarations[name] = right['hex']
    require(fresh == audit['renamings'] and len(fresh) == checked['renamings'], 'fresh type coverage')
    witnesses = {}
    require(not records and witnesses == audit['witnesses'] and len(witnesses) == checked['type_witnesses'] == 0,
            'witness coverage or trailing records')
    for kind in ('AXIOM','REWRITE'):
        require(middle['terms'][kind] == state['terms'][kind], 'changed ' + kind)
    require(state['terms']['DEFINITION'][number:] == middle['terms']['DEFINITION'],
            'changed pre-existing definition')
    delta = knot.check_delta(middle,state,plan,declarations,witnesses)
    require(delta == audit['registrations'] and delta['full_port_complete'] is False,
            'registration report differs from typed state')
    bodies = Counter(delta['declaration_bodies'].values())
    require(bodies == Counter(x['kind'] for x in plan['expected_exact_declaration_bindings'])
            and delta['new_types'] == checked['new_types'] == {}
            and len(delta['constructor_links']) == 0 and len(delta['bijections']) == len(delta['witnesses']) == 0
            and delta['new_constants'] == checked['new_constants'] == number
            and delta['new_definitions'] == checked['new_definitions'] == number,
            'unexpected registration counts')
    return dict(bodies=bodies, alpha_renamed_declarations=len(binders['declarations']),
                alpha_renamed_exports=len(binders['exports']), binder_changes=binders,
                generated_type_renamings=[r['name'] for r in fresh])


def source_fixture():
    """Small offline fixture for the original equations. No replay paths or manifests."""
    src = CLOUD.parents[1]/'hol-light/source_nat_recurrence.ml'
    require(sha(src)=='091b413cccaa97c2aae2e2019dc266d0ff55a336ddd14d822ce3cd6f012c7151',
            'changed natural recurrence source')
    names = [('Source_nat_recurrence.'+n,kind,quote) for n,kind,quote in QUOTED.findall(src.read_text())]
    require([x[0] for x in names[:2]]==list(EQUATIONS),'missing original operations')
    for name,kind,quote in names[:2]:
        require(kind=='new_definition' and quote==EQUATIONS[name][1],'wrong source equation')
    unit = 'Source_nat_recurrence'
    exports,decls = [],[]
    for name,kind,quote in names:
        dest = exports if kind.startswith('prove') else decls
        dest.append(dict(name=name,kind=kind,quotation=quote))
    plan = dict(expected_exact_exports=exports,expected_exact_declaration_bindings=decls,
                expected_type_witnesses=[],ordered_sources=[dict(unit=unit,original_export_arrays=[
                    dict(array='source_nat_recurrence_theorems')])])
    observer_hash = digest(observer(plan))
    require(observer_hash=='f28a8ba00e313cf0a45e2eeb64c19620e3eef11659dcdc23c7310b3cc4161e10',
            'wrong row 287 observer')
    return dict(first=287,last=287,checked_equations=list(EQUATIONS),source_sha256=sha(src),
                observer_sha256=observer_hash,
                component_replay_accepted=False,preview_only=True,proof_acceptance=False,full_port_complete=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--last',type=int,default=355)
    parser.add_argument('--version',type=int,default=1)
    parser.add_argument('--offline',action='store_true',help='Check the two source equations only.')
    args = parser.parse_args()
    require(287<=args.last<=355 and args.version>=1,'invalid review selection')
    if args.offline:
        print(json.dumps(source_fixture(),sort_keys=True,indent=2))
        return
    build = NATIVE/f'hol-rows-287-{args.last}-v{args.version}'
    folder = CLOUD/'evidence'/build.name
    require(HERE.parent.name!='evidence' or HERE==folder,'wrong evidence directory')
    prior,old_log,log_hash = predecessor()
    earlier = prior['baseline_units']+prior['loaded_units']
    require(earlier[-2:]==['Native_post_export_audit','Native_post_end'],'missing POST controls')
    plan,files,units,opens,control = recipe(earlier,args.last)
    boot = (PRIOR/ext.BOOT).read_bytes()
    require(digest(boot)==OLD_BOOT,'changed POST bootstrap')
    files[ext.BOOT] = boot+control
    jobs = schedule(prior,units,opens,build)
    expected = inventory(prior,old_log,log_hash,build,plan,files)
    common = dict(first=287,last=args.last,commands=len(jobs),previous_review_sha256=REV286,
                  full_port_complete=False,proof_acceptance=False,
                  plan_sha256=digest(files['knot-plan.json']),bootstrap_sha256=digest(files[ext.BOOT]),
                  observer_sha256=digest(files[AUDITOR.lower()+'.ml']))
    checked,result,audit,log = verify_evidence(prior,earlier,build,plan,files,units,jobs,expected)
    middle,state,formulas = raw_review(old_log,log,earlier,units,audit,plan)
    formulas,maps = operation_events(state,plan,formulas,audit)
    semantic = mathematical_review(middle,state,plan,audit,checked,formulas)
    out = dict(component_replay_accepted=True, mathematical_prefix_before=627,
               mathematical_sources_added=checked['sources'], mathematical_prefix_after=627+checked['sources'],
               closed_exports=checked['exports'], declarations=checked['declarations'],
               new_type_operators=len(checked['new_types']), type_witnesses=checked['type_witnesses'],
               registered_units_after=checked['registered_units'], registered_units_before=734,
               new_constants=checked['new_constants'], new_basic_definitions=checked['new_definitions'],
               abbreviations=audit['abbreviations'], multi_types=maps,
               preserved_axioms=3, preserved_rewrites=34, snapshots=dict(POST=BASE,NAT=after_counts(plan)),
               source_changes=0, command_inputs=len(result['inputs']), **semantic, **common,
               review_sha256=sha(folder/'checked-replay.json'), result_sha256=checked['result_sha256'],
               runtime_log_sha256=checked['runtime_log_sha256'], audit_sha256=checked['audit_sha256'])
    print(json.dumps(out,sort_keys=True,indent=2))


if __name__=='__main__':
    main()
