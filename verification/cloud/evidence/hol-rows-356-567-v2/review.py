#!/usr/bin/env python3
"""Independent component review of contiguous HOL rows beginning at 356.

Run at the source revision of the build, after hol_knot_lfp.py --check
has written checked-replay.json. This script never launches a proof command.
It independently compares the source, protocol and receipts, reusing the
typed kernel-term decoder and the registration validators.
"""
import argparse
from collections import Counter, deque
import hashlib
import importlib.util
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
import hol_nat_exit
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
PRIOR197 = NATIVE/'hol-rows-167-197-v1'
OLD197_REVIEW = '7c644ac3342e18ccfbce4bb5ef418ab5fb51cedafc31dfb98e8edba5ddb67452'
OLD197 = 'cb7287bd77aded3dd06820bf6d632b49c5901aa2b51948050818a8493d47ad42'
# Set only after the real preceding replay and independent review have passed.
RESULT286 = '393bc17bfa040b60ead8c8c66f15d27a26a32aeabd54d6f59d3fb0788c6e8997'
REV286 = 'f8637596fc496b45974422ce1f9b0b02519484aee84f5c1fd14484c96c0ee418'
PRIOR286 = NATIVE/'hol-rows-198-286-v1'
RESULT355 = '6678900ac8cec6c160f8d8a75868e00751561d67a6781ef590057d9e3f3a3366'
REV355 = 'cb973a0d3f3cb663b1ddf4fcdffdea0becb2f824d494bb7f67846762b0633bba'
PRIOR = NATIVE/'hol-rows-287-355-v1'
OLD = CLOUD/'evidence'/PRIOR.name/'component-review.json'
OLD_PLAN = '663fa57738ea6107ef95741a8879d26f831a961568d2b1f4e9c588faeed6f657'
OLD_BOOT = '273fa84243f1ec737561cbd8aa1cb1b38614c086d94605e7bec6657864367852'
PLAN567 = '5cde7f090dc1c451189acb09685ade7948f5883486d3fe70f4b392af78f66694'
OBSERVER567 = '68de4b3eb1dd12431c3d4883d38ebe02ba2595ac670921861df03064f7cf42b2'
CONTROL567 = 'c1f7c32cf880d27616745e334404efebfce7495d1eae9790b86f6cd3e816b336'
BASE = (3,2449,34,82,2607)
AUDITOR, TERMINAL = 'Native_lfp_export_audit','Native_lfp_end'
QUOTED = knot.sources.QUOTED
PRIOR_ORIGINS = dict(knot110_result_sha256=OLD110,knot166_result_sha256=OLD166,
                     knot166_review_sha256=OLD166_REVIEW,knot197_result_sha256=OLD197,
                     knot197_review_sha256=OLD197_REVIEW,knot286_result_sha256=RESULT286,
                     knot286_review_sha256=REV286)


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
    """Check the three ambiguous provider choices independently of the selector."""
    u,order = row['unit'],row['order']
    opens = vis['candidate_additional_opens']
    require(not vis['unresolved'] and set(opens)<=set(row['dependency_units']),'wrong opens '+u)
    choice = vis.get('resolution')
    if order in (372,386,391):
        symbol = 'SOURCE_CHECK_CONSTANT_UNIT'
        chosen, other = 'Source_trust_stage','Source_block_formers'
        def statement(unit):
            src = (CLOUD.parents[1]/'hol-light'/(unit.lower()+'.ml')).read_text()
            quote, = [m[3] for m in QUOTED.finditer(src) if m[1]==symbol and m[2].startswith('prove')]
            return quote
        require(chosen in opens and other not in opens and statement(chosen)==statement(other)
                and 'SOURCE_CHECK_OPAQUE_STAGE_RUN' in text,'wrong shared provider')
    else:
        require(choice is None,'unreviewed collision '+u)
        return
    require((choice['symbol'],choice['chosen'],choice['other'])==(symbol,chosen,other),
            'wrong conflict record '+u)


def source_review(plan, files):
    """Check the order, unchanged source bytes, every quotation and original export array."""
    rows,last = plan['ordered_sources'],plan['last']
    frozen = read(sources.PLAN,'aee92daa2b854e9c0c8f1218bd8cf7ea224ab9422ffe10e081ee3a03b3cdcdf5')
    require(plan['first']==356 and 356<=last<=567 and not plan['expected_abbreviations']
            and [r['order'] for r in rows]==list(range(356,last+1)),'wrong source range')
    type_source(plan)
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
    for r,ref in zip(rows,frozen['ordered_units'][355:last],strict=True):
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
    text = template.read_text().replace('KNOT_', 'LFP_')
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
    block = literal('replay_hol_stage3.py','CONTINUE').replace('stage 3','lfp').replace('STAGE3_','LFP_')
    block = block.replace('  let load seen name =','  checked_abbrevs "BEFORE";\n  let load seen name =')
    loc = '    Printf.printf "LFP_UNITS'
    block = block.replace(loc,'    checked_abbrevs name;\n'+loc)
    block = block.replace('emit_state "TERMINAL"','emit_state "LFP"')
    block = block.replace('@@LOADS@@',';'.join(map(json.dumps,units)))
    return (literal('hol_knot_abbrevs.py','MONITOR')+block).encode()


def recipe(earlier,last):
    plan = sources.select(356,last,earlier)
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
                  TERMINAL.lower()+'.ml':b'let () = print_endline "LFP_END"\n',
                  'knot-plan.json':encode_json(plan)})
    control = continuation(units)
    if last==567:
        require(digest(files['knot-plan.json'])==PLAN567 and digest(control)==CONTROL567
                and digest(files[AUDITOR.lower()+'.ml'])==OBSERVER567,'wrong row 567 controls')
    return plan,files,units,opens,control


def receipts(root,result,checked,count):
    runner = ext.s2.RUNNER_SHA if root == PRIOR else DRIVERS['linux_job_parallel.py']
    commands = result['commands']
    require(len(commands)==checked['commands']==count,'wrong commands')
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
        r = knot.hol_evidence.verify_command(e,runner,cache)
        flags(r)
        require(r['inputs']==inputs and not inputs.keys() & r['outputs'].keys(),
                'incomplete or reordered command inputs')
        require(not any((attempt/f).is_symlink() for f in ('receipt.json',*r['evidence_files'])),
                'aliased receipt evidence')
        inputs.update(r['outputs'])
        p=r['policy']
        require(p['rss_cap_bytes']==2**30 and p['reserve_bytes']==7*2**30 and
                p['sampling_seconds']==0.1 and p['timeout_seconds']=={count-1:2400,count-2:30}.get(i,90)
                and r['sampled_peak_group_rss_bytes']<=2**30 and r['minimum_headroom_bytes']>=7*2**30
                and read(attempt/'admission.json')['effective_headroom_bytes']>=8*2**30,
                'wrong resources '+e['label'])
    require(inputs==result['inputs'],'incomplete final input chain')
    require(ext.s2.linked_units((Path(commands[-2]['attempt'])/'command.log').read_text())
            == result['baseline_units'],'changed baseline')
    require(r['evidence_files']['command.log']==checked['runtime_log_sha256'],'changed log')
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
    'hol_parallel_hashes.py':'f5490413295d6125b1590d3aca41e48ca3d9e62aa320ecd3c9efe847b91bdcfd',
    'linux_job_parallel.py':'660522709059b1d6f20ecad7053bcee098923a872f2defff7e86ff02af1b5586',
    'hol_knot_post.py':'b375ea8ed45651c0f686663527a92924c980027e7ed809c7c331df9cdaf47884',
    'hol_knot_nat_ops.py':'d6c957dc93afd12bab46d5f0008066dee6530a4897269f6b75bbd1178b8a8805',
    'hol_knot_nat_segment.py':'02bbd5cb49122f09ec54d79f9a4d62958cfad4c70eadd951a82ef0d880a8ba68',
    'hol_nat_exit.py':'d543b8693f6a1f64f29668ea92c8fcef95c63731b18b8205c1b7657b96297b6a',
    'hol_knot_nat.py':'271378154b54a931a4eab5a3cff31b3215f493edc9999c517516d130c3059824',
    'hol_knot_lfp.py':'b448686115e3f3d858ce04b03b3040f6e0cffad514899d9254963f419d24f2f6',
    'hol_knot_lfp_segment.py':'4a88b6d3a15d310fc0d76d8cf77cba1dc46e97f302c388fe0815f53747eb191c',
    'hol_lfp_exit.py':'da01e7132bb84312f1d234ec201af3c55c1b4f5ab555d5b42491b658997fc752',
}
THROUGH = ['--through110',str(PRIOR110),OLD110,'--through166',str(PRIOR166),OLD166,
           '--through197',str(PRIOR197),OLD197,'--through286',str(PRIOR286),RESULT286]


def exit_status(monitor,argv,digest):
    end = monitor.verify([sys.executable,'-B','-u',*argv,'--execute'])
    require(end['wait_status']==end['exit_code']==0 and end['signal'] is None
            and end['result_sha256']==digest,'bad exit or changed replay result')


def predecessor():
    os.chdir(CLOUD.parents[1])
    old110 = read(CLOUD/'evidence'/PRIOR110.name/'component-review.json',OLD110_REVIEW)
    old166 = read(CLOUD/'evidence'/PRIOR166.name/'component-review.json',OLD166_REVIEW)
    old197 = read(CLOUD/'evidence'/PRIOR197.name/'component-review.json',OLD197_REVIEW)
    old286 = read(CLOUD/'evidence'/PRIOR286.name/'component-review.json',REV286)
    old355 = read(OLD,REV355)
    require(old166['previous_review_sha256']==OLD110_REVIEW and old197['previous_review_sha256']==OLD166_REVIEW
            and old286['previous_review_sha256']==OLD197_REVIEW and old355['previous_review_sha256']==REV286,
            'broken review chain')
    for rev,h,through in [(old110,OLD110,451),(old166,OLD166,507),(old197,OLD197,538),
                          (old286,RESULT286,627),(old355,RESULT355,696)]:
        flags(rev)
        require(rev['component_replay_accepted'] is True and rev['result_sha256']==h and
                rev['mathematical_prefix_after']==through,'incomplete predecessor')
    prior = read(PRIOR/'knot-result.json',RESULT355)
    checked = read(OLD.with_name('checked-replay.json'),old355['review_sha256'])
    flags(prior,checked)
    require(checked['audit_reproduced'] is True and checked['result_sha256']==RESULT355
            and prior['audit_sha256']==checked['audit_sha256']==old355['audit_sha256']
            and checked['runtime_log_sha256']==old355['runtime_log_sha256']
            and checked['plan_sha256']==old355['plan_sha256']==OLD_PLAN
            and all(x[k]==h for x in (prior,checked) for k,h in PRIOR_ORIGINS.items())
            and len(prior['baseline_units'])==428 and len(prior['loaded_units'])==377
            and old355['registered_units_after']==805 and old355['source_changes']==0
            and old355['mathematical_sources_added']==69 and old355['mathematical_prefix_before']==627
            and old355['registered_units_before']==734 and old355['abbreviations']['snapshots']==72
            and old355['abbreviations']['added']==[] and checked['commands']==57
            and old355['closed_exports']==294 and old355['declarations']==26
            and old355['preserved_axioms']==3 and old355['preserved_rewrites']==34
            and old355['bootstrap_sha256']==OLD_BOOT and old355['command_inputs']==len(prior['inputs'])==4552
            and old355['snapshots']['NAT']==list(BASE)
            and [len(m['mapping']) for m in old355['multi_types']]==[4,3], 'wrong predecessor')
    exit_status(hol_nat_exit,['verification/cloud/hol_knot_nat.py','--build',str(PRIOR),*THROUGH,
                                '--review-sha256',REV286,'--last','355'],RESULT355)
    return prior,receipts(PRIOR,prior,checked,57),checked['runtime_log_sha256']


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
            if i>=306:  # The final 71 object pairs were first compiled at row 355.
                put(PRIOR/f,old[str(PRIOR/f)])
    for k,h in plan['inputs'].items():
        put(k,h)
    for f,h in DRIVERS.items():
        require(sha(CLOUD/f)==h,'different source '+f)
        put(CLOUD/f,h)
    put(PRIOR/'knot-result.json',RESULT355)
    put(PRIOR/'knot-audit.json',prior['audit_sha256'])
    put(old_log,log_hash)
    put(OLD,REV355)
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
    import hol_lfp_exit
    folder = CLOUD/'evidence'/build.name
    last = plan['last']
    checked = read(folder/'checked-replay.json')
    result = read(build/'knot-result.json',checked['result_sha256'])
    audit = read(build/'knot-audit.json',checked['audit_sha256'])
    require(set(audit)=={'exports','declarations','renamings','witnesses','registrations',
                         'abbreviations','proof_acceptance','full_port_complete'},'unknown audit fields')
    flags(checked,result,audit,plan)
    origins = dict(PRIOR_ORIGINS,knot355_result_sha256=RESULT355,knot355_review_sha256=REV355)
    exit_status(hol_lfp_exit,['verification/cloud/hol_knot_lfp.py','--build',str(build),*THROUGH,
                '--through355',str(PRIOR),RESULT355,'--review-sha256',REV355,'--last',str(last)],
                checked['result_sha256'])
    require(all((x['first'],x['last'])==(356,last) and all(x[k]==h for k,h in origins.items())
                for x in (checked,result)) and result['status']=='knot_mathematical_replay_passed_pending_review'
            and 'exception' not in result and checked['audit_reproduced'] is True
            and checked['plan_sha256']==digest(files['knot-plan.json'])
            and checked['audit_sha256']==result['audit_sha256']
            and prior['stage3_review_sha256']==result['stage3_review_sha256'],'wrong replay')
    require(checked['sources']==last-355 and checked['registered_units']==len(earlier)+len(units)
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
    """Compare full inherited protocol, including every earlier HABS POST and NAT row."""
    prefixes = ext.PROTOCOL+('PINS_','HABS_','POST_','NAT_','LFP_')
    phase = None
    with path.open('rb') as f:
        for raw in f:
            line = raw.decode()
            require(line.endswith('\n') and line.splitlines()==[line[:-1]] and not any(x in line for x in
                    ('\r','\0','Fatal error:','Exception:','Error in included file')),'bad raw log')
            line = line[:-1]
            if phase=='NAT' and line=='LFP_BEGIN':
                phase = None
            if line.startswith(('CLOUD_STAGE2_STATE_TERM\tNAT\t','CLOUD_STAGE2_STATE_TERM\tLFP\t')):
                phase = line.split('\t',2)[1]
            require(phase is None or line.startswith('CLOUD_STAGE2_STATE_'),'interrupted terminal state')
            if line.startswith(prefixes):
                yield line


def prior_equations(records,state):
    """Recompute the inherited two operation maps with the original independent checker."""
    source = OLD.with_name('review.py')
    require(not source.is_symlink() and sha(source)==
            '38ce56a3ada6ab80a2d153e8d6f5a4675e31e10e01d490fa0ceef93606c7c23a',
            'different independent NAT reviewer')
    spec = importlib.util.spec_from_file_location('_row355_review',source)
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    old355 = read(OLD,REV355)
    plan = read(PRIOR/'knot-plan.json',OLD_PLAN)
    audit = read(PRIOR/'knot-audit.json',old355['audit_sha256'])
    _,maps = checker.operation_events(state,plan,records,audit)
    require(maps==old355['multi_types'],'changed inherited operation types')


def raw_review(old_log,log,prior,units,audit,plan):
    counts = dict(NAT=BASE,LFP=after_counts(plan))
    with old_log.open('rb') as f, log.open('rb') as g:
        require(ext.s2.prefix_digest(f)==ext.s2.prefix_digest(g),'changed HOL prefix')
    now=protocol(log)
    old_rows,operations = [],[]
    boundaries = 0
    for old in protocol(old_log):
        boundaries += int(old=='NAT_BEGIN')
        require(not old.startswith('LFP_'),'unexpected prior LFP event')
        require(next(now,None)==old,'changed predecessor protocol')
        if old.startswith(('NAT_EXPORT\t','NAT_MULTI_PARSE\t','NAT_DECLARATION\t')):
            operations.append(old.split('\t'))
        if old.startswith('CLOUD_STAGE2_STATE_') and old.split('\t',2)[1]=='NAT':
            old_rows.append(old)
    def snapshot(rows,phase):
        require(rows and rows[-1].split('\t')[2:]==list(map(str,counts[phase])),'wrong registry size')
        return final_state(rows,phase)
    require(boundaries==1 and old_rows,'missing NAT boundary or state')
    middle=snapshot(old_rows,'NAT')
    old_rows.clear()
    prior_equations(operations,middle)
    operations.clear()
    require(next(now)=='LFP_BEGIN','missing continuation')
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
        require(next(now)=='LFP_LOADING\t'+u,'wrong load '+u)
        if u==AUDITOR:
            for line in now:
                if line=='LFP_COMPLETE':
                    break
                formulas.append(line.split('\t'))
        if u==TERMINAL:
            require(next(now)=='LFP_END','wrong terminal')
        abbreviations(u)
        seen.append(u)
        require(next(now).split('\t')==['LFP_UNITS',u,*sorted(seen)],'wrong registry '+u)
    state=snapshot(list(now),'LFP')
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


ACCESSORS = ['source_lfp'+suffix for suffix in (
    'Names','Lparams','Width','Sort','Params','OwnParams','Indices','IndexLevel','Fields',
    'Results','CtorNames','FrozenEnv','FrozenValues','Operator','Injection')]


def type_source(plan):
    """Identify the type at its unique source and require the original 15 projection equations."""
    bindings = plan['expected_type_bindings']
    witnesses = plan['expected_type_witnesses']
    properties = [b for b in plan['expected_exact_declaration_bindings'] if b['head'] in ACCESSORS]
    if plan['last']<534:
        require(not bindings and not witnesses and not properties,'unexpected type or accessors')
        return
    unit = 'Source_stored_lfp_data'
    [b] = bindings
    [ctor] = b['constructors']
    require(plan['ordered_sources'][534-356]['unit']==b['unit']==unit
            and b['name']=='source_lfp_datum' and b['arity']==ctor['tag']==0
            and ctor['name']=='SourceLfpDatum' and ctor['arity']==len(ctor['fields'])==15
            and b['quotation']=='source_lfp_datum = SourceLfpDatum '+' '.join(ctor['fields'])
            and digest(b['quotation'].encode())==b['quotation_sha256']==
                'f10c137a3cba89da0eecdc5c2059d64cb68d8d8ea46645b49b0e9d345dbe09e8'
            and witnesses==b['witnesses']==[unit+'.source_lfp_datum_'+s for s in ('INDUCT','RECURSION')],
            'unexpected source datatype')
    args = ' '.join('x'+str(i) for i in range(15))
    for i,(prop,head) in enumerate(zip(properties,ACCESSORS,strict=True)):
        quote = '!'+args+'. '+head+'(SourceLfpDatum '+args+')=x'+str(i)
        require(prop['unit']==unit and prop['head']==head and prop['kind']=='new_recursive_definition'
                and prop['quotation']==quote,'unexpected source projection '+head)


def field_types():
    name,num,value = map(_type,('kname','num','V'))
    names,exprs = _type('list',name),_type('list',_type('kexpr'))
    levels,values = _fun(name,num),_fun(num,value)
    group = _fun(num,_type('list',exprs))
    return (names,names,num,_type('klevel'),exprs,_fun(num,exprs),_fun(num,exprs),
            _fun(levels,num,num),group,group,_fun(num,names),_type('kenv'),
            _fun(name,levels,value),_fun(levels,values,values,num,value),
            _fun(levels,num,num,_type('list',value),value))


def check_projections(state,projections,present):
    """Check which field each actual typed equation selects, including equal-type neighbors."""
    constants = state['constants']
    if not present:
        require(not projections and 'source_lfp_datum' not in state['types']
                and 'SourceLfpDatum' not in constants,'unexpected datatype in early state')
        return
    datum = _type('source_lfp_datum')
    fields = field_types()
    space = _type('recspace',_nested('prod',*fields))
    ty = _fun(*fields,datum)
    require(state['types']['source_lfp_datum']==0 and constants['SourceLfpDatum']==ty
            and constants['_mk_source_lfp_datum']==_fun(space,datum)
            and constants['_dest_source_lfp_datum']==_fun(datum,space)
            and list(projections)==ACCESSORS,'wrong datatype registrations')
    args = [('bound',14-i,field) for i,field in enumerate(fields)]
    for i,(name,tree) in enumerate(projections.items()):
        for field in fields:
            require(tree[0]=='a' and tree[1][:2]==('c','!') and tree[2][:2]==('l',field),
                    'wrong quantification '+name)
            tree = tree[2][2]
        eq,sides = application(tree)
        require(eq[:2]==('c','=') and len(sides)==2 and sides[1]==args[i],'wrong field '+name)
        accessor,params = application(sides[0])
        require(accessor==('c',name,_fun(datum,fields[i])) and constants[name]==accessor[2]
                and len(params)==1,'wrong accessor '+name)
        require(application(params[0])==(('c','SourceLfpDatum',ty),args),'wrong constructor '+name)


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

    binders, fresh, declarations, witnesses = {}, [], {}, {}
    projections = {}
    n = int(plan['last']>=534)
    number = len(plan['expected_exact_declaration_bindings'])
    for key, kind, table in (('exports','LFP_EXPORT','expected_exact_exports'),
                                    ('declarations','LFP_DECLARATION','expected_exact_declaration_bindings')):
        require(len(audit[key]) == len(plan[table]) == checked[key], 'wrong coverage ' + key)
        binders[key] = []
        for binding, row in zip(plan[table],audit[key],strict=True):
            name = binding['name']
            require(name == row['name'] and row['quotation_sha256'] == binding['quotation_sha256'],
                    'wrong proposition identity ' + name)
            opened = None
            if binding.get('kind') == 'new_recursive_definition':
                opened, = take('LFP_HEAD',name,binding['head'],extra=1)
            generated = None
            require(records, 'truncated term stream')
            if records[0][0] == 'LFP_RENAME':
                a,b,raw = take('LFP_RENAME',name,extra=3)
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
                if binding['head'] in ACCESSORS:
                    require(binding['head'] not in projections,'duplicate projection')
                    projections[binding['head']] = right['alpha']
    check_projections(state,projections,n)
    require(fresh == audit['renamings'] and len(fresh) == checked['renamings'], 'fresh type coverage')
    for name in plan['expected_type_witnesses']:
        raw, = take('LFP_WITNESS',name,'0','0',extra=1)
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
                generated_type_renamings=[r['name'] for r in fresh], checked_projections=list(projections))


def source_fixture(last):
    """Check source bytes, plan, observer and continuation without accessing a replay."""
    rows = read(knot.sources.PLAN,knot.sources.PLAN_SHA256)['ordered_units']
    needed = {u for r in rows[355:last] for u in r['dependency_units']}
    earlier = [r['unit'] for r in rows[:355]] + sorted(needed-{r['unit'] for r in rows})
    earlier.extend(['Native_nat_export_audit','Native_nat_end'])
    plan,files,units,opens,control = recipe(earlier,last)
    return dict(first=356,last=last,sources=len(opens),units=len(units),
                exports=len(plan['expected_exact_exports']),
                declarations=len(plan['expected_exact_declaration_bindings']),
                type_witnesses=len(plan['expected_type_witnesses']),
                expected_counts=after_counts(plan),
                plan_sha256=digest(files['knot-plan.json']),
                observer_sha256=digest(files[AUDITOR.lower()+'.ml']),
                continuation_sha256=digest(control),
                component_replay_accepted=False,preview_only=True,proof_acceptance=False,full_port_complete=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--last',type=int,default=567)
    parser.add_argument('--version',type=int,default=2)
    parser.add_argument('--offline',action='store_true',help='Check sources and generated controls only.')
    args = parser.parse_args()
    require(356<=args.last<=567 and args.version>=2,'invalid review selection')
    if args.offline:
        print(json.dumps(source_fixture(args.last),sort_keys=True,indent=2))
        return
    build = NATIVE/f'hol-rows-356-{args.last}-v{args.version}'
    folder = CLOUD/'evidence'/build.name
    require(HERE.parent.name!='evidence' or HERE==folder,'wrong evidence directory')
    prior,old_log,log_hash = predecessor()
    earlier = prior['baseline_units']+prior['loaded_units']
    require(earlier[-2:]==['Native_nat_export_audit','Native_nat_end'],'missing NAT controls')
    plan,files,units,opens,control = recipe(earlier,args.last)
    boot = (PRIOR/ext.BOOT).read_bytes()
    require(digest(boot)==OLD_BOOT,'changed NAT bootstrap')
    files[ext.BOOT] = boot+control
    jobs = schedule(prior,units,opens,build)
    require(args.last!=567 or len(jobs)==194,'changed complete schedule')
    expected = inventory(prior,old_log,log_hash,build,plan,files)
    common = dict(first=356,last=args.last,commands=len(jobs),previous_review_sha256=REV355,
                  full_port_complete=False,proof_acceptance=False,
                  plan_sha256=digest(files['knot-plan.json']),bootstrap_sha256=digest(files[ext.BOOT]),
                  observer_sha256=digest(files[AUDITOR.lower()+'.ml']))
    checked,result,audit,log = verify_evidence(prior,earlier,build,plan,files,units,jobs,expected)
    middle,state,formulas = raw_review(old_log,log,earlier,units,audit,plan)
    semantic = mathematical_review(middle,state,plan,audit,checked,formulas)
    out = dict(component_replay_accepted=True, mathematical_prefix_before=696,
               mathematical_sources_added=checked['sources'], mathematical_prefix_after=696+checked['sources'],
               closed_exports=checked['exports'], declarations=checked['declarations'],
               new_type_operators=len(checked['new_types']), type_witnesses=checked['type_witnesses'],
               registered_units_after=checked['registered_units'], registered_units_before=805,
               new_constants=checked['new_constants'], new_basic_definitions=checked['new_definitions'],
               abbreviations=audit['abbreviations'],
               preserved_axioms=3, preserved_rewrites=34, snapshots=dict(NAT=BASE,LFP=after_counts(plan)),
               source_changes=0, command_inputs=len(result['inputs']), **semantic, **common,
               review_sha256=sha(folder/'checked-replay.json'), result_sha256=checked['result_sha256'],
               runtime_log_sha256=checked['runtime_log_sha256'], audit_sha256=checked['audit_sha256'])
    print(json.dumps(out,sort_keys=True,indent=2))


if __name__=='__main__':
    main()
