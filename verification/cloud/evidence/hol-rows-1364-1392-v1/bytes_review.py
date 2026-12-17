"""Independent source reconstruction for rows 1364–1392.

The two later modules that call the hoist index use a fresh constant.
Match each edited token and independently check the five altered quotations.
Recover every generated line from the pinned upstream bytes, retaining all
ordinary theorems and both prelude declarations in original source order.
"""
import ast
from collections import Counter
import itertools
import json
import re
from pathlib import Path

FIRST,LAST = 1364,1392
AUDITOR,TERMINAL = 'Native_bytes_export_audit','Native_bytes_end'
PREVIOUS = ['Native_scan_export_audit','Native_scan_end']
ARITH = 'Hol_knot_bytes_arithmetic'
ARITH_ROWS = [1381,1390,1391]
ARITH_PIN = '56f086c7f7b845fe5cac4d721aea95aa50fb11e96422b69715ce11350bbfffc9'
CANONICAL = 'bc305691ccf8a6a6431172232aaaeb111c8679faf82ac91c700197fe10ffee73'
INPUT_SHA = '642577ce973f70b08617e7f3b7dffdc953af13e783995342d9da5c01ddc68ed2'
PLAN_SHA = '47cd2fc74e2a06c8f2232fd040f53442d70987680be683bf444e462c30b1a373'
OBSERVER_SHA = 'd09f7c4dd2f085b8236eec0c69f7aca49cce7893a3d1296fd45adaebd5cb1085'
CONTINUATION_SHA = 'd2e65c12af00415740765c57a680f16a0c08451b631eb644252160c4cd25e5e8'
BASE = (3,3169,34,93,3349)
AFTER = (3,3247,34,96,3433)
TYPES = {'source_prepared':0,'source_byte_failure':0,'source_split_byte_failure':0}
TYPED = {1367:'source_prepared',1369:'source_byte_failure',1370:'source_split_byte_failure'}
UPSTREAM = '271aac666fe8b7636bd97fbcb84fb912c0d90095cec0cb8c8fa6c4811b335159'
PRELUDE = 'Source_prelude_bytes'
OLD = 'source_indexBuild'
NEW = 'source_hoistIndexBuild'
TOKEN = re.compile(r"(?<![\w'])source_indexBuild(?![\w'])")
STAGED = {1364:'4843600d5d2f9c1eb783c280d831e674edcac9498e840567ff6b886188d3eedc',
          1366:'f0f4e86fb5dca93a487093d5f0862e36d536d70f7dcb1bf75a616725a5317943'}
USES = ['SOURCE_INDEX_BUILD','SOURCE_HOIST_EDGES','SOURCE_INDEX_BUILD_BOUNDED',
        'SOURCE_H_GROUND','SOURCE_H_GROUND_RUN']


def pin_path(prev):
    return prev.CLOUD.parents[2]/'upstream-con-leche/pins/leanprover-lean4-v4.35.0.prelude.ndjson'


def summary():
    return dict(inductive_relations=[],relation_witnesses=0,deferred_orders=[],contiguous_through=LAST,
                source_changes=2,statements_changed=0,generated_bindings=2,renamed_quotations=5)


def preview_prefix(prev):
    rows = prev.p.d.archive()
    extra = {u for r in rows[FIRST-1:LAST] for u in r['dependency_units']}-{x['unit'] for x in rows}
    return [rows[i-1]['unit'] for i in orders(prev)] + sorted(extra) + [prev.p.ARITH_BASE,prev.p.ARITH,*PREVIOUS]


def orders(prev):
    return prev.s.orders(prev.p) + list(range(prev.s.FIRST,FIRST))


def prerequisites(prev,prior,rows):
    ids = {r['unit']:r['order'] for r in rows}
    expected = orders(prev)
    prev.require(prior[-2:] == PREVIOUS and {prev.p.ARITH,prev.p.ARITH_BASE,'Hol_fast'} <= set(prior)
                 and len(set(u.lower() for u in prior)) == len(prior)
                 and [ids[u] for u in prior if u in ids] == expected
                 and sorted(expected) == list(range(1,FIRST)),'wrong scan registry')
    available = set(prior)
    for i in range(FIRST,LAST+1):
        row = rows[i-1]
        prev.require(row['order'] == i and row['unit'] not in available
                     and set(row['dependency_units']) <= available,'unready module '+str(i))
        available.add(row['unit'])
    prev.require(not {AUDITOR,TERMINAL,ARITH} & available,'repeated bytes support')


def stage(prev,i,data):
    if i not in STAGED:
        return data
    original = data.decode('ascii')
    parts = original.split(chr(96))
    count = 0
    for j in range(1,len(parts),2):
        parts[j],n = TOKEN.subn(NEW,parts[j])
        count += n
    result = chr(96).join(parts)
    prev.require(len(parts)%2 == 1 and count == {1364:4,1366:3}[i]
                 and not TOKEN.search(result) and result.replace(NEW,OLD) == original
                 and prev.digest(result.encode()) == STAGED[i],'wrong hoist replacement')
    return result.encode()


def project(prev,plan):
    prev.require(prev.digest(prev.encoded(plan)) == CANONICAL,'different source inventory')
    declarations,exports = [],[]
    changed,prelude = [],[]
    for entry in plan['expected_exact_declaration_bindings'] + plan['expected_exact_exports']:
        if entry['unit'] == PRELUDE:
            prelude.append(entry)
            continue
        text,n = TOKEN.subn(NEW,entry['quotation'])
        if n:
            prev.require(n == 1 and entry['unit'] in ('Source_hoist_index','Source_hoist_targets')
                         and text.replace(NEW,OLD) == entry['quotation'],'unexpected use of hoist index')
            changed.append(entry['local_name'])
            entry = dict(entry,quotation=text,quotation_sha256=prev.digest(text.encode()))
            if entry.get('head') == OLD:
                entry['head'] = NEW
        (declarations if 'head' in entry else exports).append(entry)
    prev.require(sorted(changed) == sorted(USES) and len(prelude) == 2,'changed hoist or prelude bindings')
    result = dict(plan,prelude_bindings=prelude,expected_inductive_bindings=[],
                  expected_exact_declaration_bindings=declarations,expected_exact_exports=exports)
    prev.require(prev.digest(prev.encoded(result)) == PLAN_SHA,'wrong bytes plan')
    return result


def prelude_source(prev,text,data,bindings):
    first,second = bindings
    blocks, = re.findall(r' let bytes=\[\n(.*?)\] in\n let numerals=',text,flags=re.S)
    rows = blocks.split(';\n')
    extracted = []
    for line in rows:
        prev.require(re.fullmatch(r'  \[[0-9]+(?:;[0-9]+)*\]',line),'bad prelude line')
        extracted.append(bytes(map(int,line[3:-1].split(';'))))
    prev.require(len(rows) == 253 and b'\n'.join(extracted)+b'\n' == data and len(data) == 15700
                 and prev.digest(data) == UPSTREAM,'different upstream bytes')
    prev.require(first == dict(unit=PRELUDE,name=PRELUDE+'.SOURCE_BUILTIN_PRELUDE_LINES',
                               local_name='SOURCE_BUILTIN_PRELUDE_LINES',kind='new_definition',
                               head='source_builtinPreludeLines',
                               generated_byte_table=dict(lines=253,bytes=15700,sha256=UPSTREAM))
                 and text.count('let SOURCE_BUILTIN_PRELUDE_LINES =') == 1
                 and text.count('new_definition(mk_eq(mk_var("source_builtinPreludeLines",') == 1,
                 'changed generated prelude binding')
    name,form,q = prev.p.h.STATEMENT.findall(text)[0]
    prev.require(name == 'SOURCE_BUILTIN_PRELUDE_CHUNKS' and form == 'new_definition'
                 and second == dict(unit=PRELUDE,name=PRELUDE+'.'+name,local_name=name,kind=form,
                                    quotation=q,quotation_sha256=prev.digest(q.encode()),head='source_builtinPreludeChunks')
                 and q == r'source_builtinPreludeChunks=MAP (\l:num list. APPEND l [10]) source_builtinPreludeLines',
                 'changed prelude chunk equation')


def source_review(prev,plan,files):
    p = prev.p
    d,h,require = p.d,p.h,p.require
    require(p.digest(p.encoded(plan['inputs'])) == INPUT_SHA and len(plan['inputs']) == 133
            and [r['order'] for r in plan['ordered_sources']] == list(range(FIRST,LAST+1))
            and plan['proof_acceptance'] is plan['full_port_complete'] is False
            and not plan['expected_abbreviations'] and not plan['expected_inductive_bindings'],
            'different inventory or scope')
    rows = d.archive()
    evidence,cache = {},{}
    for name,pin in plan['inputs'].items():
        path = Path(name)
        require(p.CLOUD.parents[1] in path.parents and '..' not in path.parts,'unexpected source location')
        data = d.read(path,pin)
        if path.suffix == '.ml':
            key = path.stem.lower()
            require(key not in evidence and NEW.encode() not in data,'ambiguous source or occupied alias')
            evidence[key] = data
    require(set(files) == {r['unit'].lower()+'.ml' for r in plan['ordered_sources']},'wrong staged roster')
    visible = plan['interface_plan']['source_visibility_candidates']
    declarations,exports,types,arithmetic = [],[],[],[]
    for row in plan['ordered_sources']:
        i,u = row['order'],row['unit']
        ref,spec = rows[i-1],row['source']
        body = files[u.lower()+'.ml']
        original = evidence[u.lower()]
        require(ref['unit'] == u and spec['path'] == ref['host_source'] and body == stage(prev,i,original)
                and p.digest(original) == spec['sha256'] == spec['historical_sha256'] == ref['host_source_sha256']
                and row['dependencies'] == ref['dependencies'] and row['dependency_units'] == ref['dependency_units']
                and ref['export_arrays'] == row['original_export_arrays'],'different source '+u)
        text = body.decode('ascii')
        h.visible(row,visible[u],text,evidence,cache)
        require(not visible[u]['candidate_additional_opens'],'unexpected inferred opens')
        if re.search(r'\b(?:ARITH_RULE|ARITH_TAC|ASM_ARITH_TAC)\b',h.history.TOKEN.sub(' ',text)):
            arithmetic.append(i)
        local_types = []
        for m in prev.s.DATATYPE.finditer(text):
            name = m[3].split('=')[0].strip()
            require(name == TYPED[i] and [m[1],m[2]] == [name+'_INDUCT',name+'_RECURSION'],
                    'changed bytes type witnesses')
            item = dict(unit=u,name=name,arity=0,quotation=m[3],quotation_sha256=p.digest(m[3].encode()),
                        witnesses=[u+'.'+m[1],u+'.'+m[2]],constructors=[])
            for tag,clause in enumerate(m[3].split('=')[1].split('|')):
                name,*fields = re.findall(r'\([^()]+\)|\w+',clause)
                item['constructors'].append(dict(name=name,tag=tag,arity=len(fields),fields=fields))
            local_types.append(item)
        require(row['type_bindings'] == [r['name'] for r in local_types]
                == ([TYPED[i]] if i in TYPED else []),'changed datatype order')
        types.extend(local_types)
        if i == 1368:
            require(u == PRELUDE and not ref['export_arrays'] and not row['expected_exports']
                    and row['declaration_bindings'] == [x['name'] for x in plan['prelude_bindings']],
                    'changed prelude position')
            prelude_source(prev,text,d.read(pin_path(prev),UPSTREAM),plan['prelude_bindings'])
            continue
        table, = ref['export_arrays']
        label,order = table['array'],table['named_exports']
        listed, = re.findall(r'^let\s+'+re.escape(label)+r'\s*=\s*\[([^\]]*)\]\s*;;',text,re.M)
        require(order and table['textual_name_value_identity']
                and re.sub(r'\s','',listed).strip(';') == ';'.join('"'+n+'",'+n for n in order),
                'wrong export sequence '+u)
        local,heads = {},[]
        for n,form,q in h.STATEMENT.findall(text):
            rec = dict(unit=u,name=u+'.'+n,local_name=n,quotation=q,quotation_sha256=p.digest(q.encode()))
            if form.startswith('prove'):
                require(n not in local,'duplicate proof')
                local[n] = dict(rec,export_array=label)
            else:
                match = re.match(r'\s*\(?\s*(?:![^.]+\.\s*)*(source_\w+)\b',q)
                require(match,'wrong declaration head')
                declarations.append(dict(rec,head=match[1],kind=form.split()[0]))
                heads.append(rec['name'])
        require(set(local) == set(order) and heads == row['declaration_bindings']
                and row['expected_exports'] == [u+'.'+n for n in order],'wrong local bindings '+u)
        exports.extend(local[k] for k in order)
    require(arithmetic == ARITH_ROWS,'changed arithmetic coverage')
    require(types == plan['expected_type_bindings'] and [x['name'] for x in types] == list(TYPES)
            and plan['expected_type_witnesses'] == [n for t in types for n in t['witnesses']],
            'wrong auxiliary bindings')
    require(exports == plan['expected_exact_exports'] and len(exports) == 213
            and declarations == plan['expected_exact_declaration_bindings'] and len(declarations) == 62,
            'changed binding statements')
    require(p.digest(p.encoded(plan)) == PLAN_SHA,'different source plan')


def continuation(prev,units):
    p = prev.p
    rows = p.d.archive()
    prior = [rows[i-1]['unit'] for i in p.h.ORDERS]+p.PREVIOUS
    text = p.h.continuation(prior).decode()
    roster = lambda items:';'.join(map(json.dumps,items))
    p.require(text.count(roster(prior)) == text.count('if List.mem name [] then') == 1,
              'unexpected continuation template')
    text = text.replace(roster(prior),roster(units))
    text = text.replace('Printf.printf "HISTORY_','Printf.printf "BYTES_')
    text = text.replace('emit_state "HISTORY"','emit_state "BYTES"')
    p.require(p.digest(text.encode()) == CONTINUATION_SHA,'changed bytes continuation')
    return text.encode()


def observer(prev,plan,sources):
    d = prev.p.d
    def literal(file,key,pin):
        tree = ast.parse(sources[file])
        value, = [x.value for x in tree.body if isinstance(x,ast.Assign) and getattr(x.targets[0],'id',None) == key]
        result = ast.literal_eval(value)
        prev.require(prev.digest(result.encode()) == pin,'wrong observer literal '+key)
        return result
    # No theorem array at 1368. Retain the two prelude observations before the
    # original unmodified export-array order and every ordinary declaration.
    rows = [row for row in plan['ordered_sources'] if row['order'] != 1368]
    text = d.observer(dict(plan,ordered_sources=rows)).decode().replace('DECODER_','BYTES_')
    marker = 'let witnesses = [\n\n]'
    start = text.index('    match List.filter generated')
    end = text.index('  if hyp th <> [] || frees actual <> []')
    fragment = literal('hol_knot_scan_terms.py','REPARSE',prev.s.REPARSE_SHA).replace('SCAN_','BYTES_')
    text = text[:start]+fragment+text[end:]
    witnesses = ';\n'.join(f'("{n}", {n})' for n in plan['expected_type_witnesses'])
    text = text.replace(marker,'let witnesses = [\n'+witnesses+'\n]')
    support = literal('hol_knot_bytes_prepared.py','SUPPORT',
                      '0ce75a9b93e1e990d1e6ea2824d8bb3023be51f14cbba47c507a7e75e4e4a49d')
    prelude = literal('hol_knot_prelude.py','OBSERVER',
                      '1423c9445a81164764610fab7a35c21a798a44c542329d96a18f6a17ca24d4f3')
    prelude = prelude.replace('@@CHUNK_QUOTE@@',json.dumps(plan['prelude_bindings'][1]['quotation']))
    names = ';'.join('"Source_preparation.SOURCE_PREPARED_'+n+'"' for n in ('DECLS','SYNTH','HOISTED'))
    loop = '  List.iter (fun (name,head,quote,th) ->\n'
    condition = f'    if List.mem name [{names}] then close_prepared name head quote th else\n'
    text = text.replace(loop,loop+condition).replace('let expected_exports = [',support+'let expected_exports = [')
    result = (prelude+text).encode()
    prev.require(prev.digest(result) == OBSERVER_SHA,'different bytes observer')
    return result


def recipe(prev,prior,sources):
    p = prev.p
    for name,pin in p.d.CHECKERS.items():
        p.d.read(p.CLOUD/name,pin)
    p.d.read(p.CLOUD/'hol_knot_tail_sources.py',prev.s.TAIL_PIN)
    import hol_knot_tail_sources as tail
    prev.require(Path(tail.__file__).resolve() == p.CLOUD/'hol_knot_tail_sources.py','wrong inventory selector')
    prerequisites(prev,prior,p.d.archive())
    plan = project(prev,tail.base.select(FIRST,LAST,prior,segment=tail))
    files,opens = {},{ARITH:[]}
    for row in plan['ordered_sources']:
        unit,i = row['unit'],row['order']
        spec = row['source']
        original = p.d.read(tail.base.local(spec['path']),spec['sha256'])
        files[unit.lower()+'.ml'] = stage(prev,i,original)
        opens[unit] = [ARITH] if i in ARITH_ROWS else []
    source_review(prev,plan,files)
    units = list(opens)+[AUDITOR,TERMINAL]
    prev.require(len(set(u.lower() for u in prior+units)) == len(prior+units),'duplicate bytes load')
    arith = ARITH.lower()+'.ml'
    prev.require(prev.digest(sources[arith]) == ARITH_PIN,'different byte arithmetic')
    files[arith] = sources[arith]
    files[AUDITOR.lower()+'.ml'] = observer(prev,plan,sources)
    files[TERMINAL.lower()+'.ml'] = b'let () = print_endline "BYTES_END"\n'
    files['knot-plan.json'] = p.encoded(plan)
    return plan,files,units,opens,continuation(prev,units)


def fixture(prev,sources):
    plan,files,units,opens,block = recipe(prev,preview_prefix(prev),sources)
    jobs = 6+sum((len(list(g))+15)//16 for _,g in itertools.groupby(opens.values()))
    bodies = Counter(x['kind'] for x in plan['expected_exact_declaration_bindings']+plan['prelude_bindings'])
    prev.require(jobs == 12 and bodies == Counter(new_definition=47,new_recursive_definition=17),
                 'wrong schedule or declaration counts')
    return dict(first=FIRST,last=LAST,sources=len(plan['ordered_sources']),units=len(units),
                exports=len(plan['expected_exact_exports']),declarations=len(plan['expected_exact_declaration_bindings']),
                type_witnesses=len(plan['expected_type_witnesses']),**summary(),
                plan_sha256=prev.digest(files['knot-plan.json']),observer_sha256=prev.digest(files[AUDITOR.lower()+'.ml']),
                continuation_sha256=prev.digest(block),expected_commands=jobs,expected_abbreviation_snapshots=len(units)+1,
                expected_new_constants=84,expected_new_definitions=78,expected_new_types=TYPES,bodies=bodies,
                plan_inputs=len(plan['inputs']),source_bytes=sum(len(files[u.lower()+'.ml']) for u in units[1:-2]),
                upstream_sha256=UPSTREAM,arithmetic_sha256=ARITH_PIN,source_only=True,preview_only=True,
                predecessor_checked=False,component_replay_accepted=False,proof_acceptance=False,full_port_complete=False)
