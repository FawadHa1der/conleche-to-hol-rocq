"""Independent split replay plan, tactic scope, and exact witness expectations.

No proof tools, build receipts or live state are consulted by --offline.
A source-only result gives no execution credit.
"""
import argparse
from collections import Counter
from hashlib import sha256
import importlib.util
import itertools
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
CLOUD = (HERE.parents[1] if HERE.parent.name == 'evidence'
         else Path('/workspace/conleche-to-hol-rocq/verification/cloud'))
REFERENCE = CLOUD/'evidence'/'hol-rows-1002-1128-v1'
BASE_PIN = 'a91031044f5ad50fb49a8838042e065c93b8022fef0edb29d3a259b18c39507e'


def verified_source():
    p = REFERENCE/'history_review.py'
    raw = p.read_bytes()
    if p.resolve(strict=True) != p or sha256(raw).hexdigest() != BASE_PIN:
        raise ValueError('different history source reviewer')
    module = importlib.util.module_from_spec(importlib.util.spec_from_file_location('_history',p))
    exec(compile(raw,str(p),'exec'),vars(module))
    return module


h = verified_source()
d = h.decoder
require,digest,encoded = h.require,h.digest,h.encoded
FIRST,LAST = 1129,1350
AUDITOR,TERMINAL = 'Native_split_export_audit','Native_split_end'
PREVIOUS = [h.AUDITOR,h.TERMINAL]
PLAN_SHA = '63eb2a9367301a4146912cd5bf3b4b5a01fc9d37b5a8b33489765e96a8736106'
INPUT_SHA = '5e6cb0cd27cc321b385f0ac10d8d7276f338782b972f86d90f427d2bba7cefcf'
ORIGINAL_OBSERVER = 'e1296fa4046d3f49aab671ddcbae561dee91ae4b6b907b934ccc8e3bee7c1ba9'
OBSERVER_SHA = '96c1645d5d0b11f22e2d2ea84c6ad9bf3a2d788e47fd4f300a981fa7d69b15a1'
fresh = h.load('_split_fresh_review','hol-rows-716-1001-v3/decoder_review.py',
               'fe78326b355a97b3717628180bbdfbb6cba967960809820d10838a430ed312d9')
CONTINUATION_SHA = '3b7a8f6f760a219209f0968a712b16d7dd8899df0579747643494af3afb4491a'
ARITH = 'Hol_knot_install_arithmetic'
ARITH_PIN = 'ec677bb9f50c812d85afe659649d1136ac9259bc66886dc4010ba74e612db81f'
ARITH_BASE = 'Hol_knot_arithmetic'
BASE_ARITH_PIN = '5a62be80f0c21cb7a089f8ffbc71edcf0a9ded9a700cc789f98b9521fd4cb20f'
ARITHMETIC = CLOUD/(ARITH.lower()+'.ml')
ARITH_ROWS = (1275,1290,1292,1301,1318,1324,1326,1328,1329,1346)
TYPE = 'source_split_pending'
CONSTRUCTOR = 'SourceSplitPending'
TUNIT = 'Source_split_install'
TYPE_SHA = 'a2f888cce7466e4a35ed6a24c1871d0dbd05ef745947a95cd7e0bb3538957aea'
RELATIONS = {
    1308:('Source_split_trace','source_splitInstallRun','source_split_install_run',
          '5746047f285aa7e92e19324dec7a0fa1582a039ecf89da36fc9f626dc3cb6519'),
    1314:('Source_fueled_split','source_fueledSplitRun','source_fueled_split_run',
          '7d09962d1ad340ff5eec5fa7b120ccf547edd50bfc40dcc1ca9a315194c21392'),
    1349:('Source_actual_cached_install_run','source_actualCachedInstallRun','source_actual_cached_install_run',
          '7445e691f32b472519fd2d1f2d674f35eab3ecb3e645e8b8be3298cdb6790fd6'),
}
HEADS = [r[1] for r in RELATIONS.values()]
TYPE_NAMES = [TUNIT+'.'+TYPE+'_'+k for k in ('INDUCT','RECURSION')]
REGISTRY = {u:[u+'.'+prefix+'_'+x for x in ('rules','induct','cases')] for u,_,prefix,_ in RELATIONS.values()}
NAMES = TYPE_NAMES + [name for trio in REGISTRY.values() for name in trio]
BASE = (3,2715,34,83,2875)
AFTER = (3,2907,34,84,3069)
FIXES = {
    1308:['SOURCE_SPLIT_INSTALL_RUN_FOLD'],
    1314:['SOURCE_FUELED_SPLIT_NIL','SOURCE_FUELED_SPLIT_CONS'],
    1341:['SOURCE_ACTUAL_CACHED_BLOCK_INDS_DATA'],
    1342:['SOURCE_ACTUAL_CACHED_CTOR_PREFIX_FRESH','SOURCE_ACTUAL_CACHED_PASS_CTOR_PUSHES_FRESH'],
    1349:['SOURCE_ACTUAL_CACHED_INSTALL_RUN_NIL','SOURCE_ACTUAL_CACHED_INSTALL_RUN_CONS'],
}
STAGED = {
    1308:'0d5743a217814db6a44ba143891a1dfec9353da844ef82b961a6799cb69b630c',
    1314:'05391c894dfe590dc93e58552eedec60941119b2da433f4b3787bb9dc43433ec',
    1341:'0e63b06fb4081192925222be1f52542f6e418935949b2757b393c07b8e3a9404',
    1342:'dac1023485d0f191db69d6301ad642ba25596401ae26169a01b9eab86e6f25c6',
    1349:'1ee68b5bea73b63bf76defd03119f39ce5c2c4a0d843a19a83ed0df21dabb165',
}


def changes():
    rows = d.archive()
    names = {i:rows[i-1]['unit'] for i in FIXES}
    return dict(source_changes=len(FIXES),statements_changed=0,changed_modules=list(names.values()),
                tactic_changes=[key for group in FIXES.values() for key in group],
                original_source_sha256={u:rows[i-1]['host_source_sha256'] for i,u in names.items()},
                staged_source_sha256={u:STAGED[i] for i,u in names.items()})


def preview_prefix():
    rows = d.archive()
    extra = {u for r in rows[FIRST-1:LAST] for u in r['dependency_units']}-{x['unit'] for x in rows}
    ordered = [i for i in range(1,1002) if i not in h.RESTORED]+list(h.ORDERS)
    return [rows[i-1]['unit'] for i in ordered]+sorted(extra)+[ARITH_BASE,*PREVIOUS]


def prerequisites(prior,rows):
    ids = {r['unit']:r['order'] for r in rows}
    expected = [i for i in range(1,1002) if i not in h.RESTORED]+list(h.ORDERS)
    require(prior[-2:] == PREVIOUS and ARITH_BASE in prior and 'Hol_fast' in prior
            and len(set(u.lower() for u in prior)) == len(prior)
            and [ids[u] for u in prior if u in ids] == expected
            and sorted(expected) == list(range(1,FIRST)),'bad prior registry')
    available = set(prior)
    for i in range(FIRST,LAST+1):
        row = rows[i-1]
        require(row['order'] == i and row['unit'] not in available
                and set(row['dependency_units']) <= available,'unavailable compiler dependency '+str(i))
        available.add(row['unit'])
    require(not {AUDITOR,TERMINAL,ARITH} & available,'repeated support or observer')


def staged(index,original):
    """Restrict each tactic substitution to one named proof at its checked literal site."""
    raw = original.decode('ascii')
    for name in FIXES[index]:
        left = raw.index('let '+name+' = prove\n')
        end = raw.index(';;',left)
        part = raw[left:end]
        found = h.STATEMENT.match(part)
        require(found and found[1] == name,'wrong proof site')
        tactics = part[found.end():]
        if index in (1341,1342):
            require(tactics.count('MAP_MAP') == tactics.count('MAP_MAP;o_DEF') == 1,'wrong MAP composition site')
            start = left+found.end()+tactics.index('MAP_MAP')
            raw = raw[:start]+'GSYM MAP_o'+raw[start+len('MAP_MAP'):]
            continue
        prefix = RELATIONS[index][2]+'_cases'
        spot = 'REWRITE_TAC['+prefix+';'
        require(tactics.count(spot) == 1 and tactics.startswith(
                ',\n  LIST_INDUCT_TAC THENL\n   ['+spot if index == 1308 else ',\n  '+spot),
                'wrong cases conversion')
        dist = '    ' if index == 1308 else '  '
        narrowed = 'REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV['+prefix+'] THEN\n'+dist+'REWRITE_TAC['
        start = left+found.end()+tactics.index(spot)
        raw = raw[:start]+narrowed+raw[start+len(spot):]
    result = raw.encode()
    require(digest(result) == STAGED[index] and h.STATEMENT.findall(raw) == h.STATEMENT.findall(original.decode())
            and re.findall(rb'\x60[^\x60]*\x60',result) == re.findall(rb'\x60[^\x60]*\x60',original),
            'different staged tactics or propositions')
    return result


def special(index,unit,source):
    if index == 1307:
        m, = re.finditer(r'^let\s+(\w+)\s*,\s*(\w+)\s*=\s*define_type\s*"([^"]+)";;',source,re.M)
        require(unit == TUNIT and source.count('define_type') == 1 and digest(m[3].encode()) == TYPE_SHA
                and [unit+'.'+m[k] for k in (1,2)] == TYPE_NAMES
                and not h.STATEMENT.search(source[:m.start()]),'different pending datatype')
        ctor = dict(name=CONSTRUCTOR,arity=3,tag=0,fields=['source_split_group','num','num'])
        return dict(name=TYPE,unit=TUNIT,arity=0,quotation=m[3],quotation_sha256=TYPE_SHA,
                    constructors=[ctor],witnesses=TYPE_NAMES)
    label,head,_,pin = RELATIONS[index]
    m, = re.finditer(r'^let\s+(\w+)\s*,\s*(\w+)\s*,\s*(\w+)\s*=\s*new_inductive_definition'
                     r'\s*\x60([^\x60]+)\x60;;',source,re.M)
    require(label == unit and source.count('new_inductive_definition') == 1 and digest(m[4].encode()) == pin
            and [unit+'.'+m[k] for k in (1,2,3)] == REGISTRY[unit]
            and not h.STATEMENT.search(source[:m.start()]),'different relation rules or registration')
    return dict(order=index,unit=unit,head=head,kind='new_inductive_definition',quotation=m[4],
                quotation_sha256=pin,witnesses=REGISTRY[unit])


def source_review(plan,files):
    require(digest(encoded(plan['inputs'])) == INPUT_SHA and len(plan['inputs']) == 678
            and [r['order'] for r in plan['ordered_sources']] == list(range(FIRST,LAST+1))
            and plan['proof_acceptance'] is plan['full_port_complete'] is False
            and plan['expected_type_witnesses'] == TYPE_NAMES and not plan['expected_abbreviations'],
            'different inventory or scope')
    rows = d.archive()
    evidence,cache = {},{}
    for name,pin in plan['inputs'].items():
        path = Path(name)
        require(CLOUD.parents[1] in path.parents and '..' not in path.parts,'unexpected source location')
        data = d.read(path,pin)
        if path.suffix == '.ml':
            key = path.stem.lower()
            require(key not in evidence,'ambiguous source')
            evidence[key] = data
    require(set(files) == {r['unit'].lower()+'.ml' for r in plan['ordered_sources']},'wrong staged roster')
    visible = plan['interface_plan']['source_visibility_candidates']
    declarations,exports,relations,types,arithmetic = [],[],[],[],[]
    for row in plan['ordered_sources']:
        i,u = row['order'],row['unit']
        ref,spec = rows[i-1],row['source']
        original = evidence[u.lower()]
        require(ref['unit'] == u and spec['path'] == ref['host_source']
                and digest(original) == spec['sha256'] == spec['historical_sha256'] == ref['host_source_sha256']
                and row['dependencies'] == ref['dependencies'] and row['dependency_units'] == ref['dependency_units']
                and ref['export_arrays'] == row['original_export_arrays']
                and row['type_bindings'] == ([TYPE] if i == 1307 else []),'different source '+u)
        body = files[u.lower()+'.ml']
        require(body == (staged(i,original) if i in FIXES else original),'wrong staged file '+u)
        text = body.decode('ascii')
        h.visible(row,visible[u],text,evidence,cache)
        masked = h.history.TOKEN.sub(' ',text)
        if re.search(r'\b(?:ARITH_RULE|ASM_ARITH_TAC)\b',masked):
            arithmetic.append(i)
        if i in RELATIONS:
            relations.append(special(i,u,text))
        elif i == 1307:
            types.append(special(i,u,text))
        else:
            require(not re.search(r'\b(?:define_type|new_inductive_definition)\b',masked),
                    'unexpected type or relation')
        table, = ref['export_arrays']
        label,order = table['array'],table['named_exports']
        listed, = re.findall(r'^let\s+'+re.escape(label)+r'\s*=\s*\[([^\]]*)\]\s*;;',text,re.M)
        require(order and table['textual_name_value_identity']
                and re.sub(r'\s','',listed).strip(';') == ';'.join('"'+n+'",'+n for n in order)
                and row['expected_exports'] == [u+'.'+n for n in order],'wrong export sequence '+u)
        local,heads = {},[]
        for n,form,q in h.STATEMENT.findall(text):
            rec = dict(unit=u,name=u+'.'+n,local_name=n,quotation=q,quotation_sha256=digest(q.encode()))
            if form.startswith('prove'):
                require(n not in local,'duplicate proof')
                local[n] = dict(rec,export_array=label)
            else:
                match = re.match(r'\s*\(?\s*(?:![^.]+\.\s*)*(source_\w+)\b',q)
                require(match,'wrong declaration head')
                declarations.append(dict(rec,head=match[1],kind=form.split()[0]))
                heads.append(rec['name'])
        require(set(local) == set(order) and heads == row['declaration_bindings'],'wrong local binding set '+u)
        exports.extend(local[k] for k in order)
    require(tuple(arithmetic) == ARITH_ROWS,'wrong installer arithmetic coverage')
    require(types == plan['expected_type_bindings'] and relations == plan['expected_inductive_bindings'],
            'wrong auxiliary bindings')
    require(exports == plan['expected_exact_exports'] and len(exports) == 780
            and declarations == plan['expected_exact_declaration_bindings'] and len(declarations) == 187,
            'changed declaration or theorem statements')
    require(digest(encoded(plan)) == PLAN_SHA,'different source plan')


def assemble(plan,template):
    text = template(plan).decode()
    marker = 'let witnesses = [\n\n]'
    spot = '    if hyp th <> [] || frees (concl th) <> [] then failwith ("open type witness " ^ name);'
    require(text.count(marker) == text.count(spot) == 1 and text.count('Printf.printf "DECODER_') == 4,
            'different observer template')
    witnesses = ';\n'.join(f'("{name}", {name})' for name in NAMES)
    lines = []
    for entry in plan['expected_inductive_bindings']:
        name = entry['witnesses'][0]
        head,quote = entry['head'],json.dumps(entry['quotation'])
        lines.append(f'  if name = "{name}" then check "RULES" name (recursive name "{head}" {quote}) th;')
    text = text.replace(marker,'let witnesses = [\n'+witnesses+'\n]').replace(spot,'\n'.join(lines+[spot]))
    text = text.replace('Printf.printf "DECODER_','Printf.printf "SPLIT_')
    text = text.replace('print_endline "DECODER_COMPLETE"','print_endline "SPLIT_COMPLETE"')
    return text.encode()


def observer(plan):
    original = assemble(plan,d.observer)
    result = assemble(plan,fresh.observer)
    require(digest(original) == ORIGINAL_OBSERVER and digest(result) == OBSERVER_SHA,
            'different split observer')
    return result


def continuation(units):
    """Use the frozen history continuation, replacing only load names, protocol and registry."""
    rows = d.archive()
    previous = [rows[i-1]['unit'] for i in h.ORDERS]+PREVIOUS
    text = h.continuation(previous).decode()
    roster = lambda names:';'.join(map(json.dumps,names))
    require(text.count(roster(previous)) == text.count('if List.mem name [] then') == 1,
            'unexpected registry template')
    text = text.replace(roster(previous),roster(units))
    text = text.replace('if List.mem name [] then','if List.mem name ['+roster(REGISTRY)+'] then')
    text = text.replace('Printf.printf "HISTORY_','Printf.printf "SPLIT_')
    text = text.replace('emit_state "HISTORY"','emit_state "SPLIT"')
    require(digest(text.encode()) == CONTINUATION_SHA,'wrong split continuation')
    return text.encode()


def recipe(prior):
    for name,pin in d.CHECKERS.items():
        d.read(CLOUD/name,pin)
    d.read(CLOUD/(ARITH_BASE.lower()+'.ml'),BASE_ARITH_PIN)
    support = d.read(ARITHMETIC,ARITH_PIN)
    require(b'if hyp th <> [] || not (aconv (concl th) tm)' in support
            and b'Hol_knot_arithmetic.ARITH_RULE tm' in support,'wrong arithmetic fallback')
    prerequisites(prior,d.archive())
    plan = d.catalog.select(FIRST,LAST,prior)
    files,opens = {},{ARITH:[]}
    table = plan['interface_plan']['source_visibility_candidates']
    for row in plan['ordered_sources']:
        index,unit = row['order'],row['unit']
        source = row['source']
        raw = d.read(d.catalog.base.local(source['path']),source['sha256'])
        files[unit.lower()+'.ml'] = staged(index,raw) if index in FIXES else raw
        opens[unit] = list(table[unit]['candidate_additional_opens'])+([ARITH] if index in ARITH_ROWS else [])
    source_review(plan,files)
    units = list(opens)+[AUDITOR,TERMINAL]
    require(len(set(u.lower() for u in prior+units)) == len(prior+units),'duplicate split load')
    files[ARITH.lower()+'.ml'] = support
    files[AUDITOR.lower()+'.ml'] = observer(plan)
    files[TERMINAL.lower()+'.ml'] = b'let () = print_endline "SPLIT_END"\n'
    files['knot-plan.json'] = encoded(plan)
    return plan,files,units,opens,continuation(units)


def source_fixture():
    plan,files,units,opens,control = recipe(preview_prefix())
    jobs = 6+sum((len(list(g))+15)//16 for _,g in itertools.groupby(opens.values()))
    bodies = Counter(x['kind'] for x in plan['expected_exact_declaration_bindings'])
    require(jobs == 114 and bodies == Counter(new_definition=133,new_recursive_definition=54),
            'wrong schedule or declaration counts')
    return dict(first=FIRST,last=LAST,sources=len(plan['ordered_sources']),units=len(units),
                exports=len(plan['expected_exact_exports']),declarations=len(plan['expected_exact_declaration_bindings']),
                type_witnesses=len(TYPE_NAMES),relation_witnesses=len(NAMES)-len(TYPE_NAMES),inductive_relations=HEADS,
                plan_sha256=digest(files['knot-plan.json']),observer_sha256=digest(files[AUDITOR.lower()+'.ml']),
                continuation_sha256=digest(control),expected_commands=jobs,expected_abbreviation_snapshots=len(units)+1,
                expected_new_constants=194,expected_new_definitions=192,expected_new_types={TYPE:0},bodies=bodies,
                plan_inputs=len(plan['inputs']),source_bytes=sum(len(files[u.lower()+'.ml']) for u in units[1:-2]),
                contiguous_through=LAST,deferred_orders=[],**changes(),
                source_only=True,preview_only=True,predecessor_checked=False,component_replay_accepted=False,
                proof_acceptance=False,full_port_complete=False)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--offline',action='store_true',required=True)
    parser.parse_args()
    print(json.dumps(source_fixture(),indent=2,sort_keys=True))
