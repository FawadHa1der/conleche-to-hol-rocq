"""Source and observer reconstruction for Scan through Source_used_constants.

The caller authenticates the controls before loading this module. Only
published inputs are read to prepare the offline fixture.
"""
import ast
from collections import Counter
import itertools
import json
import re
from pathlib import Path

FIRST,LAST = 1351,1363
AUDITOR,TERMINAL = 'Native_scan_export_audit','Native_scan_end'
PREVIOUS = ['Native_split_export_audit','Native_split_end']
TAIL_PIN = 'b63e7a8c2843f17c8086c269a5dbe159f78bf2849cd4c2b80c984224bb7520ba'
CANONICAL = '89b3260fdaaf232cda6d5f04bd5d41f856c5838cccbe99f3355639b8a2e14f58'
PLAN_SHA = '9de0151e73884bded0671790a85a78b74ac5177a96c4cc066169ae2db2ea3b38'
INPUT_SHA = '21e65076fd39565dc9cd8ec9eb592492fb64eb1923709500cf805f1d158bd1ca'
OBSERVER_SHA = '8a88d5ea1fc1faa750fda920b4919458b715d875621baa44cdc857277372e8e4'
CONTINUATION_SHA = '0f90c2faab5fb6caf65ef249c0f09fdac329b174299be1a7ff490c414bb531f1'
REPARSE_SHA = '2f433ee8a0d96c305c141f9b02f980a098371f228cbd260977de62e5e60898e3'
DIRECT = {'Scan':5,'Export_c':9,'Full_false':8}
PAIRED = {'scan_list_step':(1,1,1,2),'scan_obj_step':(1,1,1,3),
          'scan_line_step':(1,3),'source_hKeyLt':(3,3)}
TYPES = {'scan_result':1,'scan_step':2,'scan_value':0,'full_line':0,
         'full_failure':0,'full_pipeline_failure':0}
BASE = (3,2907,34,84,3069)
# 208 ordinary equations, 34 primitive bodies for nonnested types, 20 for
# scan_value, and 18 type abstraction/representation constants.
AFTER = (3,3169,34,93,3349)
DATATYPE = re.compile(r'^let\s+(\w+)\s*,\s*(\w+)\s*=\s*define_type\s*"([^"]+)";;',re.M)


def preview_prefix(p):
    rows = p.d.archive()
    extra = {u for r in rows[FIRST-1:LAST] for u in r['dependency_units']}-{x['unit'] for x in rows}
    return [rows[i-1]['unit'] for i in orders(p)] + sorted(extra) + [p.ARITH_BASE,p.ARITH,*PREVIOUS]


def orders(p):
    head = [i for i in range(1,1002) if i not in p.h.RESTORED]
    return head + list(p.h.ORDERS) + list(range(p.FIRST,FIRST))


def prerequisites(p,prior,rows):
    ids = {r['unit']:r['order'] for r in rows}
    expected = orders(p)
    p.require(prior[-2:] == PREVIOUS and {p.ARITH,p.ARITH_BASE,'Hol_fast'} <= set(prior)
              and len(set(u.lower() for u in prior)) == len(prior)
              and [ids[u] for u in prior if u in ids] == expected
              and sorted(expected) == list(range(1,FIRST)),'wrong split registry')
    available = set(prior)
    for i in range(FIRST,LAST+1):
        row = rows[i-1]
        p.require(row['order'] == i and row['unit'] not in available
                  and set(row['dependency_units']) <= available,'unready module '+str(i))
        available.add(row['unit'])
    p.require(not {AUDITOR,TERMINAL} & available,'repeated scan observer')


def datatype(p,u,match):
    name,body = match[3].split('=')
    name = name.strip()
    p.require([match[1],match[2]] == [name+'_INDUCT',name+'_RECURSION'],'wrong witness names')
    constructors = []
    for i,clause in enumerate(body.split('|')):
        # Preserve balanced tuple fields as one constructor parameter.
        ctor,*fields = re.findall(r'\S+',re.sub(r'\s+',' ',clause.strip()))
        depth = arity = 0
        for field in fields:
            arity += int(depth == 0)
            depth += field.count('(')-field.count(')')
            p.require(depth >= 0,'unmatched tuple')
        p.require(depth == 0,'unterminated tuple')
        constructors.append(dict(name=ctor,arity=arity,tag=i))
    return dict(unit=u,name=name,arity=TYPES[name],quotation=match[3],quotation_sha256=p.digest(match[3].encode()),
                constructors=constructors,witnesses=[u+'.'+n for n in match.groups()[:2]])


def source_review(p,plan,files):
    d,h,require = p.d,p.h,p.require
    require(p.digest(p.encoded(plan['inputs'])) == INPUT_SHA and len(plan['inputs']) == 41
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
            require(key not in evidence,'ambiguous source')
            evidence[key] = data
    require(set(files) == {r['unit'].lower()+'.ml' for r in plan['ordered_sources']},'wrong staged roster')
    visible = plan['interface_plan']['source_visibility_candidates']
    declarations,exports,types = [],[],[]
    for row in plan['ordered_sources']:
        i,u = row['order'],row['unit']
        ref,spec = rows[i-1],row['source']
        body = files[u.lower()+'.ml']
        require(ref['unit'] == u and spec['path'] == ref['host_source']
                and body == evidence[u.lower()]
                and p.digest(body) == spec['sha256'] == spec['historical_sha256'] == ref['host_source_sha256']
                and row['dependencies'] == ref['dependencies'] and row['dependency_units'] == ref['dependency_units']
                and ref['export_arrays'] == row['original_export_arrays'],'different source '+u)
        text = body.decode('ascii')
        h.visible(row,visible[u],text,evidence,cache)
        local_types = [datatype(p,u,m) for m in DATATYPE.finditer(text)]
        require(row['type_bindings'] == [r['name'] for r in local_types],'changed datatype order')
        types.extend(local_types)
        if u in DIRECT:
            require(not ref['export_arrays'] and i <= 1353,'unexpected direct proof array')
            label = None
        else:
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
                match = re.match(r'\s*\(?\s*(?:![^.]+\.\s*)*((?:source|scan|sk|full)_\w+)\b',q)
                require(match,'wrong declaration head')
                declarations.append(dict(rec,head=match[1],kind=form.split()[0]))
                heads.append(rec['name'])
        if u in DIRECT:
            order = list(local)
            require(len(order) == DIRECT[u],'missing direct proof')
        require(set(local) == set(order) and heads == row['declaration_bindings']
                and row['expected_exports'] == [u+'.'+n for n in order],'wrong local bindings '+u)
        exports.extend(local[k] for k in order)
    require(types == plan['expected_type_bindings'] and [x['name'] for x in types] == list(TYPES)
            and plan['expected_type_witnesses'] == [n for t in types for n in t['witnesses']],
            'wrong auxiliary bindings')
    require(exports == plan['expected_exact_exports'] and len(exports) == 82
            and declarations == plan['expected_exact_declaration_bindings'] and len(declarations) == 208
            and [x['head'] for x in declarations if x['kind'] == 'new_definition'
                 and ',' in x['quotation'].split('=')[0]] == list(PAIRED),'changed binding statements')
    require(p.digest(p.encoded(plan)) == PLAN_SHA,'different source plan')


def observer(p,plan,term_bytes):
    # Reuse the predecessor's exact array, declaration and literal rendering.
    # Insert direct name references separately, in original source order.
    rows = plan['ordered_sources']
    text = p.d.observer(dict(plan,ordered_sources=rows[3:])).decode()
    marker = 'let witnesses = [\n\n]'
    anchor = 'let actual_exports = List.concat [\n'
    p.require(text.count(marker) == text.count(anchor) == 1,'different observer template')
    refs = lambda names:';\n'.join(f'("{name}", {name})' for name in names)
    direct = ';\n'.join('['+refs([n])+']' for row in rows[:3] for n in row['expected_exports'])
    text = text.replace(marker,'let witnesses = [\n'+refs(plan['expected_type_witnesses'])+'\n]')
    text = text.replace(anchor,anchor+direct+';\n')
    def fragment_value(data,name):
        node, = [n for n in ast.parse(data).body if isinstance(n,ast.Assign)
                 and n.targets[0].id == name]
        return ast.literal_eval(node.value)
    term_source,sorted_source = term_bytes
    fragment = fragment_value(term_source,'REPARSE')
    support = fragment_value(sorted_source,'SUPPORT')
    p.require(p.digest(support.encode()) == 'd02ac3fcdd3a95319de3c8aeeef8b91578fb22c2354515d16762c051d05f59de',
              'changed sorted recursion observer')
    anchor = '  List.iter (fun (name,head,quote,th) ->\n'
    condition = '    if name = "Source_sort_merge.SOURCE_SORTED" then close_sorted name head quote th else\n'
    text = text.replace(anchor,anchor+condition).replace('let expected_exports = [',support+'let expected_exports = [')
    p.require(p.digest(fragment.encode()) == REPARSE_SHA,'changed type renaming observer')
    start = text.index('    match List.filter generated')
    end = text.index('  if hyp th <> [] || frees actual <> []')
    raw = (text[:start]+fragment+text[end:]).replace('DECODER_','SCAN_').encode()
    p.require(p.digest(raw) == OBSERVER_SHA,'changed frontend observer')
    return raw


def continuation(p,units):
    rows = p.d.archive()
    previous = [rows[i-1]['unit'] for i in p.h.ORDERS]+p.PREVIOUS
    text = p.h.continuation(previous).decode()
    roster = lambda names:';'.join(map(json.dumps,names))
    p.require(text.count(roster(previous)) == text.count('if List.mem name [] then') == 1,
              'unexpected registry template')
    text = text.replace(roster(previous),roster(units))
    text = text.replace('Printf.printf "HISTORY_','Printf.printf "SCAN_')
    text = text.replace('emit_state "HISTORY"','emit_state "SCAN"')
    p.require(p.digest(text.encode()) == CONTINUATION_SHA,'wrong frontend continuation')
    return text.encode()


def recipe(p,prior,term_bytes):
    for name,pin in p.d.CHECKERS.items():
        p.d.read(p.CLOUD/name,pin)
    p.d.read(p.CLOUD/'hol_knot_tail_sources.py',TAIL_PIN)
    import hol_knot_tail_sources as tail
    p.require(Path(tail.__file__).resolve() == p.CLOUD/'hol_knot_tail_sources.py','wrong inventory selector')
    prerequisites(p,prior,p.d.archive())
    plan = tail.base.select(FIRST,LAST,prior,segment=tail)
    p.require(p.digest(p.encoded(plan)) == CANONICAL,'different source inventory')
    files,opens,types = {},{},[]
    table = plan['interface_plan']['source_visibility_candidates']
    for row in plan['ordered_sources']:
        unit = row['unit']
        spec = row['source']
        data = p.d.read(tail.base.local(spec['path']),spec['sha256'])
        files[unit.lower()+'.ml'] = data
        types.extend(datatype(p,unit,m) for m in DATATYPE.finditer(data.decode()))
        opens[unit] = table[unit]['candidate_additional_opens']
    plan.update(expected_type_bindings=types,expected_inductive_bindings=[])
    p.require({k:v for k,v in opens.items() if v} == {'Export_c':['Scan'],'Full_false':['Export_c','Scan']},
              'different inferrable opens')
    source_review(p,plan,files)
    units = list(opens)+[AUDITOR,TERMINAL]
    p.require(len(set(u.lower() for u in prior+units)) == len(prior+units),'duplicate scan load')
    files[AUDITOR.lower()+'.ml'] = observer(p,plan,term_bytes)
    files[TERMINAL.lower()+'.ml'] = b'let () = print_endline "SCAN_END"\n'
    files['knot-plan.json'] = p.encoded(plan)
    return plan,files,units,opens,continuation(p,units)


def fixture(p,term_bytes):
    plan,files,units,opens,block = recipe(p,preview_prefix(p),term_bytes)
    jobs = 6+sum((len(list(g))+15)//16 for _,g in itertools.groupby(opens.values()))
    bodies = Counter(x['kind'] for x in plan['expected_exact_declaration_bindings'])
    p.require(jobs == 10 and bodies == Counter(new_definition=174,new_recursive_definition=34),
              'wrong schedule or declaration counts')
    return dict(first=FIRST,last=LAST,sources=len(plan['ordered_sources']),units=len(units),
                exports=len(plan['expected_exact_exports']),declarations=len(plan['expected_exact_declaration_bindings']),
                type_witnesses=len(plan['expected_type_witnesses']),relation_witnesses=0,inductive_relations=[],
                plan_sha256=p.digest(files['knot-plan.json']),observer_sha256=p.digest(files[AUDITOR.lower()+'.ml']),
                continuation_sha256=p.digest(block),expected_commands=jobs,expected_abbreviation_snapshots=len(units)+1,
                expected_new_constants=280,expected_new_definitions=262,expected_new_types=9,bodies=bodies,
                plan_inputs=len(plan['inputs']),source_bytes=sum(len(files[u.lower()+'.ml']) for u in units[:-2]),
                contiguous_through=LAST,deferred_orders=[],source_changes=0,statements_changed=0,
                direct_proofs=[e['name'] for e in plan['expected_exact_exports'] if not e['export_array']],
                paired_definitions=PAIRED,source_only=True,preview_only=True,predecessor_checked=False,
                component_replay_accepted=False,proof_acceptance=False,full_port_complete=False)
