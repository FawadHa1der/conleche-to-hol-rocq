"""Rebuild every target from its original catalog row and explicit proof array.

No production target adapter, driver or prior build is used here. A preview
constructs only the expected recipe. Runtime provenance requires review.py.
"""
import ast
from collections import Counter
import json
from pathlib import Path
import re

FIRST,LAST = 1405,1417
AUDITOR,TERMINAL = 'Native_final_export_audit','Native_final_end'
PREVIOUS = ['Native_committed_export_audit','Native_committed_end']
BASE = (3,3362,34,99,3554)
AFTER = (3,3431,34,100,3625)
INPUT_SHA = 'd869ef5119b8d70e9e8becf6ca866431bbb3a94257decc3439c72aa246817a8f'
PLAN_SHA = '687a79d4688ac9d5ab537bddeaffcdfee34dae178d6ab7cd690cdb10b5dcc1d4'
OBSERVER_SHA = '9eb442d3e455cf4224fc8311665fab74b7bfcc1731265d25760197b814d88991'
ORIGINAL_OBSERVER = '29d7d099b2f5c6aff3e63977557c5f141391a3b3ad9717c98289f8f62a6e9a38'
CONTINUATION_SHA = '23f3fc57bd27b6e5951e9729f0c3e598721987b2e82a631d6fe617f6d797b850'
CATALOG_SHA = 'aee92daa2b854e9c0c8f1218bd8cf7ea224ab9422ffe10e081ee3a03b3cdcdf5'
SCHEDULE_SHA = 'fbf5d383ce3598df1bbde67de17cce1073954801e0cc3453cb238dadd5da2efc'
EXPORTS_SHA = '967edfd7fb1e64e35522a14091a8d3244326914010d394e197e4f08487bf596b'
DECLARATIONS_SHA = 'e3160eb47d34e44ca086f2d26571676b21fc96e28be9dbbb91b87b8e5aa82ec3'
TYPE_SHA = '2dd6fb3a7062b989377954fa34cfc85f11a053069bb10b8c472f036bf5c33a22'
CALLS = 'source_promise_calls'
CONSTRUCTOR = 'SourcePromiseCalls'
UNIT = 'Source_actual_promise_knot_calls'
TYPES = {CALLS:0}
FIRST_UNIT = 'Source_actual_promise_infer_body_ops'
PROJECTIONS = ['source_promiseCall'+end for end in ('WhnfCore','Whnf','Infer','Defeq','Eager','IO')]
NAMES = [UNIT+'.'+CALLS+'_'+k for k in ('INDUCT','RECURSION')]
ABBREVIATIONS = ['nat_pin_set','source_promise_payload','source_pub_packet','string']


def summary():
    return dict(inductive_relations=[],relation_witnesses=0,deferred_orders=[],contiguous_through=LAST,
                source_changes=0,statements_changed=0,generated_bindings=0,renamed_quotations=0,
                callback_projections=PROJECTIONS)


def orders(prev):
    return prev.s.orders(prev.previous) + list(range(prev.s.FIRST,LAST+1))


def archive(prev):
    return json.loads(prev.p.d.read(prev.p.d.catalog.base.PLAN,CATALOG_SHA))


def preview_prefix(prev):
    rows = prev.p.d.archive()
    extra = {u for r in rows[FIRST-1:] for u in r['dependency_units']}-{r['unit'] for r in rows}
    return [rows[i-1]['unit'] for i in orders(prev)[:FIRST-1]] + sorted(extra) + [
        prev.p.ARITH_BASE,prev.p.ARITH,prev.previous.s.ARITH,*PREVIOUS]


def prerequisites(prev,prior,original,live=False):
    rows,closure = original['ordered_units'],original['closure']
    ids = {r['unit']:r['order'] for r in rows}
    order = orders(prev)
    expected = order[:FIRST-1]
    prev.require(len(ids) == len(rows) == closure['total_additional_units'] == LAST
                 and list(ids) == closure['topological_order']
                 and list(ids.values()) == sorted(order) == list(range(1,LAST+1))
                 and prev.digest(prev.encoded(order)) == SCHEDULE_SHA
                 and list(ids)[:FIRST-1] == closure['pre_target_topological_order']
                 and list(ids)[FIRST-1:] == closure['target_topological_order']
                 and [r['order'] for r in rows if r['role']=='new_target'] == list(range(FIRST,LAST+1))
                 and Counter(r['role'] for r in rows) == dict(historical_prerequisite=1205,
                     source_only_prerequisite=199,new_target=13),'wrong restoration closure')
    external = {u for r in rows for u in r['dependency_units']}-set(ids)
    prev.require(len(external) == 276 and external <= set(original['baseline']['historically_accepted_unit_names'])
                 and (not live or external <= set(prior)),'unavailable baseline')
    prev.require(prior[-2:] == PREVIOUS and [ids[u] for u in prior if u in ids] == expected
                 and {prev.p.ARITH,prev.p.ARITH_BASE,prev.previous.s.ARITH,'Hol_fast'} <= set(prior)
                 and {AUDITOR,TERMINAL}.isdisjoint(prior)
                 and len({u.lower() for u in prior}) == len(prior),'wrong committed registry')
    available = set(prior)-set(ids)
    if not live:
        available |= external
    for i in order:
        row = rows[i-1]
        deps = set(row['dependency_units'])
        prev.require(deps == {u for group in row['dependencies'].values() for u in group}
                     and deps <= available and row['unit'] not in available,'unready source '+str(i))
        if i >= FIRST:
            prev.require(deps <= set(prior) | set(list(ids)[FIRST-1:i-1]),'missing target dependency')
        available.add(row['unit'])
    prev.require(set(ids) <= available,'incomplete closure')


def source_review(prev,plan,files):
    p = prev.p
    d,h,require = p.d,p.h,p.require
    original = archive(prev)
    target = original['target_export_audit']
    require(p.digest(p.encoded(plan['inputs'])) == INPUT_SHA and len(plan['inputs']) == 73
            and [r['order'] for r in plan['ordered_sources']] == list(range(FIRST,LAST+1))
            and plan['proof_acceptance'] is plan['full_port_complete'] is False
            and plan['expected_abbreviations'] == [] and (plan['first'],plan['last']) == (FIRST,LAST),
            'different source inventory or scope')
    for ref in original['source_provider_catalog_pins']:
        require(plan['inputs'][str(d.catalog.base.local(ref['path']))] == ref['sha256'],'changed provider')
    rows = original['ordered_units']
    evidence,cache = {},{}
    for name,pin in plan['inputs'].items():
        path = Path(name)
        require(p.CLOUD.parents[1] in path.parents and '..' not in path.parts,'unexpected source location')
        data = d.read(path,pin)
        if path.suffix == '.ml':
            key = path.stem.lower()
            require(key not in evidence,'ambiguous source or occupied alias')
            evidence[key] = data
    require(set(files) == {r['unit'].lower()+'.ml' for r in plan['ordered_sources']},'wrong staged roster')
    visible = plan['interface_plan']['source_visibility_candidates']
    declarations,exports,types,arithmetic = [],[],[],[]
    for row in plan['ordered_sources']:
        i,u = row['order'],row['unit']
        ref,spec = rows[i-1],row['source']
        body = files[u.lower()+'.ml']
        original = evidence[u.lower()]
        require(ref['unit'] == u and spec['path'] == ref['host_source'] and body == original
                and p.digest(original) == spec['sha256'] == spec['historical_sha256'] == ref['host_source_sha256']
                and row['dependencies'] == ref['dependencies'] and row['dependency_units'] == ref['dependency_units']
                and ref['export_arrays'] == row['original_export_arrays'],'different source '+u)
        text = original.decode('ascii')
        cmd = ref['compiler_command_spec']
        deps = ref['dependencies']
        require(ref['standard_export_array_found'] and cmd['must_compile_into_fresh_directory']
                and cmd['source_copy_basename'] == u.lower()+'.ml'
                and cmd['output_stem'] == u.lower() and cmd['dependency_interface_units'] == row['dependency_units']
                and cmd['additional_opens'] == [] and deps['current_source_open_order']
                == deps['original_source_open_initialization'] and not re.search(
                r'\b(?:new_type_abbrev|remove_type_abbrev|new_inductive_definition|new_axiom|mk_thm|'
                r'the_inductive_definitions|new_basic_definition|new_constant|new_type)\b',
                h.history.TOKEN.sub(' ',text)),'unsafe target or missing compiler provenance')
        h.visible(row,visible[u],text,evidence,cache)
        require(not visible[u]['candidate_additional_opens'],'unexpected inferred opens')
        if re.search(r'\b(?:ARITH_RULE|ARITH_TAC|ASM_ARITH_TAC)\b',h.history.TOKEN.sub(' ',text)):
            arithmetic.append(i)
        local_types = []
        for m in prev.previous.previous.s.DATATYPE.finditer(text):
            name = m[3].split('=')[0].strip()
            require(i == 1415 and u == UNIT and name in TYPES and [m[1],m[2]] == [name+'_INDUCT',name+'_RECURSION'],
                    'changed callback type witnesses')
            item = dict(unit=u,name=name,arity=0,quotation=m[3],quotation_sha256=p.digest(m[3].encode()),
                        witnesses=[u+'.'+m[1],u+'.'+m[2]],constructors=[])
            constructor,*fields = m[3].split('=',1)[1].splitlines()
            fields = [arg.strip() for arg in fields]
            require(constructor.strip() == CONSTRUCTOR and len(fields) == 6
                    and all(arg.startswith('(') and arg.endswith(')') for arg in fields),'wrong callback payload')
            item['constructors'].append(dict(name=CONSTRUCTOR,tag=0,arity=6,fields=fields))
            local_types.append(item)
        require(row['type_bindings'] == [r['name'] for r in local_types]
                == (list(TYPES) if i == 1415 else []),'changed datatype order')
        require([n for t in local_types for n in t['witnesses']] == [u+'.'+n.strip() for pair in ref['datatype_invocations'] for n in pair.split(',')],'different datatype invocation')
        types.extend(local_types)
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
                == [u+'.'+n for n in ref['definition_invocations']]
                and row['expected_exports'] == [u+'.'+n for n in order],'wrong local bindings '+u)
        for k,intended in zip(order,ref['intended_exports'],strict=True):
            item = local[k]
            require(intended['expected_hypotheses'] == intended['expected_free_variables'] == []
                    and intended['name'] == k and intended['qualified_name'] == item['name']
                    and intended['original_quotation'] == item['quotation']
                    and intended['quotation_sha256'] == item['quotation_sha256'],'different original statement '+k)
            exports.append(item)
    require(not arithmetic,'changed arithmetic coverage')
    require(types == plan['expected_type_bindings'] and [x['name'] for x in types] == list(TYPES)
            and plan['expected_type_witnesses'] == [n for t in types for n in t['witnesses']],
            'wrong auxiliary bindings')
    require(exports == plan['expected_exact_exports'] and len(exports) == 77
            and declarations == plan['expected_exact_declaration_bindings'] and len(declarations) == 67,
            'changed binding statements')
    callback, = types
    require(callback['quotation_sha256'] == TYPE_SHA and callback['witnesses'] == NAMES
            and [r['head'] for r in declarations if r['unit'] == UNIT][:6] == PROJECTIONS
            and [r['name'] for r in exports] == target['ordered_qualified_names']
            and len({r['name'] for r in exports}) == target['count'] == 77
            and len({d['head'] for d in declarations}) == target['new_target_definition_invocations'] == 67
            and target['new_target_datatype_invocations'] == len(types) == 1
            and p.digest(p.encoded(exports)) == EXPORTS_SHA and p.digest(p.encoded(declarations)) == DECLARATIONS_SHA
            and p.digest(p.encoded(plan)) == PLAN_SHA,'changed final catalog binding')


def fragment(d,name,key):
    matches = [x.value for x in ast.parse(d.read(d.CLOUD/name,d.CHECKERS[name])).body
               if isinstance(x,ast.Assign) and getattr(x.targets[0],'id',None) == key]
    expression, = matches
    return ast.literal_eval(expression)


def continuation(prev,units):
    d = prev.p.d
    block = fragment(d,'replay_hol_stage3.py','CONTINUE').replace('stage 3','final').replace('STAGE3_','FINAL_')
    block = block.replace('  let load seen name =','  checked_abbrevs "BEFORE";\n  let load seen name =')
    block = block.replace('    check_state ();','    check_state ();\n'
        '    if !the_inductive_definitions != final_prior_relations then\n'
        '      failwith ("unexpected relation " ^ name);')
    entry = '    Printf.printf "FINAL_UNITS'
    block = block.replace(entry,'    checked_abbrevs name;\n'+entry)
    block = block.replace('emit_state "TERMINAL"','emit_state "FINAL"')
    block = block.replace('@@LOADS@@',';'.join(map(json.dumps,units)))
    result = (fragment(d,'hol_knot_abbrevs.py','MONITOR') +
              'let final_prior_relations = !the_inductive_definitions\n' + block).encode()
    prev.require(prev.digest(result) == CONTINUATION_SHA,'wrong final continuation')
    return result


def observer(prev,plan,sources):
    d = prev.p.d
    text = d.observer(plan).decode().replace('DECODER_','FINAL_')
    names = ';\n'.join(f'("{k}", {k})' for k in NAMES)
    text = text.replace('let witnesses = [\n\n]','let witnesses = [\n'+names+'\n]')
    prev.require(prev.digest(text.encode()) == ORIGINAL_OBSERVER,'changed original observer')
    tree = ast.parse(sources['hol_knot_scan_terms.py'])
    value, = [x.value for x in tree.body if isinstance(x,ast.Assign) and getattr(x.targets[0],'id',None)=='REPARSE']
    extra = ast.literal_eval(value)
    prev.require(prev.digest(extra.encode()) == prev.previous.previous.s.REPARSE_SHA,'changed parser monitor')
    start = text.index('    match List.filter generated')
    end = text.index('  if hyp th <> [] || frees actual <> []')
    result = (text[:start]+extra.replace('SCAN_REPARSE','FINAL_REPARSE')+text[end:]).encode()
    prev.require(prev.digest(result) == OBSERVER_SHA,'different final observer')
    return result


def recipe(prev,prior,sources,*,live=False):
    d = prev.p.d
    for name,pin in d.CHECKERS.items():
        d.read(d.CLOUD/name,pin)
    prerequisites(prev,prior,archive(prev),live)
    plan = dict(d.catalog.base.select(FIRST,LAST,prior),expected_abbreviations=[])
    files,opens = {},{}
    for row in plan['ordered_sources']:
        unit,spec = row['unit'],row['source']
        files[unit.lower()+'.ml'] = d.read(d.catalog.base.local(spec['path']),spec['sha256'])
        opens[unit] = []
    source_review(prev,plan,files)
    units = [*opens,AUDITOR,TERMINAL]
    prev.require(len({n.lower() for n in prior+units}) == len(prior+units),'duplicate final load')
    files[AUDITOR.lower()+'.ml'] = observer(prev,plan,sources)
    files[TERMINAL.lower()+'.ml'] = b'let () = print_endline "FINAL_END"\n'
    files['knot-plan.json'] = prev.encoded(plan)
    return plan,files,units,opens,continuation(prev,units)


def fixture(prev,sources):
    plan,files,units,opens,block = recipe(prev,preview_prefix(prev),sources)
    jobs = 6+(len(opens)+15)//16
    bodies = Counter(x['kind'] for x in plan['expected_exact_declaration_bindings'])
    prev.require(jobs == 7 and bodies == Counter(new_definition=48,new_recursive_definition=19),
                 'wrong schedule or declaration counts')
    return dict(first=FIRST,last=LAST,sources=len(plan['ordered_sources']),units=len(units),
                exports=len(plan['expected_exact_exports']),declarations=len(plan['expected_exact_declaration_bindings']),
                type_witnesses=len(plan['expected_type_witnesses']),**summary(),
                plan_sha256=prev.digest(files['knot-plan.json']),observer_sha256=prev.digest(files[AUDITOR.lower()+'.ml']),
                continuation_sha256=prev.digest(block),expected_commands=jobs,expected_abbreviation_snapshots=len(units)+1,
                expected_new_constants=71,expected_new_definitions=69,expected_new_types=TYPES,bodies=bodies,
                plan_inputs=len(plan['inputs']),source_bytes=sum(len(files[u.lower()+'.ml']) for u in units[:-2]),
                source_only=True,preview_only=True,
                predecessor_checked=False,component_replay_accepted=False,proof_acceptance=False,full_port_complete=False)
