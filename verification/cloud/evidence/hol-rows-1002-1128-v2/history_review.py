#!/usr/bin/env python3
"""Independent source and schedule checks for the HOL history segment.

Use --offline to check the original 1002 through 1128 sources and finish
with rows 603, 604, 606 and 612. This does not inspect builds, authenticate
any execution or award replay credit. A live review must use the verified
decoder registry and compare the checked receipts, exact staged bytes and
raw kernel states. No real predecessor digest is inferred from a preview.
"""
import argparse
import ast
from collections import Counter
import hashlib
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
sys.path.insert(0,str(CLOUD))
FIRST, LAST = 1002, 1128
RESTORED = (603,604,606,612)
ORDERS = (*range(FIRST,LAST+1), *RESTORED)
AUDITOR, TERMINAL = 'Native_history_export_audit','Native_history_end'
CANONICAL = '069de769476f5200ab97d77fe16f91c97ae78ac666c04e1f12ac8ee64c038431'
PLAN_SHA = '48ea86f24d02ca1c95ca386e1edbda39909ab6bf7ce522cd2694fa4e5ac67ba2'
OBSERVER_SHA = '8fb6073e62c33bcb84f49de8ce41cc68a130b05509a1e9255d9c684e037180f5'
CONTINUATION_SHA = '7d49c4150f6f9a98c20de9665c0a62675f79b1c99551dd3cfb065f582cb7007f'
RECURSIVE = [(1043,'source_fieldTarget','363ef6549ee9ddad59d85dc3824e14e9d71daedc87f98123d23224769cd3cbd1'),
             (1045,'source_recursiveSlotsOrdered','7a45df89bc9dead7edaea19910ad2c626c4d585c2dc273703410cf3be4115699')]


def load(label,filename,pin):
    path = CLOUD/'evidence'/filename
    data = path.read_bytes()
    if path.resolve(strict=True) != path or hashlib.sha256(data).hexdigest() != pin:
        raise ValueError('different review helper '+filename)
    module = importlib.util.module_from_spec(importlib.util.spec_from_file_location(label,path))
    exec(compile(data,str(path),'exec'), vars(module))
    return module


decoder = load('_decoder_source','hol-rows-716-1001-v2/decoder_review.py',
               '55b74d526574a2ea034a7ee1ef2be969065428ace520717a77406476fd17a1c3')
history = load('_history_edges','hol-rows-568-715-v3/history_schedule.py',
               '0425a22162eebc36e572d220f2848aa880d439608b282a907d552a2e201933f1')
PREVIOUS = [decoder.AUDITOR,decoder.TERMINAL]
require, digest, encoded = decoder.require, decoder.digest, decoder.encoded
BASE = (3,2699,34,83,2859)


def after_counts(plan):
    n = len(plan['expected_exact_declaration_bindings'])
    return BASE[0],BASE[1]+n,BASE[2],BASE[3],BASE[4]+n


def outside(rows):
    return sorted({u for row in rows[602:LAST] for u in row['dependency_units']} -
                  {row['unit'] for row in rows})


def preview_prefix():
    rows = decoder.archive()
    return [r['unit'] for r in rows[:FIRST-1] if r['order'] not in RESTORED] + outside(rows) + PREVIOUS


def prerequisites(prior,rows):
    # Recovering a prefix requires every original unit exactly once.
    index = {e['unit']:e['order'] for e in rows}
    old = [index[u] for u in prior if u in index]
    require(prior[-2:] == PREVIOUS and len({n.lower() for n in prior}) == len(prior)
            and old == [i for i in range(1,FIRST) if i not in RESTORED],
            'wrong decoder registry or deferred rows')
    require(sorted([*old,*ORDERS]) == list(range(1,LAST+1))
            and tuple(rows[i-1]['unit'] for i in RESTORED) == history.DEFERRED
            and RESTORED == history.DEFER == tuple(decoder.DEFERRED), 'wrong historical coverage')
    seen = set(prior)
    for i in ORDERS:
        row = rows[i-1]
        require(row['order'] == i and row['unit'] not in seen
                and set(row['dependency_units']) <= seen,'unready compiler dependency '+str(i))
        if i in (603,612):
            require(all(rows[k-1]['unit'] in seen for k in history.OWNERS.values()),
                    'unavailable quoted declaration')
        seen.add(row['unit'])


def project(full):
    require(digest(encoded(full)) == CANONICAL and len(full['inputs']) == 860,
            'changed original source inventory')
    rows = {row['order']:row for row in full['ordered_sources']}
    chosen = [rows[i] for i in ORDERS]
    names = [row['unit'] for row in chosen]
    table = full['interface_plan']['source_visibility_candidates']
    plan = dict(full,first=FIRST,last=LAST,restored_orders=list(RESTORED),deferred_orders=[],
                contiguous_through=LAST,ordered_sources=chosen,
                interface_plan=dict(source_visibility_candidates={u:table[u] for u in names}))
    for key in ('expected_exact_exports','expected_exact_declaration_bindings'):
        by_unit = {u:[] for u in names}
        for item in full[key]:
            if item['unit'] in by_unit:
                by_unit[item['unit']].append(item)
        plan[key] = [entry for u in names for entry in by_unit[u]]
    require(digest(encoded(plan)) == PLAN_SHA,'unexpected scheduled plan')
    return plan


BINDING = re.compile(r'^(?:let|and)\s+(?:rec\s+)?\(?\s*(\w+(?:\s*,\s*\w+)*)', re.M)
STATEMENT = re.compile(r'^let\s+(\w+)\s*=\s*(prove\s*\(|new_definition|new_recursive_definition\s+\w+)'
                       r'\s*\x60([^\x60]+)\x60',re.M)


def visible(row, vis, text, evidence, cache):
    deps = row['dependencies']
    opens = vis['candidate_additional_opens']
    edges = set(deps['required_initializers']+deps['relocation_get_compunits'])
    plain = history.TOKEN.sub(' ',text)
    symbols = set(re.findall(r"(?<![\w'.])[A-Za-z_][A-Za-z_0-9']*",plain))
    inferred = []
    require(not vis['unresolved'] and 'resolution' not in vis
            and vis['recorded_compile_opens'] == deps['additional_recorded_compile_opens'] == []
            and re.findall(r'^open\s+(\w+)\s*;;', plain, re.M) == deps['current_source_open_order'],
            'different source opens')
    for item in vis['bindings']:
        name, provider = item['binding'], item['provider']
        require(provider in edges and name in symbols,'unjustified compiler open')
        if provider not in cache:
            data = evidence[provider.lower()].decode()
            declarations = BINDING.findall(history.TOKEN.sub(' ',data))
            cache[provider] = Counter(n for names in declarations for n in re.split(r'\s*,\s*',names))
        require(cache[provider][name] == 1,'missing provider binding '+name)
        inferred.append(provider)
    require(opens == list(dict.fromkeys(inferred)) and set(opens) <= set(row['dependency_units']),
            'wrong inferred compiler opens')


def source_review(plan,files):
    rows = plan['ordered_sources']
    require((plan['first'],plan['last']) == (FIRST,LAST) and plan['contiguous_through'] == LAST
            and plan['restored_orders'] == list(RESTORED) and plan['deferred_orders'] == []
            and [r['order'] for r in rows] == list(ORDERS)
            and not any(plan[k] for k in ('expected_type_witnesses','expected_inductive_bindings',
                                           'expected_type_bindings','expected_abbreviations'))
            and plan['proof_acceptance'] is plan['full_port_complete'] is False, 'wrong schedule or scope')
    refs = decoder.archive()
    table = plan['interface_plan']['source_visibility_candidates']
    require(set(table) == {r['unit'] for r in rows},'wrong visibility inventory')
    require(set(files) == {u.lower()+'.ml' for u in table},'wrong staged roster')
    require(digest(encoded(plan['inputs'])) == '608cd5b1eb55dbb40c383582028212eee7b26015669d94d9c9de2656e29bee70',
            'different original input roster')
    evidence, cache = {}, {}
    for name,h in plan['inputs'].items():
        path = Path(name)
        require(CLOUD.parents[1] in path.parents and '..' not in path.parts,'unexpected source location')
        data = decoder.read(path,h)
        if path.suffix == '.ml':
            key = path.stem.lower()
            require(key not in evidence,'duplicate input unit')
            evidence[key] = data
    declarations, exports, recursive = [], [], []
    for row in rows:
        i, u = row['order'],row['unit']
        ref = refs[i-1]
        spec = row['source']
        require(u == ref['unit'] and spec['path'] == ref['host_source']
                and spec['sha256'] == spec['historical_sha256'] == ref['host_source_sha256']
                and row['dependency_units'] == ref['dependency_units'] and row['dependencies'] == ref['dependencies']
                and row['original_export_arrays'] == ref['export_arrays'] and not row['type_bindings'],
                'wrong source provenance '+u)
        path = decoder.catalog.base.local(spec['path'])
        raw = files[u.lower()+'.ml']
        require(plan['inputs'][str(path)] == spec['sha256'] and raw == evidence[u.lower()]
                and digest(raw) == spec['sha256'],'wrong staged bytes '+u)
        text = raw.decode('ascii')
        visible(row,table[u],text,evidence,cache)
        array, = row['original_export_arrays']
        label, order = array['array'], array['named_exports']
        listed, = re.findall(r'^let\s+'+re.escape(label)+r'\s*=\s*\[([^\]]*)\]\s*;;',text,re.M)
        require(array['textual_name_value_identity'] and order
                and re.sub(r'\s','',listed).strip(';') == ';'.join('"'+n+'",'+n for n in order)
                and row['expected_exports'] == [u+'.'+n for n in order],'wrong export identities '+u)
        local, heads = {}, []
        for name,form,quote in STATEMENT.findall(text):
            entry = dict(unit=u,name=u+'.'+name,local_name=name,
                         quotation=quote,quotation_sha256=digest(quote.encode()))
            if form.startswith('prove'):
                require(name not in local,'duplicate proof')
                local[name] = dict(entry,export_array=label)
            else:
                match = re.match(r'\s*\(?\s*(?:![^.]+\.\s*)*(source_\w+)\b',quote)
                require(match,'missing definition head')
                kind = form.split()[0]
                declarations.append(dict(entry,head=match[1],kind=kind))
                heads.append(entry['name'])
                if kind == 'new_recursive_definition':
                    recursive.append((i,match[1],entry['quotation_sha256']))
        require(set(local) == set(order) and heads == row['declaration_bindings'],'wrong binding set '+u)
        exports.extend(local[k] for k in order)
    require(exports == plan['expected_exact_exports'] and len(exports) == 261,'different theorem statements')
    require(declarations == plan['expected_exact_declaration_bindings'] and len(declarations) == 16
            and recursive == RECURSIVE and {d['head'] for d in declarations[-5:]} == decoder.PENDING_HEADS,
            'different definition bodies or registration order')
    require(len(plan['inputs']) == 860 and digest(encoded(plan)) == PLAN_SHA,'different source plan')


def observer(plan):
    # Reuse the audited literal and witness rendering. Change the five
    # protocol writes only, leaving every quotation and ML name intact.
    raw = decoder.observer(plan)
    send = b'Printf.printf "DECODER_'
    done = b'print_endline "DECODER_COMPLETE"'
    require(raw.count(send) == 4 and raw.count(done) == 1,'changed observer template')
    return raw.replace(send,b'Printf.printf "HISTORY_').replace(done,b'print_endline "HISTORY_COMPLETE"')


def continuation(units):
    # Read only literal values from the pinned sources, with no live OCaml.
    def fragment(file,key):
        tree = ast.parse(decoder.read(CLOUD/file,decoder.CHECKERS[file]))
        item, = [n for n in tree.body if isinstance(n,ast.Assign) and len(n.targets) == 1
                 and isinstance(n.targets[0],ast.Name) and n.targets[0].id == key]
        return ast.literal_eval(item.value)
    registry = fragment('hol_knot_inductive.py','REGISTRY')
    registry = registry.replace('@@RELATIONS@@','').replace('IRUN_REGISTER','HISTORY_REGISTER')
    block = fragment('replay_hol_stage3.py','CONTINUE').replace('stage 3','installer').replace('STAGE3_','HISTORY_')
    block = block.replace('  let load seen name =','  checked_abbrevs "BEFORE";\n  let load seen name =')
    block = block.replace('    check_state ();','    check_state ();\n    observe_relations name;')
    spot = '    Printf.printf "HISTORY_UNITS'
    block = block.replace(spot,'    checked_abbrevs name;\n'+spot).replace('emit_state "TERMINAL"','emit_state "HISTORY"')
    block = block.replace('@@LOADS@@',';'.join(map(json.dumps,units)))
    data = (registry+fragment('hol_knot_abbrevs.py','MONITOR')+block).encode()
    require(digest(data) == CONTINUATION_SHA, 'wrong initializer order or monitoring')
    return data


def recipe(prior):
    for name,pin in decoder.CHECKERS.items():
        decoder.read(CLOUD/name,pin)
    rows = decoder.archive()
    prerequisites(prior,rows)
    coverage = history.audit()
    require(coverage['after_order'] == LAST and coverage['deferred_orders'] == list(RESTORED)
            and coverage['catalogue_sha256'] == decoder.CATALOG_SHA,'different declaration dependencies')
    # Catalogue selection only. No synthetic provider enters the real registry.
    canonical = [r['unit'] for r in rows[:602]] + outside(rows)
    plan = project(decoder.catalog.select(603,LAST,canonical))
    files, opens = {}, {}
    table = plan['interface_plan']['source_visibility_candidates']
    for row in plan['ordered_sources']:
        name = row['unit']
        spec = row['source']
        files[name.lower()+'.ml'] = decoder.read(decoder.catalog.base.local(spec['path']),spec['sha256'])
        opens[name] = table[name]['candidate_additional_opens']
    source_review(plan,files)
    units = list(opens)+[AUDITOR,TERMINAL]
    require(len({u.lower() for u in prior+units}) == len(prior+units),'duplicate load')
    files[AUDITOR.lower()+'.ml'] = observer(plan)
    files[TERMINAL.lower()+'.ml'] = b'let () = print_endline "HISTORY_END"\n'
    files['knot-plan.json'] = encoded(plan)
    require(digest(files[AUDITOR.lower()+'.ml']) == OBSERVER_SHA,'different observer')
    return plan,files,units,opens,continuation(units)


def source_fixture():
    plan,files,units,opens,control = recipe(preview_prefix())
    jobs = 6 + sum((len(list(group))+15)//16 for _,group in itertools.groupby(opens.values()))
    count = after_counts(plan)
    require(jobs == 124 and count == (3,2715,34,83,2875),'wrong job or registry counts')
    return dict(first=FIRST,last=LAST,sources=len(opens),units=len(units),expected_commands=jobs,
                source_bytes=sum(len(files[u.lower()+'.ml']) for u in opens),
                plan_inputs=len(plan['inputs']),exports=len(plan['expected_exact_exports']),
                declarations=len(plan['expected_exact_declaration_bindings']),
                bodies=Counter(d['kind'] for d in plan['expected_exact_declaration_bindings']),
                type_witnesses=0,relation_witnesses=0,inductive_relations=[],
                restored_orders=list(RESTORED),deferred_orders=[],contiguous_through=LAST,
                expected_abbreviation_snapshots=len(units)+1,expected_new_constants=16,
                expected_new_definitions=16,plan_sha256=digest(files['knot-plan.json']),
                observer_sha256=digest(files[AUDITOR.lower()+'.ml']),continuation_sha256=digest(control),
                source_only=True,preview_only=True,predecessor_checked=False,component_replay_accepted=False,
                proof_acceptance=False,full_port_complete=False)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--offline',action='store_true',required=True)
    parser.parse_args()
    print(json.dumps(source_fixture(),sort_keys=True,indent=2))
