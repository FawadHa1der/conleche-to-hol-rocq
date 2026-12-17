"""Source-only reconstruction for the committed trace and publication replay.

Regenerate the six pinned tactic substitutions, verify the exact induction,
packet abbreviation, source tables and that the original inputs survive.
The original induction statement is recovered by a checked equivalence.
"""
import ast
from collections import Counter
import json
import re
from pathlib import Path

FIRST,LAST = 1393,1404
AUDITOR,TERMINAL = 'Native_committed_export_audit','Native_committed_end'
PREVIOUS = ['Native_bytes_export_audit','Native_bytes_end']
CANONICAL = '8c7f80df26b8cf00f62d6e35ac42f9facf275b25258dc09c47fa5ec9ee2cde8b'
INPUT_SHA = 'ed0c312a9db85e264756c0ce6ecac1c58fe37979e4375835e86de82a45f8e8bc'
PLAN_SHA = {False:'03d536b0bdec4b645e1bbad1bf402f40e5588c7dc9add95f4aca0e99ace51cd7',
            True:'79338432184d21bfacee8db23c0a69c0d69e6f88c22879756588071d7f8bae19'}
OBSERVER_SHA = {False:'8f8ee6a6c82741b3db5e7e31e7154dfb33093199710d72664a0ef9581a95bdf4',
                True:'6d1b46696dec75ce618887b7bbbb084d8f18275c4e1a12d20497810c3c1909ac'}
CONTINUATION_SHA = '662499311fce5af63e1a3b08732daa8adbe5e52eef4af8535379603d7f91a995'
BASE = (3,3247,34,96,3433)
AFTER = (3,3362,34,99,3554)
TYPES = dict.fromkeys(('source_pub_result','source_pub_cell','source_pub_event'),0)
TRACE = 'Source_actual_cached_committed_trace'
PUBLICATION = 'Source_actual_cached_publication'
PACKET = 'source_pub_packet'
HEAD = 'source_actualCachedCommitted'
PREFIX = 'source_actual_cached_committed'
ORIGINAL = 'e580d9fa45e404301975b17d864716630eae174f74a88f237f06d8ff57108713'
STAGED = {False:'0ad5795177e5379e8455dc8a7d49ca7fa45ed3e2866f529e4ed0b9e47a0a7d9b',
          True:'8734767520a1b888de4083fbb6ddb1f4feb2f14c138d0fc5d370a2750f8e7fae'}
CHANGED = [PREFIX.upper()+'_'+n for n in ('ZERO','SUCCESSOR')]
SURFACE = [TRACE+'.'+n for n in ['SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS',*CHANGED]]
NAMES = [TRACE+'.'+PREFIX+'_'+n for n in ('rules','induct','cases')]
EXPANDED = [n.replace('.'+PREFIX+'_','.'+PREFIX+'_closed_') for n in NAMES]
EQUIV = TRACE+'.'+PREFIX+'_equiv'
ABBREV = 'new_type_abbrev("source_pub_packet",'+chr(96)+':num#source_pub_result#bool'+chr(96)+');;'


BODY_SHA = 'a7209244da787decf9e41cf6bc56ba9fcc724173e065818ee512c954451f2d8f'
PUBLIC_ORIGINAL = 'b0d4e8bfc18b37242a5bbaf2fae1bdbcef74d9bc4bda6b9779f7a729e465dc1d'
PUBLIC_STAGED = '88883e4c11de418c389e8e253fdcd3f73e28ab0197c6f2f8e69039069743c094'
SITES = {
    'SOURCE_PUB_STEP_WELL': (b'SOURCE_PUB_STEP;SOURCE_PUB_WELL] THEN',
                             b'SOURCE_PUB_STEP;SOURCE_PUB_WELL;SOURCE_PUB_PACKET;LET_DEF;LET_END_DEF] THEN'),
    'SOURCE_PUB_RUN_WELL': (b'MESON_TAC[SOURCE_PUB_STEP_WELL]',
                            b'ASM_MESON_TAC[SOURCE_PUB_STEP_WELL]'),
    'SOURCE_PUB_RUN_PROMISE_STABLE': (b'MESON_TAC[SOURCE_PUB_STEP_PROMISE_STABLE]',
                                      b'ASM_MESON_TAC[SOURCE_PUB_STEP_PROMISE_STABLE]'),
    'SOURCE_PUB_PACKET_SUCCESS': (b'SOURCE_PUB_GOOD] THEN MESON_TAC[]',
                                  b'SOURCE_PUB_GOOD] THEN MESON_TAC[SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS]'),
}


def publication(prev,data):
    prev.require(prev.digest(data) == PUBLIC_ORIGINAL,'wrong publication origin')
    out = data
    edits = []
    for label,(before,after) in SITES.items():
        key = ('let '+label+' = prove').encode()
        start = data.index(key)
        close = data.index(b';;',start)
        quote = data.index(bytes([96]),data.index(bytes([96]),start)+1)
        prev.require(data.count(key) == 1 and data.count(before,quote+1,close) == 1 and after not in data,
                     'wrong publication tactic '+label)
        offset = data.index(before,quote+1,close)
        edits.append((offset,before,after))
    for k,old,new in reversed(edits):
        prev.require(out[k:k+len(old)] == old,'overlapping publication edits')
        out = out[:k]+new+out[k+len(old):]
    prev.require(prev.digest(out) == PUBLIC_STAGED and out.split(bytes([96]))[1::2] == data.split(bytes([96]))[1::2],
                 'wrong staged publication or quotations')
    back = out
    for k,old,new in edits:
        prev.require(back[k:k+len(new)] == new,'unrecognized publication change')
        back = back[:k]+old+back[k+len(new):]
    prev.require(back == data,'noninvertible publication edit')
    return out


def witnesses(plan):
    return [*NAMES,*EXPANDED,EQUIV,*plan['expected_type_witnesses']]


def summary():
    return dict(inductive_relations=[HEAD],relation_witnesses=7,deferred_orders=[],contiguous_through=LAST,
                diagnostic_normalization=True,registered_body_sha256=BODY_SHA,generated_bindings=4,
                renamed_quotations=0,source_changes=2,statements_changed=0,changed_modules=[TRACE,PUBLICATION],
                tactic_changes=CHANGED+list(SITES),original_source_sha256={TRACE:ORIGINAL,PUBLICATION:PUBLIC_ORIGINAL},
                staged_source_sha256={TRACE:STAGED[True],PUBLICATION:PUBLIC_STAGED})


def stage(prev,i,data,normalized,sources):
    prev.require(normalized is True,'commitment requires exact equivalence and both witness triples')
    if i == FIRST+1:
        return publication(prev,data)
    if i != FIRST:
        return data
    prev.require(normalized is True and prev.digest(data) == ORIGINAL,'wrong induction origin')
    rules = b'source_actual_cached_committed_cases'
    start = b'  REWRITE_TAC['+rules+b';NOT_SUC'
    end = b'] THEN MESON_TAC'
    land = b'  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV['+rules+b'] THEN\n  REWRITE_TAC['
    changes = [
        (start+end+b'[PAIR]',land+b'NOT_SUC;GSYM NOT_SUC'+end+b'[PAIR]'),
        (start+b';SUC_INJ;PAIR_EQ'+end+b'[]',
         land+b'NOT_SUC;SUC_INJ;PAIR_EQ;SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS'+end+b'[]')]
    out = data
    for label,(original,fix) in zip(CHANGED,changes,strict=True):
        origin = data.index(('let '+label+' = prove').encode())
        stop = data.index(b';;',origin)
        prev.require(data.count(original) == 1 and original in data[origin:stop] and fix not in data,
                     'incorrect tactic site')
        out = out.replace(original,fix)
    prev.require(prev.digest(out) == STAGED[False],'different tactic-only edits')
    if normalized:
        node, = [item.value for item in ast.parse(sources['hol_committed_normalization.py']).body
                 if isinstance(item,ast.Assign) and getattr(item.targets[0],'id',None) == 'AFTER']
        bridge = ast.literal_eval(node)
        old = b' '+rules+b' = new_inductive_definition\n'
        prev.require(prev.digest(bridge) == '1073e88053dcfee2d3b429589a9e7fef93d2eb4253104d5b468b4bd694f990b1'
                     and data.count(old) == 1 and bridge not in data,'wrong diagnostic conversion')
        out = out.replace(old,bridge)
        changes.append((old,bridge))
    restored = out
    for original,fix in reversed(changes):
        prev.require(restored.count(fix) == 1,'noninvertible edit')
        restored = restored.replace(fix,original)
    prev.require(restored == data and out.count(b'new_inductive_definition') == 1
                 and out.split(bytes([96]))[1::2] == data.split(bytes([96]))[1::2]
                 and prev.digest(out) == STAGED[normalized],'different staged trace or quotations')
    return out


def induction(prev,text):
    binding, = re.findall(r'^let\s+([a-z_,\s]+?)\s*=\s*new_inductive_definition\s*',text,re.M)
    keys = [TRACE+'.'+x.strip() for x in binding.split(',')]
    q = text.split('new_inductive_definition')[1].split(chr(96))[1]
    prev.require(text.count('new_inductive_definition') == 1 and keys == NAMES
                 and text.index('let SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS') < text.index('new_inductive_definition')
                 and prev.digest(q.encode()) == '75c8dc4c53b788a2940439af65f6ae4895c8fabea4b9aa9ccfde4ec8269fa231',
                 'different relation or witnesses')
    return dict(order=FIRST,unit=TRACE,head=HEAD,kind='new_inductive_definition',
                quotation=q,quotation_sha256=prev.digest(q.encode()),witnesses=keys)


def packet(prev,text):
    prev.require(text.count('new_type_abbrev') == text.count(ABBREV) == 1
                 and text.index('let source_pub_result_INDUCT') < text.index(ABBREV)
                 < text.index('let SOURCE_PUB_WORKER_RESULT') < text.index('let source_pub_cell_INDUCT')
                 < text.index('let source_pub_event_INDUCT'),'misplaced packet abbreviation')
    return dict(order=FIRST+1,unit=PUBLICATION,name=PACKET,source=ABBREV,sha256=prev.digest(ABBREV.encode()))


def project(prev,plan,normalized):
    prev.require(normalized is True and prev.digest(prev.encoded(plan)) == CANONICAL,
                 'different committed inventory or variant')
    def source(index):
        spec = plan['ordered_sources'][index]['source']
        return prev.p.d.read(prev.p.d.catalog.base.local(spec['path']),spec['sha256']).decode('ascii')
    result = dict(plan,expected_inductive_bindings=[induction(prev,source(0))],
                  expected_abbreviations=[packet(prev,source(1))],committed_normalization=normalized,
                  staged_trace_sha256=STAGED[normalized])
    prev.require(prev.digest(prev.encoded(result)) == PLAN_SHA[normalized],'wrong committed plan')
    return result


def preview_prefix(prev):
    rows = prev.p.d.archive()
    extra = {u for r in rows[FIRST-1:LAST] for u in r['dependency_units']}-{x['unit'] for x in rows}
    return [rows[i-1]['unit'] for i in orders(prev)] + sorted(extra) + [prev.p.ARITH_BASE,prev.p.ARITH,prev.s.ARITH,*PREVIOUS]


def orders(prev):
    return prev.s.orders(prev.previous) + list(range(prev.s.FIRST,FIRST))


def prerequisites(prev,prior,rows):
    ids = {r['unit']:r['order'] for r in rows}
    expected = orders(prev)
    prev.require(prior[-2:] == PREVIOUS and {prev.p.ARITH,prev.p.ARITH_BASE,prev.s.ARITH,'Hol_fast'} <= set(prior)
                 and len(set(u.lower() for u in prior)) == len(prior)
                 and [ids[u] for u in prior if u in ids] == expected
                 and sorted(expected) == list(range(1,FIRST)),'wrong byte registry')
    available = set(prior)
    for i in range(FIRST,LAST+1):
        row = rows[i-1]
        prev.require(row['order'] == i and row['unit'] not in available
                     and set(row['dependency_units']) <= available,'unready module '+str(i))
        available.add(row['unit'])
    prev.require(not {AUDITOR,TERMINAL} & available,'repeated committed support')


def source_review(prev,plan,files,sources):
    normalized = plan['committed_normalization']
    p = prev.p
    d,h,require = p.d,p.h,p.require
    require(p.digest(p.encoded(plan['inputs'])) == INPUT_SHA and len(plan['inputs']) == 85
            and [r['order'] for r in plan['ordered_sources']] == list(range(FIRST,LAST+1))
            and plan['proof_acceptance'] is plan['full_port_complete'] is False
            and normalized is True and plan['staged_trace_sha256'] == STAGED[normalized],
            'different inventory or scope')
    rows = d.archive()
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
        require(ref['unit'] == u and spec['path'] == ref['host_source'] and body == stage(prev,i,original,normalized,sources)
                and p.digest(original) == spec['sha256'] == spec['historical_sha256'] == ref['host_source_sha256']
                and row['dependencies'] == ref['dependencies'] and row['dependency_units'] == ref['dependency_units']
                and ref['export_arrays'] == row['original_export_arrays'],'different source '+u)
        text = original.decode('ascii')
        if i == FIRST:
            require(u == TRACE and plan['expected_inductive_bindings'] == [induction(prev,text)],'wrong relation')
        elif i == FIRST+1:
            require(u == PUBLICATION and plan['expected_abbreviations'] == [packet(prev,text)],'wrong abbreviation')
        else:
            require('new_inductive_definition' not in text and 'new_type_abbrev' not in text,'unexpected declaration')
        h.visible(row,visible[u],text,evidence,cache)
        require(not visible[u]['candidate_additional_opens'],'unexpected inferred opens')
        if re.search(r'\b(?:ARITH_RULE|ARITH_TAC|ASM_ARITH_TAC)\b',h.history.TOKEN.sub(' ',text)):
            arithmetic.append(i)
        local_types = []
        for m in prev.previous.s.DATATYPE.finditer(text):
            name = m[3].split('=')[0].strip()
            require(u == PUBLICATION and name in TYPES and [m[1],m[2]] == [name+'_INDUCT',name+'_RECURSION'],
                    'changed publication type witnesses')
            item = dict(unit=u,name=name,arity=0,quotation=m[3],quotation_sha256=p.digest(m[3].encode()),
                        witnesses=[u+'.'+m[1],u+'.'+m[2]],constructors=[])
            for tag,clause in enumerate(m[3].split('=')[1].split('|')):
                name,*fields = re.findall(r'\((?:[^()]|\([^()]*\))*\)|\w+',clause)
                item['constructors'].append(dict(name=name,tag=tag,arity=len(fields),fields=fields))
            local_types.append(item)
        require(row['type_bindings'] == [r['name'] for r in local_types]
                == (list(TYPES) if i == FIRST+1 else []),'changed datatype order')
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
                and row['expected_exports'] == [u+'.'+n for n in order],'wrong local bindings '+u)
        exports.extend(local[k] for k in order)
    require(not arithmetic,'changed arithmetic coverage')
    require(types == plan['expected_type_bindings'] and [x['name'] for x in types] == list(TYPES)
            and plan['expected_type_witnesses'] == [n for t in types for n in t['witnesses']],
            'wrong auxiliary bindings')
    require(exports == plan['expected_exact_exports'] and len(exports) == 99
            and declarations == plan['expected_exact_declaration_bindings'] and len(declarations) == 82,
            'changed binding statements')
    require(p.digest(p.encoded(plan)) == PLAN_SHA[normalized],'different source plan')


def continuation(prev,units):
    p = prev.p
    rows = p.d.archive()
    prior = [rows[i-1]['unit'] for i in p.h.ORDERS]+p.PREVIOUS
    text = p.h.continuation(prior).decode()
    roster = lambda items:';'.join(map(json.dumps,items))
    p.require(text.count(roster(prior)) == text.count('if List.mem name [] then') == 1,
              'unexpected continuation template')
    text = text.replace(roster(prior),roster(units))
    text = text.replace('if List.mem name [] then','if List.mem name ["'+TRACE+'"] then')
    text = text.replace('Printf.printf "HISTORY_','Printf.printf "COMMITTED_')
    text = text.replace('emit_state "HISTORY"','emit_state "COMMITTED"')
    p.require(p.digest(text.encode()) == CONTINUATION_SHA,'changed committed continuation')
    return text.encode()


def observer(prev,plan,sources):
    d = prev.p.d
    def literal(file,key,pin):
        tree = ast.parse(sources[file])
        value, = [x.value for x in tree.body if isinstance(x,ast.Assign) and getattr(x.targets[0],'id',None) == key]
        result = ast.literal_eval(value)
        prev.require(prev.digest(result.encode()) == pin,'wrong observer literal '+key)
        return result
    text = d.observer(plan).decode().replace('DECODER_','COMMITTED_')
    marker = 'let witnesses = [\n\n]'
    start = text.index('    match List.filter generated')
    end = text.index('  if hyp th <> [] || frees actual <> []')
    fragment = literal('hol_knot_scan_terms.py','REPARSE',prev.previous.s.REPARSE_SHA).replace('SCAN_','COMMITTED_')
    text = text[:start]+fragment+text[end:]
    names = ';\n'.join(f'("{n}", {n})' for n in witnesses(plan))
    text = text.replace(marker,'let witnesses = [\n' + names + '\n]')
    marker = '    if hyp th <> [] || frees (concl th) <> [] then failwith ("open type witness " ^ name);'
    relation, = plan['expected_inductive_bindings']
    quote = json.dumps(relation['quotation'])
    line = f'    if name = "{NAMES[0]}" then check "RULES" name (recursive name "{HEAD}" {quote}) th;\n'
    result = text.replace(marker,line+marker).encode()
    prev.require(prev.digest(result) == OBSERVER_SHA[plan['committed_normalization']],'different committed observer')
    return result


def recipe(prev,prior,sources,normalized=True):
    p = prev.p
    for name,pin in p.d.CHECKERS.items():
        p.d.read(p.CLOUD/name,pin)
    p.d.read(p.CLOUD/'hol_knot_tail_sources.py',prev.previous.s.TAIL_PIN)
    import hol_knot_tail_sources as tail
    prev.require(Path(tail.__file__).resolve() == p.CLOUD/'hol_knot_tail_sources.py','wrong inventory selector')
    prerequisites(prev,prior,p.d.archive())
    plan = project(prev,tail.base.select(FIRST,LAST,prior,segment=tail),normalized)
    files,opens = {},{}
    for row in plan['ordered_sources']:
        unit,i = row['unit'],row['order']
        spec = row['source']
        original = p.d.read(tail.base.local(spec['path']),spec['sha256'])
        files[unit.lower()+'.ml'] = stage(prev,i,original,normalized,sources)
        opens[unit] = []
    source_review(prev,plan,files,sources)
    units = list(opens)+[AUDITOR,TERMINAL]
    prev.require(len(set(u.lower() for u in prior+units)) == len(prior+units),'duplicate committed load')
    files[AUDITOR.lower()+'.ml'] = observer(prev,plan,sources)
    files[TERMINAL.lower()+'.ml'] = b'let () = print_endline "COMMITTED_END"\n'
    files['knot-plan.json'] = p.encoded(plan)
    return plan,files,units,opens,continuation(prev,units)


def fixture(prev,sources,normalized=True):
    plan,files,units,opens,block = recipe(prev,preview_prefix(prev),sources,normalized)
    jobs = 6+(len(opens)+15)//16
    bodies = Counter(x['kind'] for x in plan['expected_exact_declaration_bindings'])
    prev.require(jobs == 7 and bodies == Counter(new_definition=66,new_recursive_definition=16),
                 'wrong schedule or declaration counts')
    return dict(first=FIRST,last=LAST,sources=len(plan['ordered_sources']),units=len(units),
                exports=len(plan['expected_exact_exports']),declarations=len(plan['expected_exact_declaration_bindings']),
                type_witnesses=len(plan['expected_type_witnesses']),**summary(),
                plan_sha256=prev.digest(files['knot-plan.json']),observer_sha256=prev.digest(files[AUDITOR.lower()+'.ml']),
                continuation_sha256=prev.digest(block),expected_commands=jobs,expected_abbreviation_snapshots=len(units)+1,
                expected_new_constants=121,expected_new_definitions=115,expected_new_types=TYPES,bodies=bodies,
                plan_inputs=len(plan['inputs']),source_bytes=sum(len(files[u.lower()+'.ml']) for u in units[:-2]),
                source_only=True,preview_only=True,
                predecessor_checked=False,component_replay_accepted=False,proof_acceptance=False,full_port_complete=False)
