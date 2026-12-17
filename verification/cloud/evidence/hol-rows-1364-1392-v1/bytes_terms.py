"""Rebuild the byte segment's kernel registrations and theorem observations.

The large generated prelude is decoded from the primitive term back to a
sequence of bytes. The original upstream file supplies the reference bytes.
No proof is launched here.
"""
from collections import Counter
import hashlib

from check_hol_stage2_delta import applications, check_declaration
from hol_knot_audit import _direct_head
from hol_knot_types import _definitions
from hol_stage2_inductives import _all, _app, _eq, _fun, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _public_term, _term, require
from replay_hol_knot import recursive_body

NUM,NAME,DECL = map(_type,('num','kname','kdeclaration'))
DECLS = _type('list',DECL)
NAMES = _type('list',NAME)
FAILURE = _type('full_failure')
ERROR = _type('source_error')
PREP = _type('source_prepared')
FIELDS = (DECLS,NUM,NAMES)
SCHEMAS = {
    'source_prepared':(PREP,FIELDS,[(0,1,2)]),
    'source_byte_failure':(_type('source_byte_failure'),(FAILURE,ERROR),
                           [(0,None),(0,None),(None,0)]),
    'source_split_byte_failure':(_type('source_split_byte_failure'),(FAILURE,ERROR,NUM),
                                 [(0,None,None),(0,None,None),(None,0,1)]),
}
BEFORE = {'source_prepared':'source_preparedDecls','source_byte_failure':'source_builtinPreludeE',
          'source_split_byte_failure':'source_splitRunStream'}
ACCESSORS = {
    'Source_preparation.SOURCE_PREPARED_DECLS':('source_preparedDecls',0,(1,2,0)),
    'Source_preparation.SOURCE_PREPARED_SYNTH':('source_preparedSynth',1,(0,2,1)),
    'Source_preparation.SOURCE_PREPARED_HOISTED':('source_preparedHoisted',2,(0,1,2)),
}
LINE = _type('list',NUM)
TABLE = _type('list',LINE)
LINES,CHUNKS = 'source_builtinPreludeLines','source_builtinPreludeChunks'
LINES_SHA = '1af612ff27a40681a1e7fddaaf1b2fdd524d3235345a36fd0b4ca59f21535191'
HOIST = 'Source_hoist_index.SOURCE_INDEX_BUILD'


def prepared(label,head,scheme,source,public,opened,closed):
    # HOL's frees keeps the last occurrence of a repeated field, so the
    # selected argument is quantified last in each of the three clauses.
    name,index,order = ACCESSORS[label]
    require(name == head and scheme == _fun(PREP,FIELDS[index]),'wrong prepared projection type')
    variables = [('v',n,t) for n,t in zip(('ds','n','moved'),FIELDS,strict=True)]
    packed = _app(('c','SourcePrepared',_fun(*FIELDS,PREP)),*variables)
    quantifiers = [variables[i] for i in order]
    for kind,x,y in [('v',source,opened),('c',public,closed)]:
        rhs = _eq(FIELDS[index],_app((kind,name,scheme),packed),variables[index])
        require(x == _alpha(rhs) and y == _alpha(_all(quantifiers,rhs)),'changed prepared closure '+name)
    return [v[1] for v in quantifiers]


def numeral(n):
    v = ('c','_0',NUM)
    for bit in (bin(n)[2:] if n else ''):
        v = _app(('c','BIT'+bit,_fun(NUM,NUM)),v)
    return _app(('c','NUMERAL',_fun(NUM,NUM)),v)


def hoist(s,old,new,named):
    info = _type('constant_info')
    env = _fun(_type('list',info),NAME,_type('option',_type('prod',NUM,info)))
    index = _type('list',_type('prod',NAME,NUM))
    scheme = _fun(DECLS,index)
    build = ('c',s.NEW,scheme)
    ds = ('v','ds',DECLS)
    start = ('c','source_indexBuildFrom',_fun(DECLS,NUM,index,index))
    require(old['constants'].get(s.OLD) == new['constants'].get(s.OLD) == env
            and s.NEW not in old['constants'] and new['constants'].get(s.NEW) == scheme
            and new['constants'].get(start[1]) == start[2],'unseparated index registrations')
    def lookup(state,name):
        result, = [r for r in state['terms']['DEFINITION'] if r['alpha'][1][2][:2] == ('c',name)]
        return result
    require(lookup(old,s.OLD) == lookup(new,s.OLD),'changed original index')
    body = _app(start,ds,numeral(0),('c','NIL',index))
    primitive = lookup(new,s.NEW)
    require(named['alpha'] == _alpha(_all([ds],_eq(index,_app(build,ds),body)))
            and primitive['alpha'] == _alpha(_eq(scheme,build,('l',ds,body))),
            'changed primitive or named index')
    return dict(old_head=s.OLD,new_head=s.NEW,declaration=HOIST,named_sha256=named['sha256'],
                primitive_sha256=primitive['sha256'])


def elements(tree,field):
    result = _type('list',field)
    constructor = ('c','CONS',_fun(field,result,result))
    while tree != ('c','NIL',result):
        require(tree[0] == 'a' and tree[1][:2] == ('a',constructor),'noncanonical byte list')
        yield tree[1][2]
        tree = tree[2]


def prelude(s,state,data,rows,generated,quoted,parsed):
    chunk,line = rows
    require(state['constants'][LINES] == state['constants'][CHUNKS] == TABLE
            and line['free_variables'] == chunk['free_variables'] == 0
            and generated == line['hex'] and len(generated) == 2*5630365
            and line['sha256'] == LINES_SHA,'wrong prelude bindings')
    # No variables occur in the large generated equation. Check its decoded
    # tree independently of its exact byte encoding and retained digest.
    eq,(lhs,table) = applications(line['alpha'])
    require(eq == ('c','=',_fun(TABLE,TABLE,BOOL)) and lhs == ('c',LINES,TABLE),
            'wrong generated prelude head')
    allowed = {numeral(i):i for i in range(256)}
    decoded = [bytes(allowed.get(n,256) for n in elements(row,NUM)) for row in elements(table,LINE)]
    require(len(decoded) == 253 and all(10 not in row for row in decoded)
            and b'\n'.join(decoded)+b'\n' == data and len(data) == 15700
            and hashlib.sha256(data).hexdigest() == s.UPSTREAM,'different generated prelude')
    x = ('v','x',LINE)
    nl = _app(('c','CONS',_fun(NUM,LINE,LINE)),numeral(10),('c','NIL',LINE))
    append = ('l',x,_app(('c','APPEND',_fun(LINE,LINE,LINE)),x,nl))
    mapping = ('c','MAP',_fun(_fun(LINE,LINE),TABLE,TABLE))
    theorem = _alpha(_eq(TABLE,('c',CHUNKS,TABLE),_app(mapping,append,lhs)))
    require(chunk['alpha'] == parsed['alpha'] == quoted['alpha'] == theorem,'changed chunk equation')
    return dict(lines=253,bytes=15700,upstream_sha256=s.UPSTREAM,lines_equation_bytes=len(generated)//2,
                lines_equation_sha256=LINES_SHA,chunks_equation_sha256=quoted['sha256'],
                full_port_complete=False,proof_acceptance=False)


def registrations(prev,s,nested,old,new,plan,proofs,heads):
    require(new['constant_rows'][84:] == old['constant_rows'] and new['type_rows'][3:] == old['type_rows']
            and new['terms']['DEFINITION'][78:] == old['terms']['DEFINITION']
            and all(new['terms'][k] == old['terms'][k] for k in ('AXIOM','REWRITE')),
            'changed inherited kernel state')
    require(list(proofs) == plan['expected_type_witnesses'],'wrong witness sequence')
    constants = new['constants']
    rhs = _definitions(new['terms']['DEFINITION'][:78],constants)
    def verify(label,expected):
        actual = _term(proofs[label],new['types'],constants,0)
        require(actual['alpha'] == _alpha(expected),'changed datatype statement '+label)
    pending,links = {},{}
    for entry in plan['expected_type_bindings']:
        name = entry['name']
        _,added,bodies = prev.math.simple(nested,name,entry,rhs,constants,verify,SCHEMAS)
        for c in entry['constructors']:
            key = c['name']
            links[key] = rhs[key][1]
        pending[BEFORE[name]] = (added,bodies)
    order,defined = [],[]
    for head in heads:
        if head in pending:
            created,bodies = pending.pop(head)
            order.extend(created)
            defined.extend(bodies)
        order.append(head)
        defined.append(head)
    require(not pending and list(s.TYPES.items()) == new['type_rows'][:3][::-1]
            and len(set(order)) == 84 and order[::-1] == [k for k,_ in new['constant_rows'][:84]]
            and len(set(defined)) == 78 and defined[::-1] == list(rhs),'changed registration order')
    bijections = sorted(prefix+n for n in s.TYPES for prefix in ('_mk_','_dest_'))
    require(set(order)-set(defined) == set(bijections) and len(set(links.values())) == 7,
            'bad bijections or constructor aliases')
    return dict(new_constants=84,new_definitions=78,new_types=s.TYPES,constructor_links=links,
                bijections=bijections,witnesses=list(proofs),full_port_complete=False),rhs


def mathematical_review(prev,s,nested,old,new,plan,audit,checked,events,data):
    def term(raw,free=0):
        return _term(raw,new['types'],new['constants'],free)
    def take(*prefix,n):
        require(events,'missing observation')
        row = events.popleft()
        require(len(row) == len(prefix)+n and row[:-n] == list(prefix),'wrong theorem event')
        return row[-n:]
    lines,chunks = plan['prelude_bindings']
    generated, = take('HBYTES_GENERATED',lines['name'],'0','0',n=1)
    parsed,quoted = take('HBYTES_QUOTED',chunks['name'],'0','0',n=2)
    binders,renamed,declarations,closures = {},[],{},[]
    for kind,name,key in (('BYTES_EXPORT','exports','expected_exact_exports'),
                          ('BYTES_DECLARATION','declarations','expected_exact_declaration_bindings')):
        binders[name] = []
        entries = []
        for entry in plan[key]:
            label = entry['name']
            opened = raw = mapping = None
            if label in ACCESSORS:
                source,public = take('BYTES_PREPARED',label,n=2)
            if entry.get('kind') == 'new_recursive_definition':
                opened, = take('BYTES_HEAD',label,entry['head'],n=1)
            if events and events[0][0] == 'BYTES_REPARSE':
                raw, = take('BYTES_REPARSE',label,n=1)
            left,right = (term(t) for t in take(kind,label,'0','0',n=2))
            require(left['alpha'] == right['alpha'],'different conclusion '+label)
            if raw is not None:
                mapping = prev.math.reparse(term(raw)['alpha'],right['alpha'])
                renamed.append(dict(name=label,mapping=mapping,raw=raw))
            if opened is not None:
                head = entry['head']
                tree = term(opened,1)['alpha']
                if label in ACCESSORS:
                    require(raw is None,'unexpected type rename on ground projection')
                    params = prepared(label,head,new['constants'][head],term(source,4)['alpha'],
                                      term(public,3)['alpha'],tree,right['alpha'])
                    closures.append(dict(name=label,parameters=params,opened=source,public=public))
                if raw is not None:
                    tree = prev.math.rename(tree,mapping)
                require(recursive_body(tree,head,new['constants'][head]) == right['alpha'],
                        'different recursive head '+head)
            if name == 'declarations':
                declarations[entry['head']] = right
            if left['hex'] != right['hex']:
                binders[name].append(label)
            entries.append(dict(name=label,quotation_sha256=entry['quotation_sha256'],
                                expected=_public_term(left),actual=_public_term(right)))
        require(len(entries) == checked[name] and prev.encoded(entries) == prev.encoded(audit[name]),
                'different recorded terms')
    proofs = {key:take('BYTES_WITNESS',key,'0','0',n=1)[0] for key in plan['expected_type_witnesses']}
    require(not events and len(renamed) == checked['renamings'] and [v['name'] for v in closures] == list(ACCESSORS),
            'trailing observations or wrong closure count')
    entries = {entry['name']:entry for entry in plan['expected_exact_declaration_bindings']+plan['prelude_bindings']}
    bodies = {entries[key]['head']:entries[key]['kind'] for row in plan['ordered_sources']
              for key in row['declaration_bindings']}
    delta,rhs = registrations(prev,s,nested,old,new,plan,proofs,bodies)
    require(len(bodies) == 64 and Counter(bodies.values()) == dict(new_definition=47,new_recursive_definition=17),
            'wrong declaration counts')
    i = list(rhs).index(CHUNKS)
    rows = new['terms']['DEFINITION'][i:i+2]
    checks = prelude(s,new,data,rows,generated,term(quoted),term(parsed))
    association = hoist(s,old,new,declarations[s.NEW])
    for head,actual in declarations.items():
        kind = bodies[head]
        if kind == 'new_definition':
            _direct_head(head,actual['alpha'],new['constants'][head])
        check_declaration(head,kind,actual['hex'],rhs[head],new)
    expected = dict(prelude=checks,hoist=association,prepared_closures=closures,
                    registrations=dict(delta,declaration_bodies=bodies),renamings=renamed,witnesses=proofs,
                    abbreviations=dict(snapshots=33,added=[],full_port_complete=False,
                        final_names=['nat_pin_set','source_promise_payload','string']))
    require(all(prev.encoded(audit[k]) == prev.encoded(v) for k,v in expected.items()),'different registration audit')
    return dict(bodies=Counter(bodies.values()),binder_changes=binders,alpha_renamed_exports=len(binders['exports']),
                alpha_renamed_declarations=len(binders['declarations']),
                generated_type_renamings=[r['name'] for r in renamed],checked_union_heads=list(prev.p.d.UNION),
                checked_history_heads=sorted(prev.p.d.PENDING_HEADS),checked_history_dependencies=prev.p.h.history.OWNERS,
                auxiliary_witness_sha256={k:prev.digest(bytes.fromhex(v)) for k,v in proofs.items()},
                prepared_closures_sha256=prev.digest(prev.encoded(closures)),prelude=checks,hoist=association,
                constructor_links=delta['constructor_links'],checked_types=delta['new_types'])
