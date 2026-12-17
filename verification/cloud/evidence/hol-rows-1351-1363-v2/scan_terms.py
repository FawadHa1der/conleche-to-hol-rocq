"""Independent frontend primitive, witness and reparsing checks.

Assumes an already authenticated raw trace. Does not execute HOL or rely
on the driver's summary to choose declarations, equations or slot layouts.
"""
from collections import Counter
import re

from check_hol_stage2_delta import applications, check_declaration
from hol_knot_audit import _direct_head
from hol_knot_types import _definitions, _variables
from hol_stage2_inductives import (_all, _app, _bind, _eq, _fun, _implies, _join, _nested, _type)
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _public_term, _term, require
from replay_hol_knot import recursive_body


A,B,Z = [('var',x) for x in 'ABZ']
NUM = _type('num')
BYTES = _type('list',NUM)
VALUE = _type('scan_value')
RESULT = _type('scan_result',A)
STEP = _type('scan_step',A,B)
ERROR = _type('full_failure')
# Exact constructor payload slot indexes. A null entry represents choice.
# These tables follow the original declaration, including duplicate num slots.
SIMPLE = {
    'scan_result':(RESULT,(A,BYTES,NUM),[(0,1,None),(None,1,0)]),
    'scan_step':(STEP,(RESULT,BYTES,B),[(0,None,None),(None,0,1)]),
    'full_line':(_type('full_line'),(NUM,NUM,NUM,VALUE),
                 [(0,1,2,3),(0,None,None,1),(None,)*4,(None,)*4]),
    'full_failure':(ERROR,(NUM,NUM,BYTES),
                    [(0,1,None),(0,1,None),(0,None,None),(0,None,None),(None,None,0),
                     (None,None,None),(0,None,1)]),
    'full_pipeline_failure':(_type('full_pipeline_failure'),(ERROR,_type('kernel_error')),
                             [(0,None),(None,0)]),
}
BEFORE = {'scan_result':'scan_result_map','scan_step':'scan_result_map','scan_value':'scan_result_map',
          'full_line':'scan_payloads','full_failure':'full_bind','full_pipeline_failure':'full_runPipeline'}


def simple(nested,name,entries,rhs,constants,verify,schemas=SIMPLE):
    result,slots,patterns = schemas[name]
    ty = _nested('prod',*slots)
    space = _type('recspace',ty)
    mk,dest = '_mk_'+name,'_dest_'+name
    require(constants[mk] == _fun(space,result) and constants[dest] == _fun(result,space),
            'wrong type maps '+name)
    p,x = ('v','p',_fun(result,BOOL)),('v','x',result)
    g = ('v','g',_fun(result,Z))
    aliases,premises,functions,equations = {},[],[],[]
    for i,(entry,pattern) in enumerate(zip(entries['constructors'],patterns,strict=True)):
        ctor = entry['name']
        fields = [slots[pattern.index(j)] for j in range(entry['arity'])]
        scheme = _fun(*fields,result)
        alias = rhs[ctor]
        require(entry['tag'] == i and constants[ctor] == scheme and alias[0] == 'c'
                and re.fullmatch(r'_[1-9][0-9]*',alias[1])
                and alias[2] == constants[alias[1]] == scheme,'wrong constructor '+ctor)
        aliases[ctor] = alias[1]
        args = _variables(fields)
        data = [args[k] if k is not None else nested._choice(('v','x',t),('c','T',BOOL))
                for t,k in zip(slots,pattern,strict=True)]
        tup = data[-1]
        for j in reversed(range(len(slots)-1)):
            prod = _nested('prod',*slots[j:])
            tup = _app(('c',',',_fun(*prod[2],prod)),data[j],tup)
        numeral = _app(('c','NUMERAL',_fun(NUM,NUM)),('c','_0',NUM))
        for _ in range(i):
            numeral = _app(('c','SUC',_fun(NUM,NUM)),numeral)
        empty = _bind(None,[('v','n',NUM)],('c','BOTTOM',space))
        constr = ('c','CONSTR',_fun(NUM,ty,_fun(NUM,space),space))
        encoder = _bind(None,args,_app(constr,numeral,tup,empty))
        model = _bind(None,args,_app(('c',mk,constants[mk]),_app(encoder,*args)))
        require(rhs[alias[1]] == _alpha(model),'different primitive constructor '+ctor)
        value = _app(('c',ctor,scheme),*args)
        f = ('v','f'+str(i),_fun(*fields,Z))
        functions.append(f)
        premises.append(_all(args,_app(p,value)))
        equations.append(_all(args,_eq(Z,_app(g,value),_app(f,*args))))
    induction = _all([p],_implies(_join('/\\',*premises),_all([x],_app(p,x))))
    recursion = _all(functions,_bind('?', [g],_join('/\\',*equations)))
    for label,expected in zip(entries['witnesses'],(induction,recursion),strict=True):
        verify(label,expected)
    bodies = [*aliases.values(),*aliases]
    return [name],[mk,dest,*bodies],bodies


def canonical_scan_value(p,state,proofs):
    """Fingerprint the authenticated diagnostic block independently of model construction.

    Normalize only genvar suffixes, by chronological index in each registry.
    The public names, alias targets, instantiated types, constructor bodies
    including the isomorphisms, and closed witnesses all remain in order.
    The caller separately checks the inherited state and surrounding names.
    """
    types,constants,definitions = [seq[::-1] for seq in (
        state['type_rows'],state['constant_rows'],state['terms']['DEFINITION'])]
    t = types.index(('scan_value',0))
    j = [n for n,_ in constants].index('ScanNat')
    k = [r['alpha'][1][2][1] for r in definitions].index('ScanNat')
    require(t >= 3 and j >= 22 and k >= 14,'missing scan_value registry entries')
    names = {}
    for i,(name,arity) in enumerate(types[t-3:t]):
        require(arity == 0 and re.fullmatch('(list|prod)_[0-9]+',name),'wrong helper type')
        names[name] = name.split('_')[0]+'@'+str(i)
        for prefix in ('_mk_','_dest_'):
            names[prefix+name] = prefix+names[name]
    for i,(name,_) in enumerate(constants[j-14:j]):
        require(re.fullmatch('_[0-9]+',name),'wrong generated constructor')
        names[name] = 'constructor@'+str(i)
    require(not set(names.values()) & (state['constants'].keys() | state['types'].keys()),
            'ambiguous normalized names')
    def normalize(node):
        if isinstance(node,tuple):
            return tuple(normalize(x) for x in node)
        return names.get(node,node)
    detail = {key:_term(proofs[key],state['types'],state['constants'],0)['alpha']
              for key in ('Scan.scan_value_INDUCT','Scan.scan_value_RECURSION')}
    record = dict(types=normalize(tuple(types[t-3:t+1])),
                  constants=normalize(tuple(constants[j-22:j+6])),
                  primitives=normalize(tuple(r['alpha'] for r in definitions[k-14:k+6])),
                  witnesses=detail)
    return p.digest(p.encoded(record))


def registrations(s,nested,old,new,plan,proofs,heads):
    require(new['constant_rows'][280:] == old['constant_rows'] and new['type_rows'][9:] == old['type_rows']
            and new['terms']['DEFINITION'][262:] == old['terms']['DEFINITION']
            and all(new['terms'][k] == old['terms'][k] for k in ('AXIOM','REWRITE')),
            'changed inherited kernel state')
    require(list(proofs) == plan['expected_type_witnesses'],'wrong witness sequence')
    constants = new['constants']
    rhs = _definitions(new['terms']['DEFINITION'][:262],constants)
    def verify(label,expected):
        actual = _term(proofs[label],new['types'],constants,0)
        require(actual['alpha'] == _alpha(expected),'changed datatype statement '+label)
    pending,types,links = {},{},{}
    for entry in plan['expected_type_bindings']:
        name = entry['name']
        if name == 'scan_value':
            labels,added,bodies = nested.verify_scan_value(old,new,proofs)
        else:
            labels,added,bodies = simple(nested,name,entry,rhs,constants,verify)
        types.update({n:s.TYPES.get(n,0) for n in labels})
        for c in entry['constructors']:
            key = c['name']
            links[key] = rhs[key][1]
        pending.setdefault(BEFORE[name],[]).append((added,bodies))
    order,defined = [],[]
    for head in heads:
        for added,bodies in pending.pop(head,[]):
            order.extend(added)
            defined.extend(bodies)
        order.append(head)
        defined.append(head)
    require(not pending and len(types) == 9 and list(types.items()) == new['type_rows'][:9][::-1]
            and len(set(order)) == 280 and order[::-1] == [k for k,_ in new['constant_rows'][:280]]
            and len(set(defined)) == 262 and defined[::-1] == list(rhs),'changed registration order')
    bijections = sorted(prefix+n for n in types for prefix in ('_mk_','_dest_'))
    require(set(order)-set(defined) == set(bijections) and len(set(links.values())) == 23,
            'bad bijections or constructor aliases')
    return dict(new_constants=280,new_definitions=262,new_types=types,constructor_links=links,
                bijections=bijections,witnesses=list(proofs),full_port_complete=False),rhs


def reparse(original,actual):
    """Unify the two entire syntax trees, allowing only disjoint, reversible ?n renames."""
    forward,reverse = {},{}
    def match(left,right):
        if isinstance(left,tuple):
            require(isinstance(right,tuple) and len(left) == len(right),'different tree structures')
            if left[:1] == ('var',) and left[1].startswith('?'):
                a,b = left[1],right[1]
                require(right[0] == 'var' and re.fullmatch(r'\?[0-9]+',a) and re.fullmatch(r'\?[0-9]+',b)
                        and forward.setdefault(a,b) == b and reverse.setdefault(b,a) == a,
                        'not a generated type bijection')
                return
            for x,y in zip(left,right,strict=True):
                match(x,y)
        else:
            require(left == right,'changed fixed syntax or type')
    match(original,actual)
    require(forward and forward.keys().isdisjoint(reverse),'empty or overlapping type mapping')
    return forward


def rename(tree,mapping):
    if not isinstance(tree,tuple):
        return tree
    if tree[:1] == ('var',) and tree[1].startswith('?'):
        return 'var',mapping[tree[1]]
    return tuple(rename(x,mapping) for x in tree)


def paired_schemes():
    """Derive the four complete schemes from the original Scan and key patterns."""
    value = _type('scan_value')
    values = _type('list',value)
    field = _type('prod',NUM,value)
    parser = _fun(BYTES,_type('scan_result',value))
    def options(first):
        return _type('option',first)
    key = _nested('prod',NUM,NUM,NUM)
    def step(args,target,*pieces):
        state = _nested('prod',*pieces)
        return _fun(*args,BYTES,state,_type('scan_step',target,state))
    fields = _type('list',_type('prod',NUM,parser))
    return {'scan_list_step':step([_fun(NUM,BOOL),parser],value,values,BOOL),
            'scan_obj_step':step([fields,BYTES],value,BOOL,BYTES,_type('list',field)),
            'scan_line_step':step([],_type('full_line'),BOOL,options(_type('prod',NUM,NUM)),options(field)),
            'source_hKeyLt':_fun(key,key,BOOL)}


def paired(head,tree,schema,widths):
    """Derive primitive tuple projections from the full instantiated equation.

    First replace every bound parameter by a field projection of a fresh
    argument. Rebuild the lambda and compare modulo bound names. Inner
    abstractions do not change the outer parameter mapping.
    """
    require(schema == paired_schemes()[head],'different tuple parameter type '+head)
    bound = []
    while tree[0] == 'a' and tree[1][:2] == ('c','!') and tree[2][0] == 'l':
        bound.append(tree[2][1])
        tree = tree[2][2]
    op,(lhs,rhs) = applications(tree)
    const,args = applications(lhs)
    require(op[:2] == ('c','=') and const == ('c',head,schema) and len(args) == len(widths)
            and len(bound) == sum(widths),'wrong tuple definition '+head)
    fields = []
    for _ in args:
        require(schema[:2] == ('con','fun'),'bad tuple scheme')
        field,schema = schema[2]
        fields.append(field)
    variables,replace = _variables(fields),{}
    for width,param,arg in zip(widths,args,variables,strict=True):
        ty = arg[2]
        pieces = []
        for _ in range(width-1):
            ctor,(left,param) = applications(param)
            require(ty[:2] == ('con','prod') and ctor == ('c',',',_fun(*ty[2],ty)),
                    'different tuple syntax')
            a,b = ty[2]
            pieces.append((left,_app(('c','FST',_fun(ty,a)),arg)))
            arg,ty = _app(('c','SND',_fun(ty,b)),arg),b
        for leaf,item in [*pieces,(param,arg)]:
            require(leaf[0] == 'bound' and 0 <= leaf[1] < len(bound)
                    and leaf[2] == bound[-1-leaf[1]] and leaf[1] not in replace,
                    'wrong paired binding')
            replace[leaf[1]] = item
    require(set(replace) == set(range(len(bound))),'unaccounted tuple fields')
    def restore(term,locals_):
        if term[0] == 'bound':
            index = term[1]
            return locals_[-index-1] if index < len(locals_) else replace[index-len(locals_)]
        if term[0] == 'l':
            fresh = ('v','local'+str(len(locals_)),term[1])
            return ('l',fresh,restore(term[2],locals_+[fresh]))
        if term[0] == 'a':
            return _app(restore(term[1],locals_),restore(term[2],locals_))
        require(term[0] == 'c','open tuple body')
        return term
    return _alpha(_bind(None,variables,restore(rhs,[])))


SORTED = 'Source_sort_merge.SOURCE_SORTED'
SORTED_NAME = 'source_sorted'
SORTED_QUOTE = 'f1afd95bd677ba86310b1731734241cb43b12bdaac5c1bafa7203a94bf254b49'


def sorted_clauses(element,kind,close):
    # Row 1358 has one free R in each conjunct. Keep R open in the public
    # theorem, and independently generalize each clause for specification.
    sequence = _type('list',element)
    predicate = _fun(element,BOOL)
    relation = _fun(element,predicate)
    ty = _fun(relation,sequence,BOOL)
    r,h,t = ('v','R',relation),('v','h',element),('v','t',sequence)
    call = _app((kind,SORTED_NAME,ty),r)
    cons = _app(('c','CONS',_fun(element,sequence,sequence)),h,t)
    rule = _app(('c','ALL',_fun(predicate,sequence,BOOL)),_app(r,h),t)
    nil = _eq(BOOL,_app(call,('c','NIL',sequence)),('c','T',BOOL))
    step = _eq(BOOL,_app(call,cons),_join('/\\',rule,_app(call,t)))
    params = [r] if close else []
    return ty,_join('/\\',_all(params,nil),_all([*params,h,t],step))


def check_sorted(entry,registered,raw_open,raw_theorem,opened,parsed,closed,mapping):
    require(entry['name'] == SORTED and entry['head'] == SORTED_NAME
            and entry['quotation_sha256'] == SORTED_QUOTE and entry['kind'] == 'new_recursive_definition',
            'different sorted source')
    target = registered[2][0][2][0]
    require(target[0] == 'var' and re.fullmatch(r'\?[0-9]+',target[1])
            and registered == sorted_clauses(target,'c',True)[0],'specialized sorted relation')
    source = target
    if mapping:
        require(len(mapping) == 1 and list(mapping.values()) == [target[1]],'wrong sorted renaming')
        source = ('var',next(iter(mapping)))
    for actual,element,kind,close in [(raw_open,source,'v',False),(raw_theorem,target,'c',False),
                                      (opened,source,'v',True),(parsed,source,'c',True),(closed,target,'c',True)]:
        require(actual == _alpha(sorted_clauses(element,kind,close)[1]),'changed sorted recursion')


def mathematical_review(p,s,nested,old,new,plan,audit,checked,events):
    def term(raw,free=0):
        return _term(raw,new['types'],new['constants'],free)
    def take(*prefix,n):
        require(events,'missing observation')
        row = events.popleft()
        require(len(row) == len(prefix)+n and row[:-n] == list(prefix),'wrong theorem event')
        return row[-n:]
    binders,renamed,declarations = {},[],{}
    sorted_record = None
    for kind,name,key in (('SCAN_EXPORT','exports','expected_exact_exports'),
                          ('SCAN_DECLARATION','declarations','expected_exact_declaration_bindings')):
        binders[name] = []
        entries = []
        for entry in plan[key]:
            label = entry['name']
            opened = raw = mapping = None
            if label == SORTED:
                require(sorted_record is None,'repeated sorted recursion')
                source,public = take('SCAN_SORTED',label,n=2)
                sorted_record = dict(name=label,parameter='R',opened=source,public=public)
            if entry.get('kind') == 'new_recursive_definition':
                opened, = take('SCAN_HEAD',label,entry['head'],n=1)
            if events and events[0][0] == 'SCAN_REPARSE':
                raw, = take('SCAN_REPARSE',label,n=1)
            left,right = (term(t) for t in take(kind,label,'0','0',n=2))
            require(left['alpha'] == right['alpha'],'different conclusion '+label)
            if raw is not None:
                mapping = reparse(term(raw)['alpha'],right['alpha'])
                renamed.append(dict(name=label,mapping=mapping,raw=raw))
            if opened is not None:
                head = entry['head']
                tree = term(opened,1)['alpha']
                if label == SORTED:
                    original = term(raw)['alpha'] if raw is not None else left['alpha']
                    check_sorted(entry,new['constants'][head],term(source,2)['alpha'],
                                 term(public,1)['alpha'],tree,original,right['alpha'],mapping)
                if raw is not None:
                    tree = rename(tree,mapping)
                closed = recursive_body(tree,head,new['constants'][head])
                require(closed == right['alpha'],'different recursive head '+head)
            if name == 'declarations':
                declarations[entry['head']] = right
            if left['hex'] != right['hex']:
                binders[name].append(label)
            entries.append(dict(name=label,quotation_sha256=entry['quotation_sha256'],
                                expected=_public_term(left),actual=_public_term(right)))
        require(len(entries) == checked[name] and p.encoded(entries) == p.encoded(audit[name]),
                'different recorded terms')
    proofs = {key:take('SCAN_WITNESS',key,'0','0',n=1)[0] for key in plan['expected_type_witnesses']}
    require(sorted_record and not events and len(renamed) == checked['renamings'],'trailing observations or wrong rename count')
    delta,rhs = registrations(s,nested,old,new,plan,proofs,list(declarations))
    nested_hash = canonical_scan_value(p,new,proofs)
    # Independent reconstruction of the published 1351–1352 focus-v2
    # diagnostic (build.tar.zst SHA256 153ba7e9b40ac3f4897689696ca455aa1436ef9271bb9ba336abb65635d0a3cb).
    require(nested_hash == '55874f89325ebe9ddaa6be3114a9319318b7b4b0658ce4df89cdb8b8a25d0561',
            'different nested package against isolated diagnostic')
    require(p.encoded(delta['new_types']) == p.encoded(checked['new_types']),'different reported type names')
    bodies = {}
    for row in plan['expected_exact_declaration_bindings']:
        head,kind = row['head'],row['kind']
        actual = declarations[head]
        schema = new['constants'][head]
        if head in s.PAIRED:
            require(kind == 'new_definition' and rhs[head] ==
                    paired(head,actual['alpha'],schema,s.PAIRED[head]),'wrong tuple projections '+head)
        else:
            if kind == 'new_definition':
                _direct_head(head,actual['alpha'],schema)
            check_declaration(head,kind,actual['hex'],rhs[head],new)
        bodies[head] = kind
    require(Counter(bodies.values()) == dict(new_definition=174,new_recursive_definition=34),
            'wrong declaration counts')
    expected = dict(sorted_closure=sorted_record,registrations=dict(delta,declaration_bodies=bodies),renamings=renamed,witnesses=proofs,
                    abbreviations=dict(snapshots=16,added=[],full_port_complete=False,
                        final_names=['nat_pin_set','source_promise_payload','string']))
    require(all(p.encoded(audit[k]) == p.encoded(v) for k,v in expected.items()),'different registration audit')
    return dict(bodies=Counter(bodies.values()),binder_changes=binders,alpha_renamed_exports=len(binders['exports']),
                alpha_renamed_declarations=len(binders['declarations']),
                generated_type_renamings=[r['name'] for r in renamed],checked_union_heads=list(p.d.UNION),
                checked_history_heads=sorted(p.d.PENDING_HEADS),checked_history_dependencies=p.h.history.OWNERS,
                auxiliary_witness_sha256={k:p.digest(bytes.fromhex(v)) for k,v in proofs.items()},
                sorted_closure_sha256=p.digest(p.encoded(sorted_record)),scan_value_sha256=nested_hash,
                paired_definitions=s.PAIRED,constructor_links=delta['constructor_links'],checked_types=delta['new_types'])
