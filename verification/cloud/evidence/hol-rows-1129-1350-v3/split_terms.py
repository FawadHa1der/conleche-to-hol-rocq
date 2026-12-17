"""Typed model checks for the three installer relations and pending datatype.

All recurrence equations and closed witness terms derive from fixed source
specifications, independently of the runtime registry. No proof is executed.
"""
from collections import Counter
import re
from hol_stage2_inductives import _all, _app, _bind, _eq, _fun, _implies, _join, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _term, _public_term, require
from hol_knot_types import _body, _definitions, _witnesses
from replay_hol_knot import check_delta, recursive_body

NUM = _type('num')
PENDING = _type('source_split_pending')
FIELDS = (_type('source_split_group'),NUM,NUM)


def relation(index,head):
    """Derive the least closed relation and its three theorems from NIL and CONS."""
    require(index in (1308,1314,1349),'unreviewed relation')
    seq = lambda t:_type('list',t)
    expr,name,decl = map(_type,('kexpr','kname','kdeclaration'))
    mode,calls = map(_type,('source_mode','source_calls'))
    triple = _nested('prod',expr,seq(expr),seq(_type('prod',name,expr)))
    pins = seq(_nested('prod',seq(NUM),*([triple]*8)))
    ds = seq(decl)
    env = _type('source_indexed_env' if index == 1349 else 'source_full_env')
    state = _nested('prod',NUM,env,seq(PENDING))
    error = _type('prod',_type('source_error'),NUM)
    result = _type('sum',error,state)
    m,p,f,c = ('v','m',mode),('v','p',pins),('v','f',NUM),('v','c',calls)
    rule_tail = []
    if index == 1349:
        # Cached steps use one fixed fuel and the same exclusive/key arguments.
        args = [f,m,('v','exclusive',_fun(expr,BOOL)),('v','key',_fun(expr,NUM,NUM)),p]
        fn = _fun(*(a[2] for a in args),state,decl,result)
        action = _app(('c','source_actualCachedInstallDecl',fn),*args)
    else:
        args = [c,p] if index == 1308 else [m,p]
        supplied = c
        if index == 1314:
            # Only the pure fueled clause permits a new fuel for each CONS.
            supplied = _app(('c','source_pureKnot',_fun(mode,NUM,calls)),m,f)
            rule_tail = [f]
        fn = _fun(calls,pins,state,decl,result)
        action = _app(('c','source_splitInstallDecl',fn),supplied,p)
    ty = _fun(*(a[2] for a in args),ds,state,state,BOOL)
    symbol,q = ('c',head,ty),('v','Q',ty)
    x,y,z = [('v',k,state) for k in 'xyz']
    xs,d,tail = ('v','xs',ds),('v','d',decl),('v','tail',ds)
    nil = ('c','NIL',ds)
    cons = _app(('c','CONS',_fun(decl,ds,ds)),d,tail)
    ok = _eq(result,_app(action,x,d),_app(('c','INR',_fun(state,result)),y))
    variables = [*args,xs,x,z]
    def premise(r):
        return _join('/\\',ok,_app(r,*args,tail,y,z))
    def rules(r):
        a = _all([*args,x],_app(r,*args,nil,x,x))
        b = _implies(premise(r),_app(r,*args,cons,x,z))
        return _join('/\\',a,_all([*args,d,tail,x,y,z,*rule_tail],b))
    def cases(r):
        a = _join('/\\',_eq(ds,xs,nil),_eq(state,z,x))
        b = _bind('?',[d,tail,y,*rule_tail],_join('/\\',_eq(ds,xs,cons),premise(r)))
        return _join('\\/',a,b)
    now,alt = _app(symbol,*variables),_app(q,*variables)
    closed = _all(variables,_implies(cases(q),alt))
    least = _bind(None,variables,_all([q],_implies(closed,alt)))
    induct = _all([q],_implies(rules(q),_all(variables,_implies(now,alt))))
    return ty,_alpha(least),tuple(map(_alpha,(rules(symbol),induct,_all(variables,_eq(BOOL,now,cases(symbol))))))


def auxiliary(s,old,new,plan,registered,events):
    """Check actual chronological order before projecting any ordinary declaration."""
    require(s.TYPE not in old['types'] and set(s.HEADS).isdisjoint(old['constants'])
            and s.d.PENDING_HEADS <= old['constants'].keys() and s.h.history.OWNERS.keys() <= old['constants'].keys()
            and new['type_rows'] == [(s.TYPE,0),*old['type_rows']]
            and new['types'] == {**old['types'],s.TYPE:0}
            and new['constant_rows'][194:] == old['constant_rows']
            and new['terms']['DEFINITION'][192:] == old['terms']['DEFINITION']
            and all(new['terms'][k] == old['terms'][k] for k in ('AXIOM','REWRITE')),
            'changed inherited state or datatype boundary')
    require(list(registered) == list(s.REGISTRY),'wrong run registry order')
    constants = new['constants']
    defs = new['terms']['DEFINITION'][:192]
    rhs = _definitions(defs,constants)
    mk,dest = '_mk_'+s.TYPE,'_dest_'+s.TYPE
    recspace = _type('recspace',_nested('prod',*FIELDS))
    ctor = _fun(*FIELDS,PENDING)
    alias = rhs[s.CONSTRUCTOR]
    require(constants[mk] == _fun(recspace,PENDING) and constants[dest] == _fun(PENDING,recspace)
            and alias[0] == 'c' and re.fullmatch('_[0-9]+',alias[1])
            and alias[2] == constants[s.CONSTRUCTOR] == ctor
            and rhs.get(alias[1]) == _alpha(_body(s.TYPE,0,FIELDS)),'changed pending datatype model')
    startup = {s.TUNIT:[mk,dest,alias[1],s.CONSTRUCTOR]}
    keys = [*startup[s.TUNIT],*s.HEADS]
    expected = dict(zip(s.TYPE_NAMES,map(_alpha,_witnesses(s.TYPE,[(s.CONSTRUCTOR,FIELDS)])),strict=True))
    rules = {}
    for index,(unit,head,_,_) in s.RELATIONS.items():
        ty,least,trio = relation(index,head)
        require(constants.get(head) == ty and rhs.get(head) == least,'wrong least relation '+head)
        startup[unit] = [head]
        expected.update(zip(s.REGISTRY[unit],trio,strict=True))
        rules[s.REGISTRY[unit][0]] = head
    heads = {item['name']:item['head'] for item in plan['expected_exact_declaration_bindings']}
    order = []
    for row in plan['ordered_sources']:
        order.extend(startup.get(row['unit'],[]))
        order.extend(heads[n] for n in row['declaration_bindings'])
    require(len(order) == len(set(order)) == 194 and list(expected) == s.NAMES
            and [n for n,_ in new['constant_rows'][:194]] == order[::-1]
            and list(rhs) == [n for n in reversed(order) if n not in (mk,dest)],
            'wrong definition or registration order')
    def decode(raw,free=0):
        return _term(raw,new['types'],constants,free)['alpha']
    proofs = {}
    def take(*fields,n=1):
        require(events,'missing witness')
        row = events.popleft()
        require(len(row) == len(fields)+n and row[:-n] == list(fields),'wrong witness event')
        return row[-n:]
    for name,term in expected.items():
        if name in rules:
            head = rules[name]
            opened, = take('SPLIT_HEAD',name,head)
            left,right = take('SPLIT_RULES',name,'0','0',n=2)
            require(recursive_body(decode(opened,1),head,constants[head]) == decode(left) == decode(right) == term,
                    'wrong registered rule parse')
        value, = take('SPLIT_WITNESS',name,'0','0')
        require(decode(value) == term and (name not in rules or right == value),'wrong witness '+name)
        proofs[name] = value
    require(not events and all(registered[u] == [proofs[k] for k in trio] for u,trio in s.REGISTRY.items()),
            'different relation witnesses or extra events')
    ordinary = [r for r in defs if r['alpha'][1][2][1] not in keys]
    rows = [r for r in new['constant_rows'][:194] if r[0] not in keys]
    require(len(ordinary) == len(rows) == 187,'unexpected ordinary delta')
    view = dict(new,type_rows=old['type_rows'],constant_rows=rows+old['constant_rows'],
                terms=dict(new['terms'],DEFINITION=ordinary+old['terms']['DEFINITION']))
    summary = dict(new_constants=194,new_definitions=192,types=[s.TYPE],relations=s.HEADS,
                   auxiliaries=sorted(keys))
    return view,proofs,summary


PROJECTION = 'Source_cached_shape_congruence.SOURCE_INDEXED_SIMPLE_READ_CONGRUENCE'


def projection(first,second):
    """Row 1277. Each of the last two args binders has its own list element type."""
    env = _type('source_indexed_env')
    left,right = ('v','left',env),('v','right',env)
    name,expr,cv = map(_type,('kname','kexpr','constant_val'))
    us = _type('list',_type('klevel'))

    def same(symbol,result,*fields):
        head = ('c','source_indexed'+symbol,_fun(env,*fields,result))
        args = [('v','x'+str(i),t) for i,t in enumerate(fields)]
        return _all(args,_eq(result,_app(head,left,*args),_app(head,right,*args)))

    premise = same('Find',_type('option',_type('constant_info')),name)
    conclusion = _join('/\\',same('EtaCtorShape',BOOL,expr),same('IsCtorApp',BOOL,expr),
                       same('UnfoldableHead',BOOL,expr),same('HeadHint',_type('reducibility_hint'),expr),
                       same('IotaNeverProp',BOOL,cv,us),same('IotaCase3',BOOL,_type('rec_rule'),cv,us),
                       same('NatOpStored',BOOL,name),same('ProjCert',BOOL,name,_type('list',first)),
                       same('ProjCertAt',BOOL,BOOL,name,_type('list',second)))
    return _all([left,right],_implies(premise,conclusion))


def check_projection(tree,mapping):
    require(len(mapping) == 2,'expected two independent projection argument types')
    a,b = [('var',x) for x in mapping]
    require(tree in (_alpha(projection(a,b)),_alpha(projection(b,a))),
            'unexpected projection congruence formula')


def mathematical_review(s,old,new,plan,audit,checked,registered,events):
    """Rebuild typed formulas, closedness, binder changes and actual primitive bodies."""
    def term(raw,free=0):
        return _term(raw,new['types'],new['constants'],free)
    def take(*prefix,n):
        require(events,'missing observation')
        row = events.popleft()
        require(len(row) == len(prefix)+n and row[:-n] == list(prefix),'wrong theorem event')
        return row[-n:]
    binders,renamed,declarations,maps = {},[],{},{}
    for kind,name,key in (('SPLIT_EXPORT','exports','expected_exact_exports'),
                          ('SPLIT_DECLARATION','declarations','expected_exact_declaration_bindings')):
        binders[name] = []
        entries = []
        for entry in plan[key]:
            label = entry['name']
            opened = substitution = None
            if entry.get('kind') == 'new_recursive_definition':
                opened, = take('SPLIT_HEAD',label,entry['head'],n=1)
            if events and events[0][0] == 'SPLIT_RENAME':
                a,b,raw = take('SPLIT_RENAME',label,n=3)
                substitution = a,b
                renamed.append({'name':label,'from':a,'to':b,'raw':raw})
            left,right = (term(t) for t in take(kind,label,'0','0',n=2))
            require(left['alpha'] == right['alpha'],'different conclusion '+label)
            if substitution:
                original = term(raw)['alpha']
                forward,reverse = s.fresh.type_map(a,b,original,left['alpha'],right['alpha'])
                require(label not in maps,'duplicate projection or generated type map')
                maps[label] = forward
            if label == PROJECTION:
                require(substitution and entry['quotation_sha256'] ==
                        'cbfa39daa8ad6967f356beadd6967b59ebf16892edca351a6d8706a85e2e0302',
                        'missing projection type map or changed quotation')
                check_projection(original,forward)
                check_projection(right['alpha'],reverse)
            if opened is not None:
                head = entry['head']
                tree = term(opened,1)['alpha']
                if substitution:
                    original = tree
                    tree = s.fresh.transport(original,forward)
                    require(s.fresh.transport(tree,reverse) == original,'invalid generated recursive type')
                require(recursive_body(tree,head,new['constants'][head]) == right['alpha'],
                        'different recursive head '+head)
            if name == 'declarations':
                declarations[label] = right['hex']
            if left['hex'] != right['hex']:
                binders[name].append(label)
            entries.append(dict(name=label,quotation_sha256=entry['quotation_sha256'],
                                expected=_public_term(left),actual=_public_term(right)))
        require(len(entries) == checked[name] and s.encoded(entries) == s.encoded(audit[name]),
                'different recorded terms')
    view,proofs,combined = auxiliary(s,old,new,plan,registered,events)
    delta = check_delta(old,view,dict(plan,expected_type_bindings=[],expected_type_witnesses=[]),declarations,{})
    bodies = Counter(delta['declaration_bodies'].values())
    require(bodies == Counter(new_definition=133,new_recursive_definition=54)
            and delta['new_constants'] == delta['new_definitions'] == 187 and not delta['new_types']
            and PROJECTION in maps and len(maps) == len(renamed) == checked['renamings'],'wrong ordinary declarations or generated types')
    expected = dict(ordinary_registrations=delta,combined_registrations=combined,renamings=renamed,
                    registrations=dict(delta,new_types={s.TYPE:0},new_definitions=192,new_constants=194),
                    auxiliary_witnesses=proofs,witnesses={k:proofs[k] for k in s.TYPE_NAMES},
                    abbreviations=dict(snapshots=226,added=[],full_port_complete=False,
                        final_names=['nat_pin_set','source_promise_payload','string']))
    require(all(s.encoded(audit[k]) == s.encoded(v) for k,v in expected.items()),'different registration audit')
    return dict(bodies=bodies,binder_changes=binders,alpha_renamed_exports=len(binders['exports']),
                alpha_renamed_declarations=len(binders['declarations']),
                generated_type_renamings=[r['name'] for r in renamed],generated_type_maps=maps,
                checked_union_heads=list(s.d.UNION),
                checked_history_heads=sorted(s.d.PENDING_HEADS),checked_history_dependencies=s.h.history.OWNERS,
                auxiliary_witness_sha256={k:s.digest(bytes.fromhex(v)) for k,v in proofs.items()},
                checked_constructor=s.CONSTRUCTOR,checked_constructor_alias=next(
                    k for k in combined['auxiliaries'] if re.fullmatch('_[0-9]+',k)))
