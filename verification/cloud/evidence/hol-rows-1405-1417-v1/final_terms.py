"""Independent checks of the final datatype, selectors and complete term stream."""
from collections import Counter
import json
from check_hol_stage2_delta import check_declaration
from hol_knot_audit import _direct_head
from hol_knot_types import _definitions
from hol_stage2_inductives import _all, _app, _eq, _fun, _hoist, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _public_term, _term, require
from replay_hol_knot import recursive_body

IRUN_SHA = 'ed9d2d4dbd9c588e609fcee26f6298378c3dc803e2aaba2f32269d850bab9bd2'


def fields():
    n,x,cache,force,err = map(_type,('num','kexpr','source_cached_state','source_force_state','source_error'))
    commands = _type('list',_type('source_force_command'))
    def field(inputs,out):
        result = _type('sum',err,_type('prod',out,cache))
        return _fun(*inputs,cache,force,commands,result,force,BOOL)
    unary = field([n,x],x)
    binary = field([n,x,x],BOOL)
    return (field([BOOL,n,x],x),unary,unary,binary,binary,unary)


def inherited(prev,state):
    """Replay the independent least-predicate models against the preserved definitions."""
    path = prev.CLOUD/'evidence/hol-rows-568-715-v1/irun_review.py'
    irun = prev.load('_final_irun',path,prev.p.d.read(path,IRUN_SHA))
    split = prev.previous.previous.previous
    ty,eq,_ = irun.relation_terms()
    num = _type('num')
    stack = _type('list',num)
    target = _type('list',_type('option',num))
    hoist = _fun(num,_fun(num,stack),target,stack,target,BOOL)
    expected = {'source_hRun':(hoist,_alpha(_hoist()[0])),irun.HEAD:(ty,eq[2])}
    for i,head in zip((1308,1314,1349),split.s.HEADS,strict=True):
        ty,rhs,_ = split.math.relation(i,head)
        expected[head] = (ty,rhs)
    m = prev.math
    params = m.parameters(state['constants'].get(m.GOOD,()))
    require(len(params) == 2 and m.good_type(*params) == state['constants'][m.GOOD],
            'wrong inherited GoodB polymorphism')
    require(all(state['types'].get(k) == v for k,v in prev.previous.previous.s.TYPES.items()),
            'wrong inherited frontend types')
    body = _alpha(m.formula(prev.s,('var','E'),('var','G'),expand=True)[0])
    expected[prev.s.HEAD] = (m.HEAD_TYPE,body)
    rows = [item for item in state['terms']['DEFINITION'] if item['alpha'][1][2][1] in expected]
    observed = _definitions(rows,state['constants'])
    require(len(rows) == len(expected) == 6 and all(state['constants'].get(name) == ty
            and observed.get(name) == rhs for name,(ty,rhs) in expected.items()),'wrong inherited relation')
    digest = prev.digest(json.dumps(observed[prev.s.HEAD],separators=(',',':')).encode())
    require(digest == prev.s.BODY_SHA and all(state['constants'].get(name) == ty for name,ty in m.OPS.items())
            and set(prev.p.d.PENDING_HEADS) | set(prev.p.h.history.OWNERS) <= state['constants'].keys()
            and all(state['types'].get(name) == 0 for name in (prev.p.TYPE,*prev.s.TYPES,
                    *prev.previous.s.TYPES,'source_force_state','source_force_command','source_cached_state')),
            'wrong inherited signature')
    return list(expected),digest


def projections(s,observed,constants):
    """Compare complete equations by binder index, distinguishing equal-typed arguments."""
    callback = _type(s.CALLS)
    args = [('v',name,t) for name,t in zip(('core','whnf','infer','defeq','eager','io'),fields(),strict=True)]
    record = _app(('c',s.CONSTRUCTOR,_fun(*fields(),callback)),*args)
    for name,variable in zip(s.PROJECTIONS,args,strict=True):
        result = variable[2]
        ty = _fun(callback,result)
        lhs = _app(('c',name,ty),record)
        equation = _all(args,_eq(result,lhs,variable))
        require(constants.get(name) == ty and observed[name]['alpha'] == _alpha(equation),
                'different callback selector '+name)


def registrations(prev,s,nested,old,new,plan,proofs,bindings):
    require(new['type_rows'] == [(s.CALLS,0),*old['type_rows']] and s.CALLS not in old['types']
            and new['types'] == dict(old['types'],**s.TYPES) and not set(s.ABBREVIATIONS) & new['types'].keys()
            and new['constant_rows'][71:] == old['constant_rows']
            and new['terms']['DEFINITION'][69:] == old['terms']['DEFINITION']
            and all(new['terms'][k] == old['terms'][k] for k in ('AXIOM','REWRITE')),
            'changed prior state or type order')
    require(list(proofs) == s.NAMES == plan['expected_type_witnesses'],'wrong callback witness order')
    constants = new['constants']
    rhs = _definitions(new['terms']['DEFINITION'][:69],constants)
    def verify(label,expected):
        require(_term(proofs[label],new['types'],constants,0)['alpha'] == _alpha(expected),
                'changed callback witness '+label)
    schema = {s.CALLS:(_type(s.CALLS),fields(),[tuple(range(6))])}
    scan = prev.previous.previous
    entry, = plan['expected_type_bindings']
    _,extra,bodies = scan.math.simple(nested,s.CALLS,entry,rhs,constants,verify,schema)
    heads = list(bindings)
    i = heads.index(s.PROJECTIONS[0])
    added = [*heads[:i],*extra,*heads[i:]]
    defined = [*heads[:i],*bodies,*heads[i:]]
    require(heads[i:i+6] == s.PROJECTIONS and i == 56 and extra[3] == s.CONSTRUCTOR
            and set(added).isdisjoint(old['constants']) and len(set(added)) == 71
            and new['constant_rows'][:71] == [(name,constants[name]) for name in reversed(added)]
            and list(rhs) == list(reversed(defined)) and len(set(defined)) == 69,
            'wrong callback insertion or primitive order')
    result = dict(new_constants=71,new_definitions=69,new_types=s.TYPES,
                  constructor_links={s.CONSTRUCTOR:extra[2]},bijections=sorted(extra[:2]),witnesses=s.NAMES,
                  declaration_bodies=bindings,full_port_complete=False)
    return result,rhs,extra


def mathematical_review(prev,s,nested,old,new,plan,audit,checked,events):
    def term(raw,free=0):
        return _term(raw,new['types'],new['constants'],free)
    def take(*prefix,n):
        require(events,'missing observation')
        row = events.popleft()
        require(len(row) == len(prefix)+n and row[:-n] == list(prefix),'wrong theorem event')
        return row[-n:]
    names,commitment = inherited(prev,old)
    require(inherited(prev,new) == (names,commitment),'inherited commitment changed')
    scan = prev.previous.previous
    binders,renamed,declarations = {},[],{}
    for kind,name,key in (('FINAL_EXPORT','exports','expected_exact_exports'),
                          ('FINAL_DECLARATION','declarations','expected_exact_declaration_bindings')):
        binders[name] = []
        entries = []
        for entry in plan[key]:
            label = entry['name']
            opened = raw = mapping = None
            if entry.get('kind') == 'new_recursive_definition':
                opened, = take('FINAL_HEAD',label,entry['head'],n=1)
            if events and events[0][0] == 'FINAL_REPARSE':
                raw, = take('FINAL_REPARSE',label,n=1)
            left,right = (term(t) for t in take(kind,label,'0','0',n=2))
            require(left['alpha'] == right['alpha'],'different conclusion '+label)
            if raw is not None:
                mapping = scan.math.reparse(term(raw)['alpha'],right['alpha'])
                renamed.append(dict(name=label,mapping=mapping,raw=raw))
            if opened is not None:
                head = entry['head']
                tree = term(opened,1)['alpha']
                if raw is not None:
                    tree = scan.math.rename(tree,mapping)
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
    proofs = {key:take('FINAL_WITNESS',key,'0','0',n=1)[0] for key in s.NAMES}
    require(not events and len(renamed) == checked['renamings'],'trailing events or wrong reparse count')
    bodies = {r['head']:r['kind'] for r in plan['expected_exact_declaration_bindings']}
    require(list(bodies) == list(declarations) and len(bodies) == 67
            and Counter(bodies.values()) == dict(new_definition=48,new_recursive_definition=19),
            'wrong declaration counts')
    delta,rhs,extra = registrations(prev,s,nested,old,new,plan,proofs,bodies)
    projections(s,declarations,new['constants'])
    for head,actual in declarations.items():
        kind = bodies[head]
        if kind == 'new_definition':
            _direct_head(head,actual['alpha'],new['constants'][head])
        check_declaration(head,kind,actual['hex'],rhs[head],new)
    expected = dict(registrations=delta,datatype_constants=extra,renamings=renamed,witnesses=proofs,
                    callback_projections=s.PROJECTIONS,inherited_body_sha256=commitment,
                    abbreviations=dict(snapshots=16,added=[],final_names=s.ABBREVIATIONS,full_port_complete=False))
    require(all(prev.encoded(audit[k]) == prev.encoded(v) for k,v in expected.items()),'different final registration audit')
    return dict(bodies=Counter(bodies.values()),binder_changes=binders,alpha_renamed_exports=len(binders['exports']),
                alpha_renamed_declarations=len(binders['declarations']),
                generated_type_renamings=[r['name'] for r in renamed],checked_union_heads=list(prev.p.d.UNION),
                checked_history_heads=sorted(prev.p.d.PENDING_HEADS),checked_history_dependencies=prev.p.h.history.OWNERS,
                auxiliary_witness_sha256={k:prev.digest(bytes.fromhex(v)) for k,v in proofs.items()},
                checked_inherited_predicates=list(names),inherited_body_sha256=commitment,
                callback_equation_sha256={k:declarations[k]['sha256'] for k in s.PROJECTIONS},
                constructor_links=delta['constructor_links'],checked_types=delta['new_types'])
