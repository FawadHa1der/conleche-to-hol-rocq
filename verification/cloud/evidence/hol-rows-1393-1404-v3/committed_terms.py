"""Independent induction, publication datatypes and ordered primitive checks.

Model both occurrences of INR in the inductive clause separately. The
worker fixes the error type. GoodB does not. A hidden type parameter may
never enter the primitive relation body, even on a diagnostic replay.
"""
from collections import Counter
import re
import json

from check_hol_stage2_delta import check_declaration
from hol_knot_audit import _direct_head
from hol_knot_inductive_audit import DECLS, DECL, INDEXED, EXPR, PENDING, PINS, MODE, ERROR
from hol_knot_types import _definitions
from hol_stage2_inductives import _all, _app, _bind, _eq, _fun, _implies, _join, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _public_term, _term, require
from replay_hol_knot import recursive_body


def prod(*args):
    return _nested('prod',*args)


def many(t):
    return _type('list',t)


def option(t):
    return _type('option',t)


NUM,KNAME,ENV = map(_type,('num','kname','source_indexed_env'))
CS = many(_type('constant_info'))
TABLES = many(_type('source_proj_table'))
GROUP = option(_type('source_split_group'))
SLOT = prod(CS,TABLES)
SLOTS = many(SLOT)
BASE_MAP = _fun(KNAME,option(prod(NUM,NUM,NUM)))
CONFIG = [NUM,MODE,_fun(EXPR,BOOL),_fun(EXPR,NUM,NUM),PINS]
SOURCE = [DECLS,BASE_MAP,SLOTS,many(NUM)]
DOMAIN = CONFIG+SOURCE+[NUM,NUM,INDEXED,INDEXED]
HEAD_TYPE = _fun(*DOMAIN,BOOL)
PUBLISHED,CELL,EVENT = map(_type,('source_pub_result','source_pub_cell','source_pub_event'))
PACKET = prod(NUM,PUBLISHED,BOOL)
WORKER = 'source_actualCachedWorkerInstall'
GOOD = 'source_actualCachedGoodB'
SUCCESS = prod(CS,TABLES,GROUP)
RESULT = _type('sum',ERROR,SUCCESS)
WORKER_TYPE = _fun(*CONFIG,ENV,DECL,RESULT)
OPS = {
    'source_andPinOk':_fun(DECL,BOOL),
    'source_frozenCommitOK':_fun(BASE_MAP,SLOTS,NUM,CS,TABLES,BOOL),
    'source_indexedVisible':_fun(ENV,NUM),
    WORKER:WORKER_TYPE,
    'source_indexedWorkerView':_fun(BASE_MAP,SLOTS,NUM,ENV),
    'source_indexedDelta':_fun(ENV,CS,TABLES,ENV),
    'source_indexedPushPending':_fun(many(PENDING),NUM,NUM,GROUP,many(PENDING)),
}
SCHEMAS = {
    'source_pub_result': (PUBLISHED,(RESULT,),[(None,),(0,)]),
    'source_pub_cell': (CELL,(option(NUM),NUM,option(PUBLISHED),option(SLOT),option(PACKET)),[(0,1,2,3,4)]),
    'source_pub_event': (EVENT,(NUM,NUM,BOOL,option(PACKET),PACKET,SLOT),[
        (0,1,2,None,None,None),
        *[(0,1,None,None,None,None)]*7,
        (0,None,None,1,None,None),(0,None,None,None,None,None),
        (0,1,None,None,2,None),(0,None,None,None,None,None),(0,None,None,None,None,1)]),
}
BEFORE = {'source_pub_result':'source_pubWorkerResult','source_pub_cell':'source_pubOwner',
          'source_pub_event':'source_pubStep'}


def good_type(err,group):
    return _fun(*SOURCE,NUM,_type('sum',err,prod(CS,TABLES,group)),BOOL)


def formula(s,phantom,polymorphic,*,expand):
    # Variables are ordered by the original quantifiers, not first use.
    def var(k,t):
        return 'v',k,t
    def call(k,*args,t):
        return _app(('c',k,t),*args)
    def triple(a,b,c):
        tail = prod(b[2],c[2])
        right = call(',',b,c,t=_fun(b[2],c[2],tail))
        return call(',',a,right,t=_fun(a[2],tail,prod(a[2],tail)))
    def conjunction(*terms):
        return _join('/\\',*terms)
    def successor(x):
        return call('SUC',x,t=_fun(NUM,NUM))
    args = [var(k,t) for k,t in zip('fuel mode exclusive key pins ds B slots vis count k p out'.split(),
                                   DOMAIN,strict=True)]
    fuel = args[:5]
    table = args[5:9]
    ds,base,slots,vis = table
    count,k,p,out = args[9:]
    prefix = fuel+table
    n = var('n',NUM)
    i,fe,pending = state = [var('i',NUM),var('fe',ENV),var('pending',many(PENDING))]
    cs,q,g = payload = [var('cs',CS),var('Q',TABLES),var('group',GROUP)]
    before = triple(*state)
    zero = call('NUMERAL',('c','_0',NUM),t=_fun(NUM,NUM))
    def bound(xs):
        length = call('LENGTH',xs,t=_fun(xs[2],NUM))
        return call('<',k,length,t=_fun(NUM,NUM,BOOL))
    decl = call('EL',k,ds,t=_fun(NUM,DECLS,DECL))
    visible = call('EL',k,vis,t=_fun(NUM,many(NUM),NUM))
    lower = [bound(ds),bound(vis)]
    conditions = lower+[_eq(NUM,visible,call('source_indexedVisible',fe,t=_fun(ENV,NUM)))]
    view = call('source_indexedWorkerView',base,slots,visible,t=_fun(BASE_MAP,SLOTS,NUM,ENV))
    worker = call(WORKER,*fuel,view,decl,t=WORKER_TYPE)
    ok = call('INR',triple(cs,q,g),t=_fun(SUCCESS,RESULT))
    conditions.append(_eq(RESULT,worker,ok))
    expanded = conjunction(*lower,call('source_andPinOk',decl,t=_fun(DECL,BOOL)),
                            call('source_frozenCommitOK',base,slots,visible,cs,q,
                                 t=_fun(BASE_MAP,SLOTS,NUM,CS,TABLES,BOOL)))
    def guard(group):
        triple_ty = prod(CS,TABLES,group[2])
        inr = call('INR',triple(cs,q,group),t=_fun(triple_ty,_type('sum',phantom,triple_ty)))
        return call(GOOD,*table,k,inr,t=good_type(phantom,group[2]))
    raw = guard(g)
    delta = call('source_indexedDelta',fe,cs,q,t=_fun(ENV,CS,TABLES,ENV))
    pushed = call('source_indexedPushPending',pending,i,visible,g,
                  t=_fun(many(PENDING),NUM,NUM,GROUP,many(PENDING)))
    rest = [n,successor(k),triple_term(successor(i),delta,pushed,INDEXED),out]
    def run(r,*xs):
        return _app(r,*prefix,*xs)
    actual,candidate = ('c',s.HEAD,HEAD_TYPE),var('candidate',HEAD_TYPE)
    def rhs(r,good):
        return [*conditions,good,run(r,*rest)]
    def rules(r,good):
        nil = _all([*prefix,k,*state],run(r,zero,k,before,before))
        more = _implies(conjunction(*rhs(r,good)),run(r,successor(n),k,before,out))
        return conjunction(nil,_all([*prefix,n,k,*state,*payload,out],more))
    def members(r):
        # The two tuple arguments are not variable head arguments.
        # Thus both tuple equalities survive in the first disjunct,
        # with just the input equality in the successor disjunct.
        nil = conjunction(_eq(NUM,count,zero),_eq(INDEXED,p,before),_eq(INDEXED,out,before))
        more = conjunction(_eq(NUM,count,successor(n)),_eq(INDEXED,p,before),*rhs(r,chosen))
        return _join('\\/',_bind('?',state,nil),_bind('?', [n,*state,*payload],more))
    chosen = expanded if expand else raw
    accepted = _app(actual,*args)
    possible = _app(candidate,*args)
    closure = _all(args,_implies(members(candidate),possible))
    least = _bind(None,args,_all([candidate],_implies(closure,possible)))
    induct = _all([candidate],_implies(rules(candidate,chosen),_all(args,_implies(accepted,possible))))
    cases = _all(args,_eq(BOOL,accepted,members(actual)))
    bridge = _all([candidate],_eq(BOOL,rules(candidate,raw),rules(candidate,expanded)))
    q0 = var('group',polymorphic)
    success = _all([*table,k,cs,q,q0],_eq(BOOL,guard(q0),expanded))
    nil = _all([*prefix,k,p,out],_eq(BOOL,run(actual,zero,k,p,out),_eq(INDEXED,out,p)))
    step = conjunction(*conditions[:3],_bind('?',payload,conjunction(conditions[3],raw,run(actual,*rest))))
    more = _all([*prefix,n,k,*state,out],_eq(BOOL,run(actual,successor(n),k,before,out),step))
    return least,(rules(actual,chosen),induct,cases),bridge,(success,nil,more)


def triple_term(first,second,third,result):
    _,tail = result[2]
    pair = _app(('c',',',_fun(*tail[2],tail)),second,third)
    return _app(('c',',',_fun(NUM,tail,result)),first,pair)


def parameters(tree):
    found = {}
    def walk(node):
        if isinstance(node,tuple):
            if node[:1] == ('var',):
                require(re.fullmatch(r'\?[0-9]+',node[1]),'non-parser relation type')
                found[node] = None
            else:
                for x in node:
                    walk(x)
    walk(tree)
    return list(found)


def induction(s,original,expanded,equiv,surface,signature,rhs):
    """The full original triple and its bridge share one phantom type.

    The separately parsed surface assertions can have independent generated
    names. In the GoodB schema the group and error types remain distinct.
    """
    require(signature[s.HEAD] == HEAD_TYPE and signature[WORKER] == WORKER_TYPE,
            'wrong worker or committed relation type')
    a,b = parameters(signature[GOOD])
    require(signature[GOOD] == good_type(a,b),'wrong polymorphic GoodB')
    phantom, = parameters(original[0])
    require(all(parameters(t) == [phantom] for t in original),'different source error variables')
    exposed = formula(s,phantom,b,expand=False)
    require(tuple(original) == tuple(map(_alpha,exposed[1])),'different original induction')
    for i,t in enumerate(surface):
        params = parameters(t)
        require(len(params) == (2,0,1)[i],'wrong surface polymorphism')
        e = params[-1] if params else phantom
        g = params[0] if len(params)>1 else b
        require(t == _alpha(formula(s,e,g,expand=False)[3][i]),'different surface statement')
    require(not parameters(rhs[s.HEAD]),'unreflected type variable in committed primitive')
    require(expanded is not None and equiv == _alpha(exposed[2]),'different universally quantified equivalence')
    expected = formula(s,phantom,b,expand=True)
    require(tuple(expanded) == tuple(map(_alpha,expected[1])),'different registered induction')
    require(rhs[s.HEAD] == _alpha(expected[0]),
            'different closed least relation')


def registrations(prev,s,nested,old,new,plan,proofs,heads,surface):
    require(plan['committed_normalization'] is True and all(
            old['constants'].get(k) == new['constants'].get(k) == ty for k,ty in OPS.items()),
            'different inherited operation signatures or missing equivalence')
    require(s.PACKET not in old['types'] and s.PACKET not in new['types']
            and old['constants'][WORKER] == WORKER_TYPE and GOOD not in old['constants']
            and s.HEAD not in old['constants'],'changed predecessor')
    require(new['constant_rows'][121:] == old['constant_rows'] and new['type_rows'][3:] == old['type_rows']
            and new['terms']['DEFINITION'][115:] == old['terms']['DEFINITION']
            and all(new['terms'][k] == old['terms'][k] for k in ('AXIOM','REWRITE')),
            'changed inherited kernel state')
    require(list(proofs) == s.witnesses(plan) and list(surface) == s.SURFACE,'wrong witness sequence')
    constants = new['constants']
    rhs = _definitions(new['terms']['DEFINITION'][:115],constants)
    def proof(label):
        return _term(proofs[label],new['types'],constants,0)['alpha']
    def verify(label,expected):
        require(proof(label) == _alpha(expected),'changed datatype statement '+label)
    induction(s,list(map(proof,s.NAMES)),list(map(proof,s.EXPANDED)),proof(s.EQUIV),
              list(surface.values()),constants,rhs)
    fingerprint = prev.digest(json.dumps(rhs[s.HEAD],separators=(',',':')).encode())
    require(fingerprint == s.BODY_SHA,'wrong registered body')
    pending,links = {},{}
    for entry in plan['expected_type_bindings']:
        name = entry['name']
        _,added,bodies = prev.previous.math.simple(nested,name,entry,rhs,constants,verify,SCHEMAS)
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
        if head == GOOD:
            order.append(s.HEAD)
            defined.append(s.HEAD)
    require(not pending and list(s.TYPES.items()) == new['type_rows'][:3][::-1]
            and len(set(order)) == 121 and order[::-1] == [k for k,_ in new['constant_rows'][:121]]
            and len(set(defined)) == 115 and defined[::-1] == list(rhs),'changed registration order')
    bijections = sorted(prefix+n for n in s.TYPES for prefix in ('_mk_','_dest_'))
    require(set(order)-set(defined) == set(bijections) and len(set(links.values())) == 16,
            'bad bijections or constructor aliases')
    return dict(new_constants=121,new_definitions=115,new_types=s.TYPES,constructor_links=links,
                bijections=bijections,witnesses=list(proofs),full_port_complete=False,relations=[s.HEAD],
                registered_witnesses=s.EXPANDED,registered_body_sha256=fingerprint),rhs


def mathematical_review(prev,s,nested,old,new,plan,audit,checked,events):
    def term(raw,free=0):
        return _term(raw,new['types'],new['constants'],free)
    def take(*prefix,n):
        require(events,'missing observation')
        row = events.popleft()
        require(len(row) == len(prefix)+n and row[:-n] == list(prefix),'wrong theorem event')
        return row[-n:]
    require(plan['committed_normalization'] is True and checked['registered_body_sha256'] == s.BODY_SHA,
            'unregistered normalized relation')
    captured = take('COMMITTED_REGISTER',s.TRACE,n=3)
    binders,renamed,declarations,surface = {},[],{},{}
    for kind,name,key in (('COMMITTED_EXPORT','exports','expected_exact_exports'),
                          ('COMMITTED_DECLARATION','declarations','expected_exact_declaration_bindings')):
        binders[name] = []
        entries = []
        for entry in plan[key]:
            label = entry['name']
            opened = raw = mapping = None
            if entry.get('kind') == 'new_recursive_definition':
                opened, = take('COMMITTED_HEAD',label,entry['head'],n=1)
            if events and events[0][0] == 'COMMITTED_REPARSE':
                raw, = take('COMMITTED_REPARSE',label,n=1)
            left,right = (term(t) for t in take(kind,label,'0','0',n=2))
            require(left['alpha'] == right['alpha'],'different conclusion '+label)
            if raw is not None:
                mapping = prev.previous.math.reparse(term(raw)['alpha'],right['alpha'])
                renamed.append(dict(name=label,mapping=mapping,raw=raw))
            if opened is not None:
                head = entry['head']
                tree = term(opened,1)['alpha']
                if raw is not None:
                    tree = prev.previous.math.rename(tree,mapping)
                require(recursive_body(tree,head,new['constants'][head]) == right['alpha'],
                        'different recursive head '+head)
            if name == 'declarations':
                declarations[entry['head']] = right
            elif label in s.SURFACE:
                surface[label] = right['alpha']
            if left['hex'] != right['hex']:
                binders[name].append(label)
            entries.append(dict(name=label,quotation_sha256=entry['quotation_sha256'],
                                expected=_public_term(left),actual=_public_term(right)))
        require(len(entries) == checked[name] and prev.encoded(entries) == prev.encoded(audit[name]),
                'different recorded terms')
    label = s.NAMES[0]
    relation, = plan['expected_inductive_bindings']
    opened, = take('COMMITTED_HEAD',label,s.HEAD,n=1)
    raw, = take('COMMITTED_REPARSE',label,n=1)
    parsed,actual = (term(t) for t in take('COMMITTED_RULES',label,'0','0',n=2))
    mapping = prev.previous.math.reparse(term(raw)['alpha'],actual['alpha'])
    require(len(mapping) == 1 and parsed['alpha'] == actual['alpha'],'wrong source rule type mapping')
    renamed.append(dict(name=label,mapping=mapping,raw=raw))
    head = prev.previous.math.rename(term(opened,1)['alpha'],mapping)
    require(recursive_body(head,s.HEAD,HEAD_TYPE) == actual['alpha'],'different relation quotation')
    observed = dict(name=label,quotation_sha256=relation['quotation_sha256'],
                    expected=_public_term(parsed),actual=_public_term(actual))
    proofs = {key:take('COMMITTED_WITNESS',key,'0','0',n=1)[0] for key in s.witnesses(plan)}
    registered = s.EXPANDED
    require(not events and len(renamed) == checked['renamings'] and actual['hex'] == proofs[label]
            and captured == [proofs[k] for k in registered],'trailing records or different registered triple')
    bodies = {r['head']:r['kind'] for r in plan['expected_exact_declaration_bindings']}
    require(list(bodies) == list(declarations) and len(bodies) == 82
            and Counter(bodies.values()) == dict(new_definition=66,new_recursive_definition=16),
            'wrong declaration counts')
    delta,rhs = registrations(prev,s,nested,old,new,plan,proofs,bodies,surface)
    for head,actual in declarations.items():
        kind = bodies[head]
        if kind == 'new_definition':
            _direct_head(head,actual['alpha'],new['constants'][head])
        check_declaration(head,kind,actual['hex'],rhs[head],new)
    expected = dict(diagnostic_normalization=True,registered_body_sha256=s.BODY_SHA,
                    relation=observed,auxiliary_witnesses=proofs,
                    registrations=dict(delta,declaration_bodies=bodies),renamings=renamed,
                    witnesses={k:proofs[k] for k in plan['expected_type_witnesses']},
                    abbreviations=dict(snapshots=15,added=[s.PACKET],full_port_complete=False,
                        final_names=['nat_pin_set','source_promise_payload',s.PACKET,'string']))
    require(all(prev.encoded(audit[k]) == prev.encoded(v) for k,v in expected.items()),'different registration audit')
    return dict(bodies=Counter(bodies.values()),binder_changes=binders,alpha_renamed_exports=len(binders['exports']),
                alpha_renamed_declarations=len(binders['declarations']),
                generated_type_renamings=[r['name'] for r in renamed],checked_union_heads=list(prev.p.d.UNION),
                checked_history_heads=sorted(prev.p.d.PENDING_HEADS),checked_history_dependencies=prev.p.h.history.OWNERS,
                auxiliary_witness_sha256={k:prev.digest(bytes.fromhex(v)) for k,v in proofs.items()},
                registered_witnesses=registered,relation_sha256=prev.digest(prev.encoded(observed)),
                constructor_links=delta['constructor_links'],checked_types=delta['new_types'])
