#!/usr/bin/env python3
"""Independently check the archived row-1393 signature experiment.

Run from the checkout root using python3 -B and the path to this script.
No file extraction, proof invocation or dynamic loading is needed. A pass
covers only the archived experiment with ten abstract types and seven
uninterpreted constants. No implementation equation is inferred.
"""
from collections import deque
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile

sys.dont_write_bytecode = True
sys.setrecursionlimit(10000)
CLOUD = Path('verification/cloud').resolve(strict=True)
NAME = 'hol-rows-1393-focus-v1'
ROOT = CLOUD/'evidence'/NAME
NATIVE = Path('/workspace/.proof-native')/NAME
ORIGIN = Path('/workspace/conleche-to-hol-rocq')
ARCHIVE = 'fdf521bb67648b7e6b98e3c29c90b955e95c2f0ac35f2e854bb77c358c99d5db'
TRIAL = 'e4a9c48bfd86decf6daa9f2122462ee207f321f2266db94a7a63cfa9cdb4903d'
SOURCE = 'e580d9fa45e404301975b17d864716630eae174f74a88f237f06d8ff57108713'
DRIVER_EXIT = 'f986907d675c409c6886fc806b448d849d8877c13d31e0010d2cad49c30e34d3'
TERMINAL = '529e45c2733213514baede185fa44dbe96fb6f29fdc7eb4c5850ebdae9a2b24e'
BODY = 'a7209244da787decf9e41cf6bc56ba9fcc724173e065818ee512c954451f2d8f'
RUNTIME = 'e0f4fd13450aa79d02bd1136a13ce98aefc95c5ebea0612404424ceb21d9c073'
RUNNER = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'


def digest(data):
    return sha256(data).hexdigest()


def encoded(x):
    return json.dumps(x,sort_keys=True,separators=(',',':')).encode()


def read(path,pin):
    data = path.read_bytes()
    if path.resolve(strict=True) != path or digest(data) != pin:
        raise ValueError('changed or redirected evidence '+str(path))
    return data


read(CLOUD/'hol_stage2_linux_audit_v1.py','05c869ef5b57381623cf9fcb722cfd121fe6a2b6364fffb14d46ece2f883efad')
read(CLOUD/'hol_stage2_inductives.py','bb7b5f48d7cbef80825923980f694878a33ba2fa2897a5e8c49eba7f4f0f5fe0')
sys.path.insert(0,str(CLOUD))
from hol_stage2_inductives import _all, _app, _bind, _eq, _fun, _implies, _join, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, Decoder, _alpha, _term, require, validate_full_state

HEAD = 'source_actualCachedCommitted'
NAMES = ['source_actual_cached_committed_'+n for n in ('rules','induct','cases')]
EXPANDED = [n.replace('_committed_','_committed_closed_') for n in NAMES]
EQUIV = 'source_actual_cached_committed_equiv'
CHANGED = ['SOURCE_ACTUAL_CACHED_COMMITTED_ZERO','SOURCE_ACTUAL_CACHED_COMMITTED_SUCCESSOR']
EXPR,DECL,MODE,PENDING,ERROR = map(_type,('kexpr','kdeclaration','source_mode','source_split_pending','source_error'))


def prod(*args):
    return _nested('prod',*args)


def many(t):
    return _type('list',t)


def option(t):
    return _type('option',t)


NUM,KNAME,ENV = map(_type,('num','kname','source_indexed_env'))
PIN = prod(EXPR,many(EXPR),many(prod(KNAME,EXPR)))
PINS = many(prod(many(NUM),*([PIN]*8)))
INDEXED = prod(NUM,ENV,many(PENDING))
DECLS = many(DECL)
CS = many(_type('constant_info'))
TABLES = many(_type('source_proj_table'))
GROUP = option(_type('source_split_group'))
SLOT = prod(CS,TABLES)
SLOTS = many(SLOT)
BASE_MAP = _fun(KNAME,option(prod(NUM,NUM,NUM)))
CONFIG = [NUM,MODE,_fun(EXPR,BOOL),_fun(EXPR,NUM,NUM),PINS]
ARGUMENTS = [DECLS,BASE_MAP,SLOTS,many(NUM)]
DOMAIN = CONFIG+ARGUMENTS+[NUM,NUM,INDEXED,INDEXED]
HEAD_TYPE = _fun(*DOMAIN,BOOL)
WORKER = 'source_actualCachedWorkerInstall'
GOOD = 'source_actualCachedGoodB'
SUCCESS = prod(CS,TABLES,GROUP)
RESULT = _type('sum',ERROR,SUCCESS)
WORKER_TYPE = _fun(*CONFIG,ENV,DECL,RESULT)


def good_type(err,group):
    return _fun(*ARGUMENTS,NUM,_type('sum',err,prod(CS,TABLES,group)),BOOL)


def formula(phantom,polymorphic,*,expand):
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
    actual,candidate = ('c',HEAD,HEAD_TYPE),var('candidate',HEAD_TYPE)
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


def induction(original,expanded,equiv,surface,signature,rhs):
    """The full original triple and its bridge share one phantom type.

    The separately parsed surface assertions can have independent generated
    names. In the GoodB schema the group and error types remain distinct.
    """
    require(signature[HEAD] == HEAD_TYPE and signature[WORKER] == WORKER_TYPE,
            'wrong worker or committed relation type')
    a,b = parameters(signature[GOOD])
    require(signature[GOOD] == good_type(a,b),'wrong polymorphic GoodB')
    phantom, = parameters(original[0])
    require(all(parameters(t) == [phantom] for t in original),'different source error variables')
    exposed = formula(phantom,b,expand=False)
    require(tuple(original) == tuple(map(_alpha,exposed[1])),'different original induction')
    for i,t in enumerate(surface):
        params = parameters(t)
        require(len(params) == (2,0,1)[i],'wrong surface polymorphism')
        e = params[-1] if params else phantom
        g = params[0] if len(params)>1 else b
        require(t == _alpha(formula(e,g,expand=False)[3][i]),'different surface statement')
    require(not parameters(rhs[HEAD]),'unreflected type variable in committed primitive')
    if expanded is None:
        expected = exposed
    else:
        require(equiv == _alpha(exposed[2]),'different universally quantified equivalence')
        expected = formula(phantom,b,expand=True)
        require(tuple(expanded) == tuple(map(_alpha,expected[1])),'different registered induction')
    require(rhs[HEAD] == _alpha(expected[0]),
            'different closed least relation')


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


ABSTRACT = ('kexpr','kname','source_mode','source_error','kdeclaration','source_split_pending',
            'source_indexed_env','constant_info','source_proj_table','source_split_group')
OPS = {
    'source_andPinOk':_fun(DECL,BOOL),
    'source_frozenCommitOK':_fun(BASE_MAP,SLOTS,NUM,CS,TABLES,BOOL),
    'source_indexedVisible':_fun(ENV,NUM),
    WORKER:WORKER_TYPE,
    'source_indexedWorkerView':_fun(BASE_MAP,SLOTS,NUM,ENV),
    'source_indexedDelta':_fun(ENV,CS,TABLES,ENV),
    'source_indexedPushPending':_fun(many(PENDING),NUM,NUM,GROUP,many(PENDING)),
}
PHANTOM = 'new_definition: Type variables not reflected in constant'


def crosscheck(data):
    lines = data.decode().splitlines()
    require(data.endswith(b'\n') and b'\x00' not in data and b'\r' not in data and not any(
            k in data for k in (b'Exception:',b'Fatal error:',b'Error in included file',
                                b'COMMITTED_BEGIN',b'COMMITTED_REGISTER',b'COMMITTED_COMPLETE')),
            'incomplete or failed signature diagnostic')
    events = deque(x[7:].split('\t') for x in lines if x.startswith('FC1393_'))
    def take(*parts,fields=0):
        require(events,'missing event '+parts[0])
        row = events.popleft()
        require(row[:len(parts)] == list(parts) and len(row) == len(parts)+fields,'wrong event '+str(parts))
        return row[len(parts):]
    def state(label):
        take('BEGIN',label)
        tables = dict(TERM=[],TYPE=[],CONSTANT=[])
        for name in tables:
            while events and events[0][0] == name:
                tables[name].append(events.popleft()[1:])
        take('END',label)
        return validate_full_state(tables)
    def read(name):
        raw, = take('WITNESS',name,'0','0',fields=1)
        return raw

    take('MODE','SIGNATURE_ONLY','0','0','0')
    old = state('BEFORE')
    good = read('SOURCE_ACTUAL_CACHED_GOOD_B')
    reparsed, = take('GOOD_QUOTE',fields=1)
    success = read('SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS')
    opened, = take('OPEN',fields=1)
    take('REJECTED',PHANTOM)
    take('UNCHANGED')
    registered = [read('registered_'+name) for name in ('rules','induct','cases')]
    original = [read(name) for name in NAMES]
    expanded = [read(name) for name in EXPANDED]
    equiv = read(EQUIV)
    zero,step = [read(name) for name in CHANGED]
    new = state('AFTER')
    take('DONE','NO_CREDIT')
    require(not events and registered == expanded,'wrong registry correspondence')
    require(new['type_rows'] == [(key,0) for key in ABSTRACT][::-1] + old['type_rows'],
            'wrong signature types')
    operations = [*OPS.items(),(GOOD,new['constants'][GOOD]),(HEAD,HEAD_TYPE)]
    require(new['constant_rows'] == operations[::-1]+old['constant_rows'],'wrong operations')
    require(new['terms']['DEFINITION'][2:] == old['terms']['DEFINITION']
            and all(old['terms'][k] == new['terms'][k] for k in ('AXIOM','REWRITE')),
            'wrong primitive inheritance')
    rhs = {}
    for row in new['terms']['DEFINITION'][:2]:
        tree = row['alpha']
        require(row['free_variables'] == 0 and tree[0] == tree[1][0] == 'a'
                and tree[1][1][:2] == ('c','=') and tree[1][2][0] == 'c','bad primitive equation')
        _,key,ty = tree[1][2]
        require(new['constants'][key] == ty,'specialized primitive equation')
        rhs[key] = tree[2]
    require(list(rhs) == [HEAD,GOOD],'wrong primitive order')
    def tree(t,n=0):
        return _term(t,new['types'],new['constants'],n)['alpha']
    induction(list(map(tree,original)),list(map(tree,expanded)),tree(equiv),
                list(map(tree,[success,zero,step])),new['constants'],rhs)
    def closed(node):
        if not isinstance(node,tuple):
            return node
        if node[:1] == ('free',):
            require(node == ('free',HEAD,HEAD_TYPE),'wrong open relation variable')
            return 'c',HEAD,HEAD_TYPE
        require(node[:2] != ('c',HEAD),'pre-existing committed relation')
        return tuple(map(closed,node))
    rename = reparse(closed(tree(opened,1)),tree(original[0]))
    require(len(rename) == 1,'different command phantom count')
    mapping = reparse(tree(reparsed),tree(good))
    require(len(mapping) == 2,'different GoodB type count')
    parser = Decoder(bytes.fromhex(good),new['types'],new['constants'])
    _,_,statement = parser.term()
    parser.finish()
    variables = []
    while statement[:1] == ('a',) and statement[1][:2] == ('c','!'):
        variables.append(statement[2][1])
        statement = statement[2][2]
    require(statement[0] == statement[1][0] == 'a' and statement[1][1][:2] == ('c','='),
            'malformed GoodB equation')
    head,args = statement[1][2],[]
    while head[0] == 'a':
        args.append(head[2])
        head = head[1]
    args.reverse()
    require(head == ('c',GOOD,new['constants'][GOOD]),'wrong full GoodB type')
    require(len(variables) == len(args) == 6 and len(set(args)) == 6 and set(args) == set(variables),
            'different GoodB parameters')
    require(rhs[GOOD] == _alpha(_bind(None,args,statement[2])),'different GoodB primitive')
    require(digest(encoded(rhs[HEAD])) == BODY,'different normalized primitive')
    return dict(runtime_log_sha256=sha256(data).hexdigest(),uninterpreted_signature=True,
                goodB_generalized=[x[1] for x in variables],goodB_arguments=[x[1] for x in args],
                original_rejection=PHANTOM,checked_bridge=True,checked_registered_triple=True,
                checked_original_triple=True,accepted_units=0,registry_credit=0,
                full_port_complete=False,proof_acceptance=False,diagnostic_only=True,
                normalized_body_sha256=sha256(json.dumps(rhs[HEAD],separators=(',',':')).encode()).hexdigest())


def archive():
    data = read(ROOT/'build.tar.zst',ARCHIVE)
    stream = subprocess.run(['/usr/bin/zstd','-dc'],input=data,stdout=subprocess.PIPE,check=True)
    out = {}
    with tarfile.open(fileobj=BytesIO(stream.stdout)) as tar:
        for item in tar:
            path = Path(item.name)
            require(path.parts[0] == NAME and '..' not in path.parts and (item.isdir() or item.isfile()),'unexpected archive entry')
            if item.isfile():
                key = str(path.relative_to(NAME))
                require(key not in out,'duplicate entry')
                out[key] = tar.extractfile(item).read()
    return out


def launch(files):
    end = json.loads(read(ROOT/'driver-exit.json',DRIVER_EXIT))
    start = json.loads(read(ROOT/'driver-start.json',end['launch_sha256']))
    launched = json.loads(read(ROOT/'launch-tool-return.json',end['launch_tool_sha256']))
    terminal = json.loads(read(ROOT/'terminal-tool-return.json',TERMINAL))
    read(ROOT/'driver.log',end['log_sha256'])
    read(ROOT/'focus_committed.py',start['driver_sha256'])
    read(ROOT/'monitor.py',start['monitor_sha256'])
    require(launched['result']['session_id'] == terminal['arguments']['session_id']
            and terminal['result']['exit_code'] == 0 and end['exit_code'] == end['wait_status'] == 0
            and end['signal'] is None and end['kind'] == 'linux-driver-waitpid'
            and all(start[k] == end[k] for k in ('driver_pid','monitor_pid'))
            and start['argv'][1:] == ['-B','-u','verification/cloud/evidence/'+NAME+'/focus_committed.py',
                                      '--build',str(NATIVE),'--execute']
            and start['cwd'] == str(ORIGIN) and end['result_sha256'] == digest(files['diagnostic.json'])
            and all(record['proof_acceptance'] is record['full_port_complete'] is False for record in (start,end)),
            'unverified process exit')
    return start['driver_pid']


def receipts(files,pid,commands):
    outputs = {}
    prior = None
    attempts = set()
    for row,label in zip(commands,('compile','run'),strict=True):
        attempt = Path(row['attempt'])
        require(attempt.parent == NATIVE/'evidence' and row['label'] == label
                and attempt not in attempts,'wrong command order or root')
        attempts.add(attempt)
        prefix = str(attempt.relative_to(NATIVE))+'/'
        raw = files[prefix+'receipt.json']
        require(digest(raw) == row['receipt_sha256'],'different command receipt')
        receipt = json.loads(raw)
        require(set(receipt['evidence_files']) == {'request.json','samples.jsonl','admission.json',
                                                  'final-memory.json','command.log'}
                and all(digest(files[prefix+k]) == v for k,v in receipt['evidence_files'].items()),
                'changed command evidence')
        request = json.loads(files[prefix+'request.json'])
        require(request['exit_code'] is None and request['status'] == 'not_started'
                and all(receipt[k] == v for k,v in request.items() if k not in ('exit_code','status')),
                'different command request')
        require(receipt['leader']['ppid'] == pid and receipt['runner_sha256'] == RUNNER
                and receipt['proof_acceptance'] is receipt['full_port_complete'] is False
                and receipt['status'] == 'command_passed_not_proof_accepted'
                and receipt['exit_code'] == 0 and receipt['failure'] is None
                and receipt['cwd'] == str(NATIVE)
                and all(receipt[k] == row[k] for k in ('command','outputs','status','runner_sha256','cwd','executable')),
                'unexpected receipt')
        policy = receipt['policy']
        gib = 1 << 30
        require(policy['timeout_seconds'] == 120 and policy['sampling_seconds'] == 0.1
                and policy['rss_cap_bytes'] == gib and policy['reserve_bytes'] == 7*gib
                and receipt['sampled_peak_group_rss_bytes'] <= gib and receipt['minimum_headroom_bytes'] >= 7*gib
                and json.loads(files[prefix+'admission.json'])['effective_headroom_bytes'] >= 8*gib,
                'different resource admission')
        inputs = receipt['inputs']
        require(row['inputs_sha256'] == digest(encoded(inputs)) and
                inputs[str(NATIVE/'diagnose.ml')] == TRIAL and
                inputs[str(ORIGIN/'hol-light/source_actual_cached_committed_trace.ml')] == SOURCE,
                'different source chain')
        for path,pin in inputs.items():
            if str(path).startswith(str(ORIGIN)+'/'):
                read(CLOUD.parents[1]/Path(path).relative_to(ORIGIN),pin)
        if label == 'compile':
            require(receipt['command'][-3:] == ['diagnose.ml','-o','diagnose.byte']
                    and Path(receipt['command'][12]).name == 'ocamlc','wrong compilation')
            prior = inputs
            outputs = {str(NATIVE/name):digest(files[name]) for name in ('diagnose.byte','diagnose.cmi','diagnose.cmo')}
            require(not prior.keys() & outputs.keys() and outputs == receipt['outputs'],'wrong compiler outputs')
        else:
            require(inputs == {**prior,**outputs} and not receipt['outputs']
                    and Path(receipt['command'][-3]).name == 'ocamlrun'
                    and receipt['command'][-2:] == ['-b',str(NATIVE/'diagnose.byte')],'different runtime inputs')
            log = files[prefix+'command.log']
    require(len(files) == 18 and digest(log) == RUNTIME,'unexpected evidence inventory')
    return log


def review():
    files = archive()
    pid = launch(files)
    result = json.loads(files['diagnostic.json'])
    trial = json.loads(files['trial.json'])
    original = read(CLOUD.parents[1]/'hol-light/source_actual_cached_committed_trace.ml',SOURCE)
    code = files['diagnose.ml']
    quote = lambda data:re.findall(rb'\x60([^\x60]*)\x60',data)
    require(digest(code) == result['source_sha256'] == trial['source_sha256'] == TRIAL
            and trial['original_sha256'] == SOURCE and trial['expected_rejection'] == result['raw_rejection'] == PHANTOM
            and trial['abstract_types'] == list(ABSTRACT) and trial['operations'] == list(OPS)
            and quote(code) == [quote(original)[i] for i in (0,1,3,3,4,5)]
            and all(x['full_port_complete'] is x['proof_acceptance'] is False and
                    x['diagnostic_only'] is x['uninterpreted_signature'] is True and
                    x['registry_credit'] == x['accepted_units'] == 0 for x in (trial,result)),
            'different source quotations, controls or scope')
    output = crosscheck(receipts(files,pid,result['commands']))
    return dict(output,archive_sha256=ARCHIVE,compiled_source_sha256=TRIAL,original_source_sha256=SOURCE,
                checked_command_receipts=2,extra_axioms=0,untrusted_predecessor_equations=0,
                isolated_types=len(ABSTRACT),uninterpreted_operations=len(OPS))


if __name__ == '__main__':
    print(json.dumps(review(),indent=2,sort_keys=True))
