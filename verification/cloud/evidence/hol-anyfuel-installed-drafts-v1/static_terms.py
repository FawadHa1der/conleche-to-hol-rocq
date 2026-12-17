"""Small, independent source-shape checker for the quoted HOL subset used in these drafts.
It has no theorem constructor, no OCaml evaluator, no solver, and no proof or acceptance authority."""
from pathlib import Path
import gzip,hashlib,json,re
HERE=Path(__file__).resolve().parent
def require(ok,msg):
    if not ok:raise ValueError(msg)
def sha(s):
    return hashlib.sha256(s if isinstance(s,bytes) else s.encode()).hexdigest()
def flatten(v):
    return [v] if v[0]!='/\\' else flatten(v[1])+flatten(v[2])
def unfold_fn(t):
    ret=[]
    while t[0]=='fun':ret.append(t[1]);t=t[2]
    return ret+[t]
def fun(*xs):
    return xs[0] if len(xs)==1 else ('fun',xs[0],fun(*xs[1:]))
def freeze(t):
    if t[0]=='var':return ('tvar',t[1])
    require(t[0]=='con',str(t))
    return (t[1],)+tuple(map(freeze,t[2]))
registry=gzip.decompress((HERE/'decoder-types.json.gz').read_bytes())
require(sha(registry)=='d35a4abfa8cfaa9f3f64513cf664793a8d17f4d185a830fbbcdeb19311e1883d','unrecognized published decoder projection')
type0=json.loads(registry)
names=type0['types']
schemes={k:freeze(v) for k,v in type0['constants'].items()}
B=('bool',)
N=('num',)
def additional():
    support=unfold_fn(schemes['source_lfpContainerSupportedState'])
    st,env,val,ls,_=support
    mode,pins,ds,base,_,_=unfold_fn(schemes['source_fueledRun'])
    fitted=unfold_fn(schemes['source_fittedGraphAt'])
    return {'source_containerHistoryState':fun(st,val,env,B),
       'source_containerAvailableHistoryState':fun(st,val,env,B),
       'source_containerHistoryInstalledState':fun(*support),
       'source_fittedGraphKit':fun(*fitted[:-2],B),
       'source_lfpPositiveIndexCoverage':fun(ls,B),
       'source_positiveIndexLevels':fun(fun(('kname',),N),N,N),
       'source_anyFuelPrefix':fun(ds,pins,base,B)}
schemes.update(additional())
schemes['0']=N
schemes['<=>']=fun(B,B,B)
# Tokenization is intentionally strict. Reject all constructs outside this local grammar.
tok=re.compile(r"\s*(<=>|==>|->|/\\|\w+'*|[()[\]+#:!?.=,\\])")
op={'==>':1,'<=>':2,'/\\':3,'=':4,',':5,'+':6}
def tokenize(text):
    tokens=[];text=text.strip();pos=0
    while pos<len(text):
        m=tok.match(text,pos)
        require(m,'unknown token '+text[pos:pos+50])
        tokens.append(m[1]);pos=m.end()
    return tokens+['$']
class Terms:
    def __init__(self,text):
        self.t=tokenize(text);self.i=0
    def peek(self):
        return self.t[self.i]
    def pop(self,expected=None):
        t=self.peek()
        require(expected is None or t==expected,'expected '+str(expected)+' at '+str(self.t[self.i:self.i+12]))
        self.i+=1
        return t
    def typ(self,priority=0):
        if self.peek()=='(':
            self.pop();r=self.typ();self.pop(')')
        else:
            x=self.pop()
            if names.get(x)==0:r=(x,)
            else:
                require(x in ['A','R'],'bad type '+x)
                r=('tvar',x)
        while names.get(self.peek())==1:r=(self.pop(),r)
        prec={'#':2,'->':1}
        while self.peek() in prec and prec[self.peek()]>=priority:
            k=self.pop()
            r=('prod' if k=='#' else 'fun',r,self.typ(prec[k]))
        return r
    def atom(self):
        t=self.pop()
        if t=='(':
            r=self.expr()
            self.pop(')')
        elif t=='[':
            r=('x','NIL') if self.peek()==']' else ('app',('app',('x','CONS'),self.expr()),('x','NIL'))
            self.pop(']')
        elif t in ('!','?','\\'):
            bind=[]
            while self.peek()!='.':
                x=self.pop(); ty=None
                if self.peek()==':': self.pop();ty=self.typ()
                bind.append((x,ty))
            self.pop('.');r=self.expr()
            for x,ty in reversed(bind):r=(t,x,ty,r)
        elif t=='let':
            x=self.pop()
            self.pop('=')
            a=self.expr()
            self.pop('in')
            r=('let',x,a,self.expr())
        else:
            require(re.fullmatch(r"\w+'*",t) and t!='in','missing atom '+t)
            r=('x',t)
        if self.peek()==':':
            self.pop()
            r=('ty',self.typ(),r)
        return r
    def expr(self,p=0):
        x=self.atom()
        while self.peek() not in ['$',']',')','in'] and self.peek() not in op:
            x=('app',x,self.atom())
        while self.peek() in op and op[self.peek()]>=p:
            k=self.pop()
            x=(k,x,self.expr(op[k]))
        return x
    def parse(self):
        r=self.expr()
        self.pop('$')
        return r
def parse(term):
    try:return Terms(term).parse()
    except Exception as exc:raise ValueError(f'quote {term[:120]} \n{exc}') from exc
class Infer:
    def __init__(self):
        self.n=0; self.sub={}; self.bindings=[]; self.free={};self.constants=set()
    def fresh(self):
        self.n+=1;return self.n
    def instance(self,t):
        d={}
        def aux(t):
            if t[0]=='tvar':return d.setdefault(t[1],self.fresh())
            return (t[0],)+tuple(map(aux,t[1:]))
        return aux(t)
    def norm(self,t):
        if isinstance(t,int):
            if t in self.sub:self.sub[t]=self.norm(self.sub[t])
            return self.sub.get(t,t)
        return (t[0],)+tuple(map(self.norm,t[1:]))
    def occurs(self,i,t):
        return t==i if isinstance(t,int) else any(self.occurs(i,v) for v in t[1:])
    def unify(self,a,b):
        a=self.norm(a);b=self.norm(b)
        if a==b:return
        if isinstance(a,int):
            require(not self.occurs(a,b),'occurs')
            self.sub[a]=b
        elif isinstance(b,int):self.unify(b,a)
        else:
            if (a[0],len(a))!=(b[0],len(b)):raise ValueError('type clash '+str(a)[:220]+' with '+str(b)[:220])
            for p,q in zip(a[1:],b[1:]):self.unify(p,q)
    def typeof(self,t,scope=None):
        if scope is None:scope={}
        kind=t[0]
        if kind=='x':
            x=t[1]
            if x in scope:return scope[x]
            if x in schemes:self.constants.add(x);return self.instance(schemes[x])
            return self.free.setdefault(x,self.fresh())
        if kind in ('!','?','\\','let'):
            _,x,ty,body=t
            require(x not in schemes,'constant at binding '+x)
            if kind=='let':ty=self.typeof(ty,scope)
            elif ty is None:ty=self.fresh()
            self.bindings.append((x,ty))
            value=self.typeof(body,{**scope,x:ty})
            if kind=='let':return value
            if kind=='\\':return fun(ty,value)
            self.unify(value,B);return B
        if kind=='ty':
            self.unify(t[1],self.typeof(t[2],scope))
            return t[1]
        if kind=='app':
            fn=self.typeof(t[1],scope);arg=self.typeof(t[2],scope)
            result=self.fresh()
            try:self.unify(fn,fun(arg,result))
            except ValueError as exc:raise ValueError('bad application '+str(t)[:220]+' '+str(exc)) from exc
            return result
        if kind in op:return self.typeof(('app',('app',('x',kind),t[1]),t[2]),scope)
        raise ValueError(kind)
    def check(self,term,proposition=True):
        v=self.typeof(term)
        if proposition:
            self.unify(v,B)
            require(not self.free,'unbound names '+str(sorted(self.free)))
            for name,ty in self.bindings:require(not re.search(r'\b\d+\b',str(self.norm(ty))),'unresolved type '+name)
        return self.norm(v)
def strip(t,k):
    xs=[]
    while t[0]==k:xs.append(t[1]);t=t[3]
    return xs,t
def expand(t,sub=None):
    if sub is None:sub={}
    k=t[0]
    if k=='x':return sub.get(t[1],t)
    if k=='ty':return expand(t[2],sub)
    if k=='let':return expand(t[3],{**sub,t[1]:expand(t[2],sub)})
    if k in ('!','?','\\'):
        return (k,t[1],None,expand(t[3],{a:b for a,b in sub.items() if a!=t[1]}))
    return k,expand(t[1],sub),expand(t[2],sub)
def name(t):
    while t[0]=='app':t=t[1]
    return t[1] if t[0]=='x' else t[0]
if __name__=='__main__':
    for f in sorted(HERE.glob('*.ml')):
        for n,q in re.findall(r'let (\w+) = prove\s*\(\s*\x60([^\x60]+)',f.read_text()):
            infer=Infer()
            t=parse(q);infer.check(t)
            print(n,len(infer.bindings),len(infer.constants))
