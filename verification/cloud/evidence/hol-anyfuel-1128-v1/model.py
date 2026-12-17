"""Recompute all four typed quotations against the test fixture and runner pins."""
from static_terms import *
from test_hol_knot_next_types import encode
from hol_stage2_linux_audit_v1 import _term, _alpha
from hol_knot_anyfuel import ALPHA

class Make(Infer):
    def kernel(self,t,s=None):
        if s is None:s={}
        kind=t[0]
        if kind=='x':
            if t[1]=='0':return self.kernel(('app',('x','NUMERAL'),('x','_0')),s)
            if t[1] in s:return s[t[1]]
            typ=self.instance(schemes[t[1]])
            return ('c',t[1],typ),typ
        if kind=='let':
            return self.kernel(('app',('app',('x','LET'),('\\',t[1],None,('app',('x','LET_END'),t[3]))),t[2]),s)
        if kind in op:
            return self.kernel(('app',('app',('x','=' if kind=='<=>' else kind),t[1]),t[2]),s)
        if kind in ('!','?'):
            return self.kernel(('app',('x',kind),('\\',t[1],t[2],t[3])),s)
        if kind=='\\':
            x=t[1];ty=t[2] or self.fresh()
            v=('v',x,ty)
            expr,res=self.kernel(t[3],{**s,x:(v,ty)})
            return ('l',v,expr),fun(ty,res)
        if kind=='ty':
            expr,res=self.kernel(t[2],s); self.unify(res,t[1]);return expr,t[1]
        if kind=='app':
            x,fty=self.kernel(t[1],s);a,ty=self.kernel(t[2],s)
            r=self.fresh();self.unify(fty,fun(ty,r))
            return ('a',x,a),r
        raise ValueError(kind)
    def build(self,t):
        expr,res=self.kernel(t)
        self.unify(res,B)
        def close(n):
            if n[0] in ('a','l'):return n[0],close(n[1]),close(n[2])
            return (n[0],n[1],convert(self.norm(n[2])))
        return close(expr)
def convert(t):
    if t[0]=='tvar':return ('var',t[1])
    return ('con',t[0],tuple(map(convert,t[1:])))
def digest(a):return sha(json.dumps(a,separators=(',',':')))
def data():
    out={}
    for name in ['source_fitted_graph_kit_clauses','source_anyfuel_installed_row','source_anyfuel_fitted_graph_realized']:
        path=HERE.parents[3]/'hol-light'/(name+'.ml')
        for k,q in re.findall(r'let (\w+) = prove\s*\(\s*\x60([^\x60]+)',path.read_text()):
            t=parse(q); Infer().check(t)
            tree=Make().build(t);raw=encode(tree).encode().hex()
            alpha=_alpha(tree)
            require(alpha==_term(raw,names,{k:convert(v) for k,v in schemes.items()},0)['alpha'], 'round trip')
            require(k not in out and k in ALPHA and digest(alpha)==ALPHA[k], 'different proposition')
            print(k,digest(alpha),sha(q),len(raw))
            out[k]=raw
    return json.dumps(out,sort_keys=True,indent=2).encode()+b'\n'
if __name__=='__main__':
    raw=data()
    contents=gzip.decompress((HERE.parents[1]/'test_hol_anyfuel_terms.json.gz').read_bytes())
    require(sha(contents)=='cf7dc888c7e9f636c304ca69aa09b5a903446f6ad7f86494408859356957db3a','fixture hash')
    require(json.loads(raw)==json.loads(contents)['expected'] and
            set(json.loads(raw))==set(ALPHA) and len(ALPHA)==4, 'fixture or roster')
    print('Typed quotation bytes',len(raw),'SHA256',sha(raw))
    print('Source checks only. proof_acceptance=false full_port_complete=false')
