from pathlib import Path
import re, json, hashlib

R=Path(__file__).resolve().parents[3]
H=R/'port/hol-light'
def quote(file,th):
    s=(H/file).read_text()
    m=re.search(r'let '+th+r' = (?:prove|new_definition)\s*(?:\(\s*)?`(.*?)`',s,re.S)
    assert m,(file,th)
    return m[1]

# A deliberately small source-expression parser. It only audits the exact
# quotation grammar used below; it does not infer HOL types or execute tactics.
class Parser:
    prec={',':1,'==>':2,'<=>':3,'\\/':4,'/\\':5,'=':6,'<':6,'<=':6,'+':7,'-':7}
    def __init__(self,s):
        self.ts=re.findall(r'==>|<=>|/\\|\\/|<=|->|[A-Za-z_][A-Za-z0-9_\']*|[0-9]+|[^\s]',s)
        self.i=0
    def take(self,t=None):
        x=self.ts[self.i];self.i+=1
        assert t is None or x==t,(t,x,self.ts[max(0,self.i-6):self.i+6])
        return x
    def peek(self):return self.ts[self.i] if self.i<len(self.ts) else None
    def atom_start(self,t):
        return t is not None and (re.fullmatch(r'[A-Za-z_][A-Za-z0-9_\']*|[0-9]+',t) or t in ['(','[','!','?','\\','~']) and t!='in'
    def expr(self,p=0):
        t=self.take()
        if t in ('!','?','\\'):
            vs=[]
            while self.peek()!='.':vs.append(self.take())
            self.take('.')
            a=(t,tuple(vs),self.expr())
        elif t=='let':
            v=self.take();self.take('=');value=self.expr();self.take('in')
            a=subst(self.expr(),{v:value})
        elif t=='(':
            a=self.expr();self.take(')')
        elif t=='[':
            xs=[]
            if self.peek()!=']':
                xs.append(self.expr())
                while self.peek()==';':self.take(';');xs.append(self.expr())
            self.take(']');a=('list',tuple(xs))
        elif t=='~':a=('~',self.expr(8))
        else:a=('id',t)
        while self.peek() is not None:
            t=self.peek()
            if t==':':
                self.take(':');d=0
                while self.peek() is not None:
                    x=self.peek()
                    if x==')' and d==0:break
                    x=self.take()
                    if x=='(':d+=1
                    if x==')':d-=1
                continue
            if t in self.prec and self.prec[t]>=p:
                self.take();a=(t,a,self.expr(self.prec[t]+(0 if t in ('==>','<=>','/\\','\\/',',') else 1)))
            elif self.atom_start(t) and 9>=p:
                a=('app',a,self.expr(10))
            else:break
        return a
def parse(s):
    p=Parser(s);a=p.expr();assert p.i==len(p.ts),p.ts[p.i:];return a
def subst(a,m):
    if a[0]=='id':return m.get(a[1],a)
    if a[0] in ('!','?','\\'):return (a[0],a[1],subst(a[2],{k:v for k,v in m.items() if k not in a[1]}))
    if a[0]=='list':return ('list',tuple(subst(x,m) for x in a[1]))
    return (a[0],*(subst(x,m) for x in a[1:]))
def canon(a,vs=()):
    if a[0]=='id':return ('bound',vs[::-1].index(a[1])) if a[1] in vs else a
    if a[0] in ('!','?','\\'):
        b=canon(a[2],vs+a[1])
        for _ in a[1][::-1]:b=(a[0],b)
        return b
    if a[0]=='list':return ('list',tuple(canon(x,vs) for x in a[1]))
    return (a[0],*(canon(x,vs) for x in a[1:]))
def strip(a,kind):assert a[0]==kind,a[0];return list(a[1]),a[2]
def conjuncts(a):return conjuncts(a[1])+conjuncts(a[2]) if a[0]=='/\\' else [a]
def refl(a):return a[0] in ('=','<=>') and canon(a[1])==canon(a[2])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()


parser_cases=[
 ('application_parentheses', 'f (g x)', 'f g x', False),
 ('redundant_parentheses', '(f (g x))', 'f(g x)', True),
 ('lambda_alpha', r'\x. f x', r'\y. f y', True),
 ('forall_alpha', '!x. P x ==> Q x', '!y. P y ==> Q y', True),
 ('free_variable_distinct', r'\x. f x', r'\x. g x', False),
 ('binder_capture_distinct', r'\x. f y', r'\y. f y', False),
 ('let_dependency', 'let x=f a in let y=g x in P y', 'P(g(f a))', True),
 ('let_shadow', r'let x=f a in (\x. P x)', r'\z. P z', True),
 ('typed_variable', 'LENGTH(xs:V list)', 'LENGTH xs', True),
 ('list_order', '[a;b]', '[b;a]', False),
 ('tuple_grouping', '(a,b),c', 'a,(b,c)', False),
 ('connective_direction', 'P ==> Q', 'Q ==> P', False)]
for label,left,right,equal in parser_cases:
 assert (canon(parse(left))==canon(parse(right)))==equal,label

PINS={'port/hol-light/source_anyfuel_container_history_actual_graph_kit.ml': '189f502eb3d9873fb07ba6a1fc7ef94b985d6d0f7b5fae1e7abace519028ecf5', 'port/hol-light/source_anyfuel_container_history_actual_graph_kit_direct.ml': '2690e7e118794287a994b721069b8cdb688f03b849263ea52b37b381ea0e78e8', 'port/hol-light/source_anyfuel_fitted_actual_pass_graph_induction.ml': '50969508815532d3ffe1d2c42f4cffca59bd912dec5d12358def164d38de1a3a', 'port/hol-light/source_anyfuel_container_history_graph_laws.ml': '59f8cdd5c35b50e4df0e1edcef7e750547ff1bf4591206b3c2f8b08f86666d87', 'port/hol-light/source_fitted_graph_kit_clauses.ml': '379ee0fe4be5927bdd04a33f6e9c92114fc5f7a1b0b42d7fc71281604ac81dc6', 'port/hol-light/source_anyfuel_projection_available_checked_witness.ml': 'eae286664cd7bf7ba8c0a4cc34e939244b3d9db46c5c04146649c482cdcc02eb', 'port/hol-light/source_anyfuel_projection_available_entry_checked.ml': '78447de44ed0c0b20858b1cb0ac3452cad4648a52fa43c5989a2b4d37766971a', 'port/hol-light/source_anyfuel_projection_available_table_types_direct.ml': '286a0ccc1de8c8cd2f756fd9c5dc43c347c42f3582b60237b60eed7e10622c52', 'port/hol-light/source_anyfuel_projection_available_entry.ml': 'f53ec8e04b6f0c1968b04a9a85aedfaa79034571de9fa69e12c28d237d7621b4', 'port/hol-light/source_anyfuel_projection_available_table_types.ml': '5ca2327ca62d18c2de94826f2f197d9f104684c381ce9c47a21be4bd2e5b7ff6', 'port/hol-light/source_projection_checked_parts.ml': '9186d28a2b534e5ff21738f750ac5eec10bc011de6cf0e2818481040d19f3fda', 'port/hol-light/source_projection_native_static.ml': 'ec4c836f1f67017ff54b362a30349de4b037f0305514b62fcad800c09a0c4c20', 'port/hol-light/source_projection_native_witness.ml': '801c1158b9eeb4462712ce09814bf447b2bcb7e09567b9d3436f6dff602e8c4a', 'port/hol-light/source_projection_checked_body.ml': '884f2cc12918239879696ad7a19db326cdaa8dd325cf9fe4ce882b5aee1d6046', 'port/hol-light/source_container_history_services.ml': '2a4e50b96d16c8d475c439f8a687f0d36d779c74fc554574e54b554c528a3257', 'port/hol-light/source_table_type_laws.ml': '3c5c250711545d97c6b6b8cf12e155c47b680c958366c8bce56fab0b49821494', 'port/hol-light/source_projection_available_table_types_direct.ml': 'cb89d58152308871cf304db9c2a3457706c402fa64d47d7e0a6c77aafe4f6501', 'port/hol-light/source_projection_accepted_table_entries_exact.ml': 'b3d1824d49c811367890acb7dda939ef3c5564e2336b9d352f9fe312e304e65e'}
for rel,want in PINS.items():
 assert sha(R/rel)==want,(rel,"source changed")
files={
 'original':('source_anyfuel_container_history_actual_graph_kit.ml','SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_GRAPH_KIT'),
 'direct':('source_anyfuel_container_history_actual_graph_kit_direct.ml','SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_GRAPH_KIT_DIRECT'),
 'fifth':('source_anyfuel_fitted_actual_pass_graph_induction.ml','SOURCE_ANYFUEL_ACTUAL_PASS_GRAPH_INDUCTION'),
 'four':('source_anyfuel_container_history_graph_laws.ml','SOURCE_ANYFUEL_CONTAINER_HISTORY_GRAPH_RECURSOR_LAWS'),
 'clauses':('source_fitted_graph_kit_clauses.ml','SOURCE_FITTED_GRAPH_KIT_CLAUSES')}
quotes={k:quote(*v) for k,v in files.items()}
assert quotes['original']==quotes['direct']
terms={k:parse(v) for k,v in quotes.items()}
outer,contract=strip(terms['direct'],'!');assert contract[0]=='==>'
antecedents=conjuncts(contract[1]);witnesses,result=strip(contract[2],'?');outputs=conjuncts(result)
pv,pf=strip(outputs[-1],'!');assert pv==['phi','baseRho','prefix'] and pf[0]=='==>'
local=antecedents+outputs[:-1]+conjuncts(pf[1])
fv,fifth=strip(terms['fifth'],'!');assert outer==fv and canon(fifth[1])==canon(contract[1])
fw,fr=strip(fifth[2],'?');assert witnesses==fw
fo=conjuncts(fr);assert [canon(x) for x in fo[:-1]]==[canon(x) for x in outputs[:-1]]
_,fi=strip(fo[-1],'!');assert fi[0]=='==>' and canon(fi[1]) in [canon(x) for x in local]
local.append(fi[2])

s=(H/files['direct'][0]).read_text()
start=s.index('MP_TAC(source_anyfuel_actual_graph_kit_direct_spec SOURCE_ANYFUEL_CONTAINER_HISTORY_GRAPH_RECURSOR_LAWS')
end=s.index(']) THEN',start)
bindings={k:parse(v) for k,v in re.findall(r'"([A-Za-z]+)",`([^`]+)`',s[start:end])}
fourvars,four=strip(terms['four'],'!')
assert set(bindings)<=set(fourvars)
four=subst(four,bindings)
assert four[0]=='==>'
ctx={canon(x):i for i,x in enumerate(local)}
rows=[]
for i,a in enumerate(conjuncts(four[1])):
    assert canon(a) in ctx or refl(a),(i,a)
    rows.append({'premise_index':i,'context_index':ctx.get(canon(a)),'reflexive':refl(a)})
local.extend(conjuncts(four[2]))

cv,ce=strip(terms['clauses'],'!');assert ce[0]=='<=>'
# Recover the fitted-kit arguments from the actual conclusion, rather than
# assuming the provider mapping independently of the preserved statement.
args=[];head=pf[2]
while head[0]=='app':args.insert(0,head[2]);head=head[1]
assert head==('id','source_fittedGraphKit') and len(args)==len(cv)
ce=subst(ce,dict(zip(cv,args)));assert canon(ce[1])==canon(pf[2])
ctx={canon(x):i for i,x in enumerate(local)}
clauses=[]
for i,c in enumerate(conjuncts(ce[2])):
    assert canon(c) in ctx,(i,c)
    clauses.append({'clause_index':i+1,'context_index':ctx[canon(c)],'provider':'fifth' if i==4 else 'four'})
assert len(clauses)==5
assert 'ABBREV_TAC' not in s and not re.search(r'\bASSUME\s*`',s)
assert 'hyp th<>[] || frees(concl th)<>[]' in s
report={'status':'source_only_antecedent_and_five_clause_match_not_kernel_checked',
 'source_pins':{str((H/f).relative_to(R)):sha(H/f) for f,_ in files.values()},
 'statement_sha256':hashlib.sha256(quotes['direct'].encode()).hexdigest(),
 'same_original_statement':True,'same_witnesses':witnesses,'outer_premises':len(antecedents),
 'common_witness_outputs':len(outputs)-1,'four_law_premise_count':len(rows),'four_law_premise_origins':rows,
 'five_clause_origins':clauses,'bare_ASSUMEs':0,'abbreviations':0,
 'fuel_boundary':'Current pureKnot fuel is arbitrary. Prior prefix is actual anyFuelPrefix; no common-fuel or fixed-core equality is assumed.',
 'validation_scope':'Small source-expression parser with application grouping, sequential let substitution, simultaneous free-variable substitution and binder alpha-normalization. No HOL type inference, compiler, theorem initializer, proof parent or FIFO action.',
 'unproved':'Both arbitrary-fuel provider proofs and the generic clauses bridge remain uncompiled/unsealed; matching their statements is not acceptance of their bodies.'}
report['parser_regressions']=[{'case':x[0],'equal_expected':x[3]} for x in parser_cases]
report['reviewer_sha256']=sha(Path(__file__))
print(json.dumps(report,indent=2))
