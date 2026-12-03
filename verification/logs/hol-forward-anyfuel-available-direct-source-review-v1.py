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
source_files=[
 'source_anyfuel_projection_available_checked_witness.ml','source_anyfuel_projection_available_entry_checked.ml',
 'source_anyfuel_projection_available_table_types_direct.ml','source_anyfuel_projection_available_entry.ml',
 'source_anyfuel_projection_available_table_types.ml','source_projection_checked_parts.ml',
 'source_projection_native_static.ml','source_projection_native_witness.ml','source_projection_checked_body.ml',
 'source_container_history_services.ml','source_table_type_laws.ml',
 'source_projection_available_table_types_direct.ml','source_projection_accepted_table_entries_exact.ml']
def theorem(file,th):return parse(quote(file,th))
def spec(file,th,m={}):
    vs,t=strip(theorem(file,th),'!')
    return vs,subst(t,{k:parse(v) for k,v in m.items()})
def ant_rows(t,context):
    assert t[0]=='==>'
    ctx={canon(x):i for i,x in enumerate(context)}
    rows=[]
    for i,a in enumerate(conjuncts(t[1])):
        assert canon(a) in ctx or refl(a),(i,a)
        rows.append({'premise_index':i,'context_index':ctx.get(canon(a)),'reflexive':refl(a)})
    return rows
evars,e=spec('source_anyfuel_projection_available_entry_checked.ml','SOURCE_ANYFUEL_AVAILABLE_NATIVE_PROJECTION_ENTRY_CHECKED')
wvars,w=spec('source_anyfuel_projection_available_checked_witness.ml','SOURCE_ANYFUEL_AVAILABLE_PROJECTION_CHECKED_WITNESS')
assert e[0]=='==>' and w[0]=='==>'
law=theorem('source_table_type_laws.ml','SOURCE_TYPE_ENTRY_LAW');assert law[0]=='<=>'
_,law=strip(law[2],'!');law=subst(law,{'sn':parse('n'),'ps':parse('values')})
ctx=conjuncts(e[1])+conjuncts(law[1]);wrows=ant_rows(w,ctx)
_,wout=strip(w[2],'?');ctx.extend(conjuncts(wout))
bm={'cval':'checkval','env':'checkEnv','nextval':'cval','target':'env','r':'source_pureKnot mode anyFuel',
    't':'n','ctorTail':'tail','sorts':'SND checked','idxs':'source_drop np(getAppArgs body)'}
bvars,b=spec('source_projection_checked_body.ml','SOURCE_CHECKED_PROJECTION_LITERAL_BODY',bm)
brows=ant_rows(b,ctx);assert canon(b[2])==canon(law[2])

ctx=conjuncts(w[1])
sv,st=spec('source_projection_native_static.ml','SOURCE_LFP_PROJECTION_NATIVE_STATIC')
srows=ant_rows(st,ctx);ctx.extend(conjuncts(st[2]))
pm={'r':'source_pureKnot mode anyFuel','env':'checkEnv','t':'n','pvs':'vars'}
pv,pt=spec('source_projection_checked_parts.ml','SOURCE_SUM_CTOR_PROJECTION_PARTS',pm)
prows=ant_rows(pt,ctx);_,pout=strip(pt[2],'?');ctx.extend(conjuncts(pout))
lengths=parse('LENGTH(us:klevel list)=LENGTH(source_lfpLparams D) /\\ LENGTH(values:V list)=np')
assert 'source_pe_levelparams entry=source_lfpLparams D' in quote('source_anyfuel_projection_available_checked_witness.ml','SOURCE_ANYFUEL_AVAILABLE_PROJECTION_CHECKED_WITNESS')
assert 'source_pe_numparams entry=np' in quote('source_anyfuel_projection_available_checked_witness.ml','SOURCE_ANYFUEL_AVAILABLE_PROJECTION_CHECKED_WITNESS')
ctx.extend(conjuncts(lengths))
nv,nt=spec('source_projection_native_witness.ml','SOURCE_LFP_PROJECTION_NATIVE_WITNESS',{'rawps':'ps','rawfs':'fs'})
nrows=ant_rows(nt,ctx)
kv,kt=spec('source_container_history_services.ml','SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_KNOT',
    {'cval':'checkval','env':'checkEnv','phi':'Level_substFn phi(source_pe_levelparams entry)us'})
krows=ant_rows(kt,ctx);inner,kt=strip(kt[2],'!');assert inner==['fuel','mode']
kt=subst(kt,{'fuel':parse('anyFuel')});mode_rows=ant_rows(kt,ctx)
assert canon(kt[2]) in {canon(x) for x in conjuncts(wout)}

def actual_specl(file,th,vs,m):
    s=(H/file).read_text();end=s.index(th+')',s.index('MP_TAC(SPECL['))
    start=s.rfind('MP_TAC(SPECL[',0,end)
    args=re.findall(r'`([^`]+)`',s[start:end]);assert len(args)==len(vs),(th,len(args),len(vs))
    for v,a in zip(vs,args):assert canon(parse(a))==canon(parse(m.get(v,v))),(th,v,a,m.get(v,v))
    return {'theorem':th,'argument_count':len(vs),'variables':vs,'actual_arguments':args}
specls=[
 actual_specl(source_files[1],'SOURCE_ANYFUEL_AVAILABLE_PROJECTION_CHECKED_WITNESS',wvars,{}),
 actual_specl(source_files[1],'SOURCE_CHECKED_PROJECTION_LITERAL_BODY',bvars,bm),
 actual_specl(source_files[0],'SOURCE_LFP_PROJECTION_NATIVE_STATIC',sv,{}),
 actual_specl(source_files[0],'SOURCE_SUM_CTOR_PROJECTION_PARTS',pv,pm),
 actual_specl(source_files[0],'SOURCE_LFP_PROJECTION_NATIVE_WITNESS',nv,{'rawps':'ps','rawfs':'fs'}),
 actual_specl(source_files[0],'SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_KNOT',kv,{'cval':'checkval','env':'checkEnv','phi':'Level_substFn phi(source_pe_levelparams entry)us'})]
for new,th,old,oth in [
 (source_files[1],'SOURCE_ANYFUEL_AVAILABLE_NATIVE_PROJECTION_ENTRY_CHECKED',source_files[3],'SOURCE_ANYFUEL_AVAILABLE_NATIVE_PROJECTION_ENTRY'),
 (source_files[2],'SOURCE_ANYFUEL_AVAILABLE_TABLE_TYPES_DIRECT',source_files[4],'SOURCE_ANYFUEL_AVAILABLE_STRUCT_PROJ_TABLE_TYPES_NATIVE')]:
    assert quote(new,th)==quote(old,oth)

# The table proof is the preserved literal proof with the one explicit fuel
# binder/call/entry argument added; all table metadata and lookup reasoning is identical.
fixed=(H/'source_projection_available_table_types_direct.ml').read_text()
direct=(H/source_files[2]).read_text()
fixedbody=fixed.split('  REPEAT GEN_TAC THEN STRIP_TAC THEN',1)[1].split(');;\nlet ',1)[0]
directbody=direct.split('  REPEAT GEN_TAC THEN STRIP_TAC THEN',1)[1].split(');;\nlet ',1)[0]
fixedbody=fixedbody.replace('source_core mode','source_pureKnot mode anyFuel').replace('SOURCE_AVAILABLE_NATIVE_PROJECTION_ENTRY_CHECKED','SOURCE_ANYFUEL_AVAILABLE_NATIVE_PROJECTION_ENTRY_CHECKED').replace('`mode:source_mode`;`support:kenv`','`mode:source_mode`;`anyFuel:num`;`support:kenv`')
assert fixedbody==directbody
for f in source_files[:3]:
    s=(H/f).read_text();assert not re.search(r'\bASSUME\s*`',s)
    assert 'hyp th<>[] || frees(concl th)<>[]' in s
assert 'ABBREV_TAC' not in direct
report={'status':'source_only_anyfuel_available_witness_entry_table_context_match',
 'source_pins':{str((H/f).relative_to(R)):sha(H/f) for f in source_files},
 'same_original_entry_and_table_statements':True,
 'premises':{'entry_to_witness':wrows,'entry_to_checked_body':brows,'native_static':srows,
     'actual_checked_parts':prows,'native_witness':nrows,'available_history_knot':krows,'verified_current_mode':mode_rows},
 'actual_specl_instantiations':specls,'body_conclusion_matches_actual_type_entry_law':True,
 'table_body_exact_fuel_only_derivative_of_preserved_literal_proof':True,
 'service_provider':'SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_KNOT from original Source_container_history_services, specialized to actual current anyFuel; no Source_anyfuel_container_history_services dependency.',
 'six_original_providers':['Source_container_history_services','Source_projection_checked_body','Source_projection_checked_parts','Source_projection_native_static','Source_projection_native_witness','Source_table_type_laws'],
 'extra_semantic_premises':[],'bare_ASSUMEs':0,
 'scope':'Source-expression audit only. New bodies, their generic table-entry helper and arbitrary-fuel fold remain uncompiled/unsealed. No actual theorem hyp/frees result is claimed.',
 'checking_target_seam':'Available checking history at checkEnv/checkval; native raw carrier at env/cval; original GradedTransfer transports the checked body. Recursive and erased cases remain in the original generic checked-body/native-witness statements.'}
report['parser_regressions']=[{'case':x[0],'equal_expected':x[3]} for x in parser_cases]
report['reviewer_sha256']=sha(Path(__file__))
print(json.dumps(report,indent=2))
