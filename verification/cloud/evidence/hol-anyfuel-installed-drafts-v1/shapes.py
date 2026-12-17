"""Check source-level applications in the six candidates against their parents.
This is symbolic validation on the local fragment, with no theorem-building authority."""
from closure import *
def congr(t,rules):
    if t in rules:return rules[t]
    if t[0]=='x':return t
    if t[0] in ('!','?','\\'):
        return (t[0],t[1],t[2],congr(t[3],rules))
    return (t[0],congr(t[1],rules),congr(t[2],rules))
def spine(t):
    args=[]
    while t[0]=='app':args.append(t[2]);t=t[1]
    return t,list(reversed(args))
def h(text):
    return expand(parse(text))
def var(x):
    return 'x',x
def make(*args):
    fn=args[0]
    for x in args[1:]:fn='app',fn,x
    return fn
def ordinal(t,i):
    return spine(t)[1][i]
def root(text):
    return expand(strip(parse(text),'!')[1])
def normalize_plus(t):
    if t[0]=='+':
        require(t[1]==var('0'),'nonliteral start')
        return t[2]
    if t[0]=='x':return t
    if t[0] in ('!','?','\\'):
        return (t[0],t[1],t[2],normalize_plus(t[3]))
    return (t[0],normalize_plus(t[1]),normalize_plus(t[2]))
def matching(pair,context,what):
    for i,x in enumerate(pair):
        if x[0]=='=' and x[1]==x[2]:continue
        require(x in context,f'{what} premise {i+1} ({name(x)})')
def analyze(sources):
    calls1={};exports={};terms={};binders=0;args_total=0;all_calls=[]
    for unit in UNITS:
        text=sources[unit]
        require(not re.search(r'\b(?:new_\w+|mk_thm|CHEAT_TAC|admit|admitted|ASSUME|axiom|unsafe|Obj|loadt|loads|ignore|failwith_forall)\b',text),'trust token '+unit)
        proof_names=[]
        for k,term in re.findall(r'let (\w+) = prove\s*\(\s*\x60([^\x60]+)\x60,',text):
            a,x=quote(term)
            terms[k]=term;exports[k]=expand(strip(x,'!')[1]);proof_names.append(k)
            binders+=len(a.bindings)
        decls=re.findall(r'^let\s+(\w+)\s*=',re.sub(r'\x60[^\x60]*\x60','',text),re.M)
        require(decls==proof_names+[unit.lower()+'_theorems'],'unexpected top-level binding')
        pairs=re.findall(r'^\s*"([A-Z0-9_]+)",([A-Z0-9_]+)[;\]]',re.sub(r'\x60[^\x60]*\x60','',text),re.M)
        require(pairs==[(k,k) for k in proof_names],'export array')
        require(text.count('if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name)')==1,'closure guard')
        outside=re.sub(r'\x60[^\x60]*\x60','',text)
        refs=set(re.findall(r'\b(?:SOURCE_\w+|INTERP_ECONST_SOME|C_GKIT_INDUCT|toConstantVal|st_mem)\b',outside))-set(proof_names)
        for k in refs:
            owners=[u for u in imports(text) if re.search(r'^let '+k+r'\s*=',getunit(u),re.M)]
            require(len(owners)==1,'owner '+k+' '+str(owners))
        for name1,args,t in calls(unit,text):
            require(name1 not in calls1,'repeated call')
            calls1[name1]=t;args_total+=len(args);all_calls.append([unit,name1,args])
    A='SOURCE_ANYFUEL_INSTALLED_ROW_READING'
    B='SOURCE_ANYFUEL_GRAPH_KIT_DECODED'
    C='SOURCE_ANYFUEL_FITTED_GRAPH_TAG_RESULT'
    D='SOURCE_ANYFUEL_ROW_PREFIX_GOOD'
    E='SOURCE_ANYFUEL_INSTALLED_ROW_TAG'
    F=PROP.upper()
    require(list(exports)==[A,B,C,D,E,F],'exports')
    check_install(exports[A],calls1)
    check_realization(exports[B],exports[C],calls1)
    check_bridge(exports[D],exports[E],calls1)
    check_actual(terms[F],exports[F],calls1)
    return dict(binders=binders,exports=list(exports),quotation_sha256={k:sha(v) for k,v in terms.items()},
        explicit_calls=len(calls1),arguments=args_total,helper_specializations=all_calls)
def check_install(t,calls1):
    gen,j=flatten(t[1])
    lookup,value=flatten(t[2])
    _,prem,k=normalize_plus(calls1['SOURCE_RECS_LOOKUP_INDEX'])
    require(k==lookup and prem[2]==j,'concrete lookup')
    _,prem2,equation=calls1['INTERP_ECONST_SOME']
    require(prem2==lookup and equation[1]==value[1],'lookup reading')
    _,prem3,assignment=normalize_plus(calls1['SOURCE_REC_READINGS_INDEX'])
    require(prem==prem3 and assignment[2]==value[2],'reading target')
    require(gen[0]=='=' and name(gen[1])=='source_genRecCheck' and gen[2]==h('INR rows'),'generator')
    require(ordinal(gen[1],0)==h('source_pureKnot mode anyFuel'),'fuel')
    rhs=equation[2]
    expected=h('source_graphRecReadings S cval env blocks g(source_passReading q)rows(cv_name(FST row))(Level_substFn phi(cv_lparams(toConstantVal ci))us)')
    require(rhs==expand(expected,{'ci':ordinal(lookup[2],0)}),'interp instantiation')
    require(assignment[1]==h('source_recReadings rows 0(source_graphRecAssignment S cval env blocks g(source_passReading q))cval(cv_name(FST row))(Level_substFn phi(cv_lparams(FST row))us)'),'reading instantiation')
def check_realization(generic,result,calls1):
    kit,indstep=flatten(calls1['C_GKIT_INDUCT'][1])
    require(kit==generic[1],'generic kit')
    p=h(r'\x. ?d. dec x d')
    require(calls1['C_GKIT_INDUCT'][2]==h(r'!x. c_mem C x u ==> (\x. ?d. dec x d)x'),'induction specialization')
    require(generic[2]==h('!x. c_mem C x u ==> ?d. dec x d'),'decoding')
    member,exist,all_dec=flatten(result[2]);guards=flatten(result[1])
    require(len(guards)==4 and guards[3][1]==var('result'),'result identification')
    mem=calls1['SOURCE_FITTED_GRAPH_AT_MEMBER']
    require(guards[:3]==flatten(mem[1]) and expand(member,{'result':guards[3][2]})==mem[2],'membership')
    require(exist[0]=='?' and all_dec[0]=='!','decode polarities')
    xs,dec=strip(exist,'?');ys,comp=strip(all_dec,'!')
    require(xs==ys==['k','fields'] and comp[0]=='==>' and comp[1]==dec,'same constructor decoding')
    eq=calls1['SOURCE_FITTED_GRAPH_AT_EQUATION']
    require(guards[:3]+[dec]==flatten(eq[1]),'decoded equation premises')
    l,r=eq[2][1:]
    require(l==guards[3][2] and comp[2][1]==var('result'),'equation left')
    fn,args=spine(r)
    require(fn==var('source_generatedStep') and args[9]==h('(tag,(k,fields))'),'selected tag')
    step=h('spine_apps S(source_generatedMinorValue S g rd prefix tag k)(APPEND fields(source_generatedIHValues S cval env phi point rho prefix fields graph g rd tag k))')
    require(comp[2][2]==expand(step,{'point':args[4],'graph':args[10]}),'generated step with actual predecessor graph')
def check_bridge(grade,bridge,calls1):
    premise=set(flatten(bridge[1]))
    signature=calls1['SOURCE_STORED_REC_GENERATED_SIGNATURE']
    matching(flatten(signature[1]),set(flatten(grade[1])),'signature')
    ready=calls1['SOURCE_READY_RECURSOR_PREFIX_GRADED']
    require(ready[2]==grade[2],'grade')
    match=set(flatten(grade[1])+flatten(strip(signature[2],'?')[1]))
    a,b,c,d,e=flatten(ready[1])
    matching([a,c,d],match,'prefix')
    require(b==h('source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot'),'selected motive')
    require(e==h(r'GradedDenoted S cval env(source_readAt 0(cv_type(FST row)))phi(\i. st_empty S)'),'checked whole type')
    lookup,good,representative=flatten(bridge[2])
    reading=calls1['SOURCE_ANYFUEL_INSTALLED_ROW_READING']
    grading=calls1['SOURCE_ANYFUEL_ROW_PREFIX_GOOD']
    old=calls1[OLD.upper()]
    for k,t in [('reading',reading),('grade',grading),('old',old)]:
        matching(flatten(t[1]),premise,k)
    require(premise==set(flatten(old[1])+flatten(reading[1])),'extra premise')
    require(lookup==reading[2][1] and good==grading[2],'lookup or grading')
    eq=reading[2][2]
    require(congr(representative,{eq[1]:eq[2]})==old[2],'installed reading substitution')
def check_actual(text,t,calls1):
    prior=statement(LIT,LIT.upper())
    marker='?ctx hs outs st g stream gens.\n    '
    a,b=prior.split(marker)
    require(text.startswith(a+marker+'('+b+') /\\\n    ('),'changed original antecedent, witnesses, or states')
    xs,body=strip(t[2],'?')
    orig=expand(strip(parse(prior),'!')[1])
    require(orig[1]==t[1] and strip(orig[2],'?')==(xs,body[1]),'literal grouping')
    ys,target=strip(body[2],'!')
    require(ys=='j row phi rho us prefix i v'.split() and target[0]=='==>','row quantifiers')
    guards=flatten(target[1])
    require(len(guards)==3 and guards[0]==h('source_nthOption generated j=SOME row') and [name(x) for x in guards[1:]]==['source_spineFit','st_mem'],'row guards')
    context=set(flatten(t[1])+flatten(body[1])+guards)
    prior_s,cur_s,_=[x for x in flatten(t[1])+flatten(body[1]) if name(x)=='source_containerHistoryInstalledState']
    _,(_,env,cv,blocks)=spine(cur_s)
    context.update([h('source_lfpContainerReadingState S(source_flattenEnv base)priorval blocks'),
       h('source_lfpShapeCoverage blocks'),make(var('source_containerHistoryState'),var('S'),cv,env),
       make(var('source_lfpContainerSupportedState'),var('S'),env,cv,blocks),make(var('source_lfpShapeCoverage'),blocks)])
    current=ordinal(ordinal(blocks,1),0)
    context.add(('=',make(var('source_lfpNames'),current),h('source_memberNames(source_passShape q)')))
    row=calls1['SOURCE_ANYFUEL_INSTALLED_ROW_TAG']
    matching(flatten(row[1]),context,'installed row')
    lookup,good,rep=flatten(row[2]);lk,gf,w=flatten(target[2])
    require(lookup==lk and good==gf and strip(rep,'?')==(strip(w,'?')[0],strip(w,'?')[1][1]),'same return witnesses')
    context.update([lookup,good]+flatten(strip(rep,'?')[1]))
    kit=[x for x in flatten(body[1]) if x[0]=='!']
    require(len(kit)==1,'one prefix kit')
    vars,k=strip(kit[0],'!')
    require(vars==['phi','baseRho','prefix'],'kit frame')
    k=expand(k,{'phi':h('Level_substFn phi(cv_lparams(FST row))us'),'baseRho':h(r'\i. st_empty S')})
    matching(flatten(k[1]),context,'prefix kit')
    context.add(k[2])
    result=calls1['SOURCE_ANYFUEL_FITTED_GRAPH_TAG_RESULT']
    matching(flatten(result[1]),context,'actual computation')
    require(strip(w,'?')[1][2]==result[2],'actual computation conclusion')
if __name__=='__main__':
    a=analyze({u:getunit(u) for u in UNITS})
    print({k:v for k,v in a.items() if isinstance(v,int)})
