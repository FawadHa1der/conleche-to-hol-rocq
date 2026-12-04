"""Independent finite source review; no proof tool, producer or live artifact reads."""
import datetime, hashlib, json, os, re, stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
OUT=C/'evidence/name-promotion-control-f7-independent-source-v2'
GEN=Path('/workspace/.proof-native/linux-generated')
NAMES=['AguaLArenaNamePromotionControl','AguaLArenaNamePromotionPutTrace','AguaLArenaNamePromotionOuterTrace','AguaLArenaNamePromotionArmTrace','AguaLArenaNamePromotionSavedCalls']
GENERATED=['AguaCheckerSourceData.v','AguaCheckerSourcePart040.v','AguaCheckerSourcePart041.v','AguaCheckerSourcePart042.v']
pins={};identities={};checks=[];substitutions={}
def require(x,m):
    if not x:raise ValueError(m)
def identity(st):return [st.st_dev,st.st_ino,st.st_mode,st.st_nlink,st.st_size,st.st_mtime_ns,st.st_ctime_ns]
def raw(p,want=None):
    p=Path(p);p=p if p.is_absolute()else R/p
    require(p.is_relative_to(R)or(p.parent==GEN and p.name in GENERATED),'outside finite source scope '+str(p))
    require(p.resolve(strict=True)==p,'canonical source '+str(p));s=p.lstat();require(stat.S_ISREG(s.st_mode),'regular source')
    with os.fdopen(os.open(p,os.O_RDONLY|os.O_NOFOLLOW),'rb')as f:
        require(identity(os.fstat(f.fileno()))==identity(s),'opened source identity');b=f.read();require(identity(os.fstat(f.fileno()))==identity(s),'source changed while reading')
    require(identity(p.lstat())==identity(s),'source changed after reading');h=hashlib.sha256(b).hexdigest();require(want is None or h==want,'source hash '+str(p))
    if str(p)in pins:require(pins[str(p)]==h and identities[str(p)]==identity(s),'source changed between reads')
    pins[str(p)]=h;identities[str(p)]=identity(s);return b
def read(p,h=None):return json.loads(raw(p,h))
def save(n,value):
    p=OUT/n
    with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
def check(label,value):require(value,label);checks.append(label)
def cleaned(text,strings=False):
    result=[];i=0;depth=0
    while i<len(text):
        if text.startswith('(*',i):depth+=1;result.extend('  ');i+=2;continue
        if text.startswith('*)',i):require(depth>0,'unmatched comment');depth-=1;result.extend('  ');i+=2;continue
        if text[i]=='"':
            j=i+1
            while j<len(text):
                if text[j]=='"':
                    if text[j:j+2]=='""':j+=2;continue
                    j+=1;break
                j+=1
            else:raise ValueError('unclosed string')
            result.append(text[i:j]if not depth and strings else ' '*(j-i));i=j;continue
        result.append(text[i]if not depth else ('\n'if text[i]=='\n'else' '));i+=1
    require(depth==0,'unclosed comment');return ''.join(result)
def imports(text):
    text=cleaned(text);found=[]
    # Split vernacular commands only at periods followed by whitespace/EOF.
    for command in re.split(r'\.(?=\s|$)',text):
        words=command.strip().split()
        if not words:continue
        if words[0]=='From'and len(words)>3 and words[2]=='Require':
            require(words[1]in ('ConLeche','Stdlib','Coq')and words[3]in ('Import','Export'),'unsupported From Require')
            if words[1]=='ConLeche':
                require(all(re.fullmatch('[A-Za-z_][A-Za-z_0-9]*',x)for x in words[4:]),'qualified/unsupported local import')
                found+=words[4:]
        elif words[0]in ('Require','Load')or(words[0]=='From'and 'Require'in words):raise ValueError('unsupported dependency command')
    return sorted(set(found))
def definition(text,name):
    text=cleaned(text,strings=True)
    m=re.search(r'(?m)^Definition\s+'+re.escape(name)+r'\b[^\n]*?:=\s*',text);require(m is not None,'missing definition '+name)
    term=text[m.end():];end=re.search(r'\.(?=\s*(?:\n|$))',term);require(end is not None,'missing definition terminator');return term[:end.start()].strip()
QUALIFIERS={**{'AguaL.'+x:x for x in 'Assign Binary CAnd CmpW Call Compare Const Eq FunDecl Ite Ld64 Ld64T Ldc Len64 Ne Return Seq Skip St64 Stop Ule Ult Var While'.split()},**{'X64CompilerBin.'+x:x for x in 'BAdd BAnd BMul BMulHi BShr BSub'.split()}}
TOKEN=re.compile(r'\s+|"(?:""|[^"])*"|[A-Za-z_][A-Za-z_0-9\']*(?:\.[A-Za-z_][A-Za-z_0-9\']*)*|[0-9]+|%Z|%nat|[()\[\];]')
def parse(term):
    tokens=[];pos=0
    while pos<len(term):
        m=TOKEN.match(term,pos);require(m is not None,'unsupported constructor token at '+term[pos:pos+30]);t=m.group();pos=m.end()
        if not t.isspace()and t not in ('%Z','%nat'):
            require('.'not in t or t.startswith(chr(34))or t in QUALIFIERS,'unknown constructor qualifier')
            tokens.append(QUALIFIERS.get(t,t))
    cursor=0
    def expression(stops):
        nonlocal cursor
        values=[]
        while cursor<len(tokens)and tokens[cursor]not in stops:
            t=tokens[cursor];cursor+=1
            if t=='(':
                v=expression({')'});require(cursor<len(tokens)and tokens[cursor]==')','missing close parenthesis');cursor+=1;values.append(v)
            elif t=='[':
                rows=[]
                while cursor<len(tokens)and tokens[cursor]!=']':
                    rows.append(expression({';',']'}));require(cursor<len(tokens),'missing close list')
                    if tokens[cursor]==';':cursor+=1;require(cursor<len(tokens)and tokens[cursor]!=']','trailing semicolon')
                require(cursor<len(tokens)and tokens[cursor]==']','missing close list');cursor+=1;values.append(['__list__',*rows])
            else:require(t not in (')',']',';'),'unexpected closer');values.append(t)
        require(values,'empty application');return values[0]if len(values)==1 else values
    out=expression(set());require(cursor==len(tokens),'unconsumed term');return out
def substitute(t,env):return env.get(t,t)if isinstance(t,str)else[substitute(x,env)for x in t]
def walk(t):
    yield t
    if isinstance(t,list):
        for x in t:yield from walk(x)
def paths(t):
    if t=='Skip':return [([],False)]
    op=t[0]
    if op=='Seq':
        result=[]
        for a,done in paths(t[1]):
            if done:result.append((a,True))
            else:
                for b,end in paths(t[2]):result.append((a+b,end))
        return result
    if op=='Ite':return [([{'test':t[1],'answer':b}]+p,end)for b,sub in [(True,t[2]),(False,t[3])]for p,end in paths(sub)]
    require(op in ('Assign','Call','Return','Stop'),'unsupported control node');return [([{'stmt':t}],op in ('Return','Stop'))]

def main():
    require(not OUT.exists(),'fresh output required');OUT.mkdir();(OUT/'generated-source-snapshots').mkdir()
    prep=read(C/'name-promotion-control-f7-source-preparation-v1.json','7d4aa592b5f0de3bba625c45ad4f5cf23eeff7225936bef3f3ccd3533c8be5c1')
    manifest=read(C/'evidence/name-promotion-control-f7-source-v1/manifest.json','7ac3012d03494220458812d6b419892ce14b65993815dda91e3bcdddcb84c2b9')
    for p,h in manifest['files'].items():raw(p,h)
    before=read(C/'evidence/name-promotion-control-f7-source-v1/bound-controls-before.json');after=read(C/'evidence/name-promotion-control-f7-source-v1/bound-controls-after.json')
    check('all1104author_before_after_controls_equal',before==after and len(before)==1104)
    root=read(C/'name-promotion-recursion-f6-root-source-review-v1.json','1523d8c9b508257f5826b34bbed67dea5784eb8386529dab1fd3dea2f37f6ae7')
    check('all1095F6controls_retained',len(root['checked_files'])==1095 and all(before[p]==h for p,h in root['checked_files'].items()))
    for p,h in before.items():
        q=Path(p)
        if q.is_relative_to('/workspace/upstream-con-agua'):
            target=C/'evidence/native-explicit-header-census-v1/sources/conagua'/q.relative_to('/workspace/upstream-con-agua');raw(target,h);substitutions[p]={'retained_snapshot':str(target),'sha256':h,'current_upstream_identity_reobserved':False}
        else:raw(q,h)
    for name in GENERATED:
        p=GEN/name;b=raw(p,before[str(p)])
        with (OUT/'generated-source-snapshots'/name).open('xb')as f:f.write(b)
        check('readback_'+name,raw(OUT/'generated-source-snapshots'/name)==b)
    plan=read(prep['plan']['path'],prep['plan']['sha256']);pinsmap=read(prep['source_pins']['path'],prep['source_pins']['sha256']);base=read(prep['base865_plan']['path'],prep['base865_plan']['sha256']);basepins=read(prep['base865_pins']['path'],prep['base865_pins']['sha256'])
    check('plan_source_pins_exact',pinsmap=={n:r['sha256']for n,r in plan['modules'].items()})
    check('all865rows_order_targets_preserved',plan['order'][:865]==base['order']and plan['targets']==base['targets']+NAMES and all(plan['modules'][n]==r for n,r in base['modules'].items())and all(pinsmap[n]==h for n,h in basepins.items()))
    check('only6additions',set(plan['modules'])-set(base['modules'])==set(NAMES)|{'AguaCheckerSourcePart042'})
    check('Part042_already_F6_root_pinned',plan['modules']['AguaCheckerSourcePart042']['sha256']==root['checked_files'][str(GEN/'AguaCheckerSourcePart042.v')])
    texts={};seen=set()
    for n in plan['order']:
        row=plan['modules'][n];texts[n]=raw(row['path'],row['sha256']).decode();im=imports(texts[n]);require(im==row['imports'],'independent import parse '+n);require(set(im)<=seen,'not topological '+n);seen.add(n)
    visit=[];seen=set()
    def dfs(n):
        if n in seen:return
        seen.add(n)
        for dep in plan['modules'][n]['imports']:dfs(dep)
        visit.append(n)
    for n in plan['targets']:dfs(n)
    check('independent_closure871_edges8554_order',visit==plan['order']and len(visit)==len(plan['modules'])==871 and sum(len(r['imports'])for r in plan['modules'].values())==8554)
    statements=read(C/'evidence/name-promotion-control-f7-source-v1/declaration-statements.json');count=0
    for n in NAMES:
        text=texts[n];clean=cleaned(text);require(not re.search(r'\b(Admitted|Axiom|Parameter|admit|Abort|native_cast_no_check|vm_cast_no_check)\b',clean),'forbidden proof escape '+n)
        pairs=re.findall(r'(?m)^((?:Theorem|Lemma)\s+(\w+)\b.*?)(?=\nProof\.)',text,re.S);audits=re.findall(r'(?m)^Print Assumptions ([\w.]+)\.$',text)
        require(len(pairs)==clean.count('Proof.')==clean.count('Qed.'),'proof delimiters '+n);count+=len(pairs)
        require(set(audits)=={n+'.'+name for _,name in pairs}and len(audits)==len(pairs),'assumption targets '+n)
        for full,name in pairs:require(statements[n]['statements'][name]=={'text':full,'sha256':hashlib.sha256(full.encode()).hexdigest()},'statement freeze '+name)
        require(raw(C/'evidence/name-promotion-control-f7-source-v1/sources'/(n+'.v'))==text.encode(),'source snapshot '+n)
    check('all23statements_no_admissions_print_targets',count==23 and sum(len(texts[n].splitlines())for n in NAMES)==653)
    # Parse the complete new literal definitions using a separately written, total token cursor.
    defs={}
    groups=[('AguaLArenaLevelColumnCode',{'handleTagExpr':['u'],'handleTierExpr':['u'],'handleIndexExpr':['u']}),('AguaLArenaNamePromotionReaderExpr',{n:[]for n in ['pnArmTagRead','pnArmTierRead','pnArmIndexRead','pnArmWidthGuard','pnArmClosedGuard','pnArmStringParent','pnArmStringOffset','pnArmStringLength','pnArmNumberParent','pnArmNumberValue']}),('AguaLArenaNamePromotionControl',{'pnAbortGuard':['c'],'pnCountGuard':['base'],**{n:[]for n in ['pnAnonBody','pnStringBody','pnNumberBody','pnArmBody','exactPnArm','pnMemoValueExpr','pnOuterTail','pnOuterBody','exactPromoteN']}})]
    for module,names in groups:
        for n,args in names.items():defs[n]=(args,parse(definition(texts[module],n)))
    def expand(t):
        if isinstance(t,str):
            if t in defs:
                args,body=defs[t];require(not args,'unapplied definition');return expand(body)
            return t
        head,*args=t
        if isinstance(head,str)and head in defs:
            params,body=defs[head];require(len(params)==len(args),'wrong alias arity');return expand(substitute(body,dict(zip(params,args))))
        return [expand(x)for x in t]
    retained=read(C/'evidence/name-promotion-control-f7-source-v1/full-literal-context-audit.json');full={};successful={}
    for alias,name,part,np,nl in [('exactPnArm','AguaCheckerSourceFn1307','AguaCheckerSourcePart040',2,9),('exactPromoteN','AguaCheckerSourceFn1347','AguaCheckerSourcePart042',2,7)]:
        term=definition(texts[part],name);tree=parse(term);check('full_AST_'+name,expand(alias)==tree and tree[:3]==['FunDecl',str(np),str(nl)])
        record=next(r for r in retained['full_declarations']if r['original_declaration']==name);check('retained_full_literal_'+name,parse(record['literal_declaration_text'])==tree)
        full[name]=tree;successful[name]=[p for p,end in paths(tree[3])if end and p[-1].get('stmt',[None])[0]=='Return'];check('three_successful_syntactic_paths_'+name,len(successful[name])==3)
    outer=successful['AguaCheckerSourceFn1347'];arm=successful['AguaCheckerSourceFn1307']
    calls=lambda p:[e['stmt']for e in p if e.get('stmt',[None])[0]=='Call']
    check('exact_outer_call_order',[[c[2]for c in calls(p)]for p in outer]==[[],['"pn_find"'],['"pn_find"','"pn_arm"','"pn_find"','"pn_put"']])
    check('zero_before_tier_every_outer_path',all(p[0]=={'test':['Compare','Eq',['Var','0'],['Const',['W','0']]],'answer':False}for p in outer))
    oc=calls(outer[2]);check('single_source_decrement_second_probe_and_put',oc[1]==['Call',['__list__','5'],'"pn_arm"',['__list__',['Binary','BSub',['Var','0'],['Const',['W','1']]],['Var','1']]]and oc[2]==['Call',['__list__','2','3','4'],'"pn_find"',['__list__',['Var','1'],['Const',['W','0']]]]and oc[3]==['Call',['__list__','6'],'"pn_put"',['__list__',['Var','1'],['Const',['W','0']],['Var','5'],['Var','2'],['Var','3']]])
    check('exact_arm_call_order',[[c[2]for c in calls(p)]for p in arm]==[['"pi_nanon"'],['"promote_n"','"pi_nstr"'],['"promote_n"','"pi_nnum"']])
    check('arm_source_fuel_unchanged',all(calls(p)[0]==['Call',['__list__','5'],'"promote_n"',['__list__',['Var','0'],['Var','5']]]for p in arm[1:]))
    check('saved_payload_readers_do_not_read_written_locals',all(set(x[1]for x in walk(expand(n))if isinstance(x,list)and len(x)==2 and x[0]=='Var')<={'3','4'}for n in ['pnArmStringOffset','pnArmStringLength','pnArmNumberValue']))
    put=parse(definition(texts['AguaCheckerSourcePart040'],'AguaCheckerSourceFn1311'));tail=parse(definition(texts[NAMES[1]],'pnPutValueTail'))
    check('exact_put_entry_test_skip_tail',put[:3]==['FunDecl','5','13']and put[3][0]=='Seq'and put[3][1][0]=='Ite'and put[3][1][1]==['Compare','Eq',['Var','3'],['Const',['W','0']]]and put[3][1][3]=='Skip'and put[3][2]==tail)
    upstream=raw(C/'evidence/native-explicit-header-census-v1/sources/conagua/ConAgua/Arena/Promote.lean',retained['upstream']['sha256']).decode();check('upstream_passages_equal_full_snapshot',retained['upstream']['pn_arm']in upstream and retained['upstream']['promote_n']in upstream)
    # Independent parser rejects illegal tokens/malformed delimiters rather than dropping them.
    negative=['FunDecl 2 9 @Skip','(Skip','[Var 0;]','FunDecl 2 9 Skip)','[Var 0','"unterminated','Skip $ Other','Foreign.FunDecl 2 9 Skip']
    for case in negative:
        try:parse(case)
        except ValueError:pass
        else:raise ValueError('parser accepted malformed '+case)
    check('eight_strict_parser_negative_cases',True)
    for p in ['Require Import Hidden.','From Foreign Require Import Hidden.','From ConLeche Require Import A.B.']:
        try:imports(p)
        except ValueError:pass
        else:raise ValueError('import parser accepted unsupported '+p)
    check('three_dependency_negative_cases',True)
    # Existing repairs are exactly the frozen F6 substitutions; all historical plans above stayed fixed.
    deltas=read(C/'evidence/name-promotion-recursion-f6-source-v1/source-deltas.json')
    for n,row in deltas['repairs'].items():
        a=raw(row['historical']['path'],row['historical']['sha256']).decode();b=raw(row['current']['path'],row['current']['sha256']).decode();old=row['single_exact_replacement']['before'];new=row['single_exact_replacement']['after'];require(a.count(old)==1 and a.replace(old,new)==b and pinsmap[n]==row['current']['sha256'],'repair '+n)
    check('both_baseline_repairs_exact',len(deltas['repairs'])==2)
    original=dict(pins);original_id=dict(identities)
    for p,h in original.items():raw(p,h)
    check('all_checked_input_bytes_and_identities_reobserved',pins==original and identities==original_id)
    save('checked-inputs.json',pins);save('checked-identities.json',identities);save('external-originals-checked-via-repository-snapshots.json',substitutions)
    save('independent-full-literal-trees.json',full)
    save('source-checks.json',{'schema':'name_promotion_control_f7_independent_source_checks_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checks':checks,'check_count':len(checks),'checked_input_count':len(pins),'author_bound_controls':1104,'independently_current_checked_original_controls':1104-len(substitutions),'historical_source_bytes_checked_via_snapshots':len(substitutions),'generated_source_files_read':4,'source_modules':871,'import_edges':8554,'new_source_lines':653,'new_proposed_proofs':23,'full_literal_declarations':['AguaCheckerSourceFn1307','AguaCheckerSourceFn1347'],'parser_implementation_independent':True,'actual_Rocq_parser_or_kernel_executed':False,'no_new_semantic_call_or_endpoint_premises':True,'proof_acceptance':False,'full_port_complete':False})
    print(json.dumps({'checks':len(checks),'checked_inputs':len(pins),'snapshot_substitutions':len(substitutions),'report':str(OUT/'source-checks.json'),'sha256':hashlib.sha256((OUT/'source-checks.json').read_bytes()).hexdigest()}))
if __name__=='__main__':main()
