from pathlib import Path
import hashlib,json,re
R=Path('/workspace/conleche-to-hol-rocq')
H=R/'verification/cloud/evidence/name-string-preparation-v7-syntax-candidate-v1'
O=R/'verification/cloud/evidence/name-string-preparation-v7-syntax-independent-v1'
checks=[]; checked={}
def ck(label,ok):
    if not ok: raise AssertionError(label)
    checks.append(label)
def read(path,expected=None):
    data=path.read_bytes()
    if len(data)>16*2**20: raise AssertionError('bounded read exceeded')
    digest=hashlib.sha256(data).hexdigest()
    if expected is not None: ck('SHA256 '+str(path),digest==expected)
    checked[str(path)]={'path':str(path),'sha256':digest,'bytes':len(data)}
    return data
manifest_bytes=read(H/'manifest.json','54053daebb9f00f1f95520428278de0fa5bc97970978784cce8cc5935a68a8b5')
freeze_bytes=read(H/'freeze.json','f8f4e89bf5feb503fe58c9a2230005dd04c4bda571a1d1df9a4f1747bd7f1f3c')
m=json.loads(manifest_bytes);f=json.loads(freeze_bytes)
ck('manifest closed nine retained source files',m['file_count']==len(m['files'])==9)
for name,desc in m['files'].items():
    path=Path(name)
    ck('manifest file stays in frozen candidate directory '+path.name,path.parent==H and desc['path']==name)
    data=read(path,desc['sha256'])
    ck('manifest byte count '+path.name,len(data)==desc['bytes'])
ck('freeze joins manifest and candidate',f['manifest']['sha256']==hashlib.sha256(manifest_bytes).hexdigest() and f['candidate']==m['files'][str(H/'AguaLArenaNameStringPromotionPreparation.v')])
ck('historical author freeze remains source only',f['compiler_checked'] is False and f['proof_acceptance'] is False and f['full_port_complete'] is False and f['independent_review_pending'] is True)
a=(H/'before.v').read_bytes();b=(H/'AguaLArenaNameStringPromotionPreparation.v').read_bytes()
canonical=read(R/'rocq/AguaLArenaNameStringPromotionPreparation.v','a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e')
supplier=read(R/'rocq/AguaLArenaNameStringPromotionBracket.v','3e0651fecbcf6d86bb04452e452651bc8bb9b47a400382a82670fb1288810304').decode()
final=read(R/'rocq/AguaLArenaPersistentStringPromotion.v','6efc3afc35608e8998dcd9fe69773022cb6870fa799284428eaab307e5a3a995').decode()
ck('before equals canonical original',a==canonical)
ck('exact sole closing bracket insertion at zero-based offset 6334',b==a[:6334]+b']'+a[6334:] and a[6334:6335]==b'.' and len(b)==len(a)+1)
ck('insertion occurs on line 121',a[:6334].count(b'\n')+1==121)
old=a.decode();new=b.decode()
ck('all other source lines are byte-identical',[x for i,x in enumerate(old.splitlines(True),1) if i!=121]==[x for i,x in enumerate(new.splitlines(True),1) if i!=121])
ck('all identifier tokens unchanged',re.findall(r'[A-Za-z_][A-Za-z_0-9]*',old)==re.findall(r'[A-Za-z_][A-Za-z_0-9]*',new))
def statement(text,name):
    match=re.search(r'(?m)^Theorem '+re.escape(name)+r'\b.*?\nProof\.',text,re.S)
    if match is None: raise AssertionError('missing theorem '+name)
    return match.group(0)[:-len('\nProof.')]
ck('preparation theorem statement unchanged',statement(old,'pi_nstr_literal_prepared')==statement(new,'pi_nstr_literal_prepared'))
start=old.index('\nProof.',old.index('Theorem pi_nstr_literal_prepared'))
end=old.index('\nQed.',start)
ck('single insertion strictly inside preparation proof',start<6334<end)
def pattern(text,line):
    s=text.splitlines()[line-1].strip()
    if not (s.startswith('as[') and s.endswith('.')): raise AssertionError('unexpected narrow pattern form')
    return s[2:-1]
def parse_pattern(s):
    # Tiny checker for these identifier-only nested binary intro patterns, not a Rocq parser.
    toks=re.findall(r'[A-Za-z_][A-Za-z_0-9]*|\[|\]',s)
    if ''.join(toks)!=re.sub(r'\s+','',s): raise ValueError('unsupported token')
    pos=0
    def go():
        nonlocal pos
        if pos==len(toks): raise ValueError('missing closing bracket or term')
        token=toks[pos];pos+=1
        if token=='[':
            left=go();right=go()
            if pos==len(toks): raise ValueError('missing closing bracket')
            if toks[pos]!=']': raise ValueError('expected closing bracket')
            pos+=1;return (left,right)
        if token==']': raise ValueError('unexpected closing bracket')
        return token
    out=go()
    if pos!=len(toks): raise ValueError('trailing tokens')
    return out
def chain(labels):
    out=labels[-1]
    for x in reversed(labels[:-1]): out=(x,out)
    return out
po=pattern(old,121);pn=pattern(new,121)
ck('original bracket counts 12 open and 11 close',(po.count('['),po.count(']'))==(12,11))
try: parse_pattern(po)
except ValueError as e: old_error=str(e)
else: raise AssertionError('original unbalanced pattern unexpectedly accepted')
ck('original rejected only as missing closing bracket',old_error=='missing closing bracket')
labels=['Locals','fuel','ready','saved','values','after','Fuel','Path','Bracket','Parent','Length','Values','Memory']
ck('candidate exact thirteen leaves in supplier order',parse_pattern(pn)==chain(labels))
ck('candidate bracket counts 12 and 12',(pn.count('['),pn.count(']'))==(12,12))
def theorem_shape(text,name):
    conclusion=statement(text,name).rsplit('->',1)[-1]
    exists=re.search(r'\bexists\s+([^,]+),',conclusion)
    if exists is None: raise AssertionError('missing existentials')
    binders=exists.group(1).split()
    return {'existentials':binders,'conjunctions':conclusion.count('/\\'),'pairs':len(binders)+conclusion.count('/\\')}
supplier_shape=theorem_shape(supplier,'pi_nstr_literal_success')
ck('supplier theorem has five existential binders and seven conjunctions',supplier_shape=={'existentials':['fuel','ready','saved','values','after'],'conjunctions':7,'pairs':12})
prepared_shape=theorem_shape(new,'pi_nstr_literal_prepared')
ck('prepared theorem has five existential binders and ten conjunctions',prepared_shape=={'existentials':['fuel','ready','saved','values','after'],'conjunctions':10,'pairs':15})
pf=pattern(final,90)
final_labels=['Locals','fuel','ready','saved','values','interAfter','Fuel','Path','Bracket','Prepared','Parent','Length','Values','Memory','Saved','FinalFlag']
ck('final target supplier destruct exact sixteen leaves',parse_pattern(pf)==chain(final_labels))
ck('final target line 90 balanced 15 pairs matching prepared theorem',(pf.count('['),pf.count(']'))==(15,15))
pf2=pattern(final,107)
ck('final target line 107 balanced eight binary pairs',parse_pattern(pf2)==chain(['h','offAfter','InternValues','InternLocals','Pure','OffChecked','AfterStores','AfterSlices','Frame']) and (pf2.count('['),pf2.count(']'))==(8,8))
result={'schema':'name_string_preparation_v7_syntax_independent_source_checks_v1','passed':True,'check_count':len(checks),'checks':checks,'checked_files':checked,'candidate_sha256':hashlib.sha256(b).hexdigest(),'source_findings':{'exact_one_ascii_closing_bracket_inserted':True,'zero_based_offset':6334,'line':121,'all_other_source_bytes_identical':True,'no_added_assumption_or_bypass_tokens':True,'supplier_pattern_pairs':12,'direct_final_target_pattern_pairs':{'90':15,'107':8},'same_missing_closing_bracket_found_in_direct_final_target_patterns':False},'scope':'Finite source and retained source metadata only. Tiny identifier-only binary-pattern checker; no Rocq parser, compiler, kernel, production entrypoint, native artifact, or runtime execution. No claim about subsequent proof obligations.','compiler_checked':False,'proof_acceptance':False,'full_port_complete':False}
path=O/'checks.json'
with path.open('x') as out: json.dump(result,out,indent=2,sort_keys=True);out.write('\n')
print(json.dumps({'passed':True,'check_count':len(checks),'checks_path':str(path),'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'bytes':path.stat().st_size,'candidate_sha256':hashlib.sha256(b).hexdigest(),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
