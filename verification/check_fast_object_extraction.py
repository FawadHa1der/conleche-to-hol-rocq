#!/usr/bin/env python3
"""Validate every currently ported direct Fast object loop against its source.

This checks a fixed source grammar (including all errors and branch ordering),
then mechanically emits the corresponding Rocq implementation body. It compares
syntax modulo whitespace and a local qualification/unused binder renaming only.
Proofs and the generic slot/list composition machinery are not source aliases.
"""
from pathlib import Path
import hashlib,json,re
REPO=Path(__file__).resolve().parents[2]
ROCq=REPO/'port/rocq'
FAST_PATH=REPO/'upstream-con-leche/ConLeche/Frontend/Scan/Fast.lean'
FAST=FAST_PATH.read_text()
CONFIG={
 'StrName':('NameRec','.str pre s','NRStr pre s'),
 'NumName':('NameRec','.num pre n','NRNum pre n'),
 'AppExpr':('ExprRec','.app fn arg','ERApp fn arg'),
 'LamExpr':('ExprRec','.lam ty bd','ERLam ty bd'),
 'ForallExpr':('ExprRec','.forallE ty bd','ERForall ty bd'),
 'LetExpr':('ExprRec','.letE ty vl bd','ERLet ty vl bd'),
 'ConstExpr':('ExprRec','.const nm us','ERConst nm us'),
 'ProjExpr':('ExprRec','.proj tn ix st','ERProj tn ix st'),
 'Rule':('RuleRec','⟨ct, nf, rhs⟩','mkRuleRec ct nf rhs'),
 'IndCtor':('IndCtorRec','⟨⟨nm, lps, ty⟩, isUns, nF, nP, ci, ind⟩','mkIndCtorRec(mkCVRec nm lps ty)isUns nF nP ci ind'),
 'IndType':('IndTypeRec','⟨⟨nm, lps, ty⟩, ctors, isRec, isRefl, isUns, nIdx, nNest, nP⟩','mkIndTypeRec(mkCVRec nm lps ty)ctors isRec isRefl isUns nIdx nNest nP'),
 'IndRec':('IndRecRec','⟨⟨nm, lps, ty⟩, isUns, kf, nIdx, nMin, nMot, nP, rules⟩','mkIndRecRec(mkCVRec nm lps ty)isUns kf nIdx nMin nMot nP rules'),
}
READERS={
 'scanNatList':('ScanCursorNatList.scanNatList','ScanCursorNatListWord.scanNatList width'),
 'scanBool':('ScanCursorResult.scanBool','ScanCursorBoolWord.scanBool width'),
 'scanString':('ScanFastString.scanString','ScanFastStringWord.scanString width'),
 'scanRules':('ScanCursorRuleList.scanRules','ScanCursorRuleListWord.scanRules width'),
}
def norm(s):return ' '.join(s.split())
def compact(s):return re.sub(r'\s+','',s)
def coqtype(t):return t.replace('Option','option').replace('List','list').replace('Bool','bool').replace('Nat','nat').replace('String','Bytes')
def parse_source(name):
 typ,result,cons=CONFIG[name]
 source=FAST[FAST.index('def scan'+name+'Loop '):];source=source[:source.index('termination_by')]
 header,body=source.split(':=',1)
 params=re.findall(r'\((\w+) : (Bool|List \w+|Nat|Option Nat|String)\)',header)[1:]
 ns=' '.join(n for n,t in params)
 expected_header=f'def scan{name}Loop (b : @& ByteArray) (i : USize) (wantMember : Bool) (seen : UInt32) '+' '.join(f'({n} : {t})'for n,t in params)+f' : ScanRes {typ}'
 assert norm(header)==norm(expected_header),(name,'header/types')
 req=int(re.search(r'\(seen &&& (\d+)\) != \1',body)[1])
 expected_prefix=f'''if h : i < b.usize then let c := b.uget i (usizeInBounds b i h)
 if isWs c then scan{name}Loop b (i + 1) wantMember seen {ns}
 else if c == 125 then
 if wantMember && seen != 0 then .err ⟨i.toNat, .expectedKey⟩
 else if (seen &&& {req}) != {req} then .err ⟨i.toNat, .missingKey⟩
 else .ok ({result}) (i + 1)
 else if c == 44 then if wantMember then .err ⟨i.toNat, .expectedKey⟩
 else scan{name}Loop b (i + 1) true seen {ns}
 else if c == 34 then if !wantMember then .err ⟨i.toNat, .expectedComma⟩
 else let ke := keyEnd b (i + 1) let v := valueAt b i ke
 if ke == 0 then .err ⟨i.toNat, .expectedKey⟩
 else if v == i then .err ⟨i.toNat, .expectedColon⟩
 else match keyAt b i (ke - (i + 1)) with'''
 prefix,branches=body.split('        | .',1)
 assert norm(prefix)==norm(expected_prefix),(name,'outer control grammar')
 chunks=re.split(r'        \| \.(k\w+) =>','        | .'+branches)[1:];info=[]
 for key,tail in zip(chunks[::2],chunks[1::2]):
  if '        | _ =>'in tail:
   tail,footer=tail.split('        | _ =>',1)
   assert norm(footer)==norm('.err ⟨i.toNat, .unknownKey⟩ else .err ⟨i.toNat, .expectedComma⟩ else .err ⟨i.toNat, .expectedComma⟩'),(name,'default')
  bit=int(re.search(r'\(seen &&& (\d+)\)',tail)[1])
  args=norm(re.search(r'scan'+name+r'Loop b e false \(seen \|\|\| '+str(bit)+r'\)\s*(.*?)\s*else \.err',tail,re.S)[1])
  common=f'if (seen &&& {bit}) != 0 then .err ⟨i.toNat, .duplicateKey⟩ else '
  recur=f'if _hj : i < e then scan{name}Loop b e false (seen ||| {bit}) {args} else .err ⟨i.toNat, .noProgress⟩'
  if 'let e := numEnd b v'in tail:
   reader='numEnd';x=None;expected=common+'let e := numEnd b v if e == v then .err ⟨v.toNat, .expectedNat⟩ else '+recur
  elif 'let e := scanBinderInfo b v'in tail:
   reader='scanBinderInfo';x=None;expected=common+'let e := scanBinderInfo b v if e == 0 then .err ⟨v.toNat, .badBinderInfo⟩ else '+recur
  else:
   reader=re.search(r'match (\w+) b v with',tail)[1];assert reader in READERS
   x=re.search(r'\| \.ok (\w+) e =>',tail)[1]
   expected=common+f'match {reader} b v with | .err err => .err err | .ok {x} e => '+recur
  assert norm(tail)==norm(expected),(name,key,'reader/progress/update grammar')
  info.append((key,bit,reader,x,args.replace('some','Some').replace('readNatAt','ScanCursorWord.readNatAt')))
 wrapper=FAST[FAST.index('def scan'+name+' ('):];wrapper=wrapper[:wrapper.index('\ndef ')]
 # Documentation between definitions is not part of the wrapper expression.
 wrapper=wrapper.split('/-')[0].strip()
 init=norm(re.search(r'scan'+name+r'Loop b \(i \+ 1\) true 0 (.*?)\s*else \.err',wrapper,re.S)[1])
 expected=f'def scan{name} (b : @& ByteArray) (i : USize) : ScanRes {typ} := if byteAt b i == 123 then scan{name}Loop b (i + 1) true 0 {init} else .err ⟨i.toNat, .expectedObject⟩'
 assert norm(wrapper)==norm(expected),(name,'entry control')
 return {'type':typ,'constructor':cons,'params':params,'names':ns,'required':req,'branches':info,'initial':init.replace('none','None').replace('""','[]'),'source':source,'wrapper_source':wrapper}
def implementation(name,word,spec):
 ns=spec['names'];req=spec['required'];cons=spec['constructor']
 la='width fuel'if word else 'fuel';step='((i+1)mod width)'if word else '(S i)';ip='((i+1)mod width)'if word else '(i+1)'
 val='ScanCursorValue.valueAtWord width'if word else 'ScanCursorValue.valueAt'
 key='ScanFastKeyWord.keyAt width b i(ScanCursorNumNameWord.sub width ke'+ip+')'if word else 'ScanFastKey.keyAt b i(ke-(i+1))'
 s=f'''match fuel with |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
 if Scan.isWs c then loopFuel {la} b{step}wantMember seen {ns}
 else if c=?125 then if wantMember&&negb(seen=?0)then Failure expectedKey i
 else if negb(Nat.land seen {req}=?{req})then Failure missingKey i else Success({cons}){step}
 else if c=?44 then if wantMember then Failure expectedKey i else loopFuel {la} b{step}true seen {ns}
 else if c=?34 then if negb wantMember then Failure expectedComma i else
 let ke:=ScanCursorKey.keyEnd b{ip}in let v:={val} b i ke in
 if ke=?0 then Failure expectedKey i else if v=?i then Failure expectedColon i else match {key}with
'''
 for k,bit,reader,x,args in spec['branches']:
  mask=f'(ScanCursorNumNameWord.u32(Nat.lor seen {bit}))'if word else f'(Nat.lor seen {bit})'
  recur=f'if i<?e then loopFuel {la} b e false{mask} {args} else Failure noProgress i'
  s+=f'|{k}=>if negb(Nat.land seen {bit}=?0)then Failure duplicateKey i else '
  if reader=='numEnd':s+='let e:=ScanCursorNumber.numEnd b v in if e=?v then Failure expectedNat v else '+recur
  elif reader=='scanBinderInfo':s+='let e:='+('ScanCursorBinderInfo.scanBinderInfoWord width'if word else 'ScanCursorBinderInfo.scanBinderInfo')+' b v in if e=?0 then Failure badBinderInfo v else '+recur
  else:s+=f'match {READERS[reader][int(word)]} b v with |Failure tag position=>Failure tag position |Success {x} e=>'+recur+' end'
 s+='|_=>Failure unknownKey i end else Failure expectedComma i else Failure expectedComma i end'
 return s

def check():
 report=[]
 for name in CONFIG:
  spec=parse_source(name)
  for word in [False,True]:
   mod='ScanCursor'+name+('Word'if word else '');text=(ROCq/(mod+'.v')).read_text()
   decl=text[text.index('Fixpoint loopFuel'):];decl=decl[:decl.index('\nDefinition ')]
   header,body=decl.split(':=',1);body=body.rstrip().removesuffix('.')
   actual=[]
   for variables,typ in re.findall(r'\(([^():]+):([^()]*)\)',header):
    actual.extend((x,compact(typ))for x in variables.split())
   expected=([('width','nat')]if word else [])+[('fuel','nat'),('b','Bytes'),('i','nat'),('wantMember','bool'),('seen','nat')]+[(n,compact(coqtype(t)))for n,t in spec['params']]
   assert actual==expected,(mod,'parameter types/order',actual,expected)
   assert compact(header.rsplit(':',1)[1])=='Result'+spec['type'],(mod,'result type')
   wanted=implementation(name,word,spec)
   # The early numeric-name module locally declares the same arithmetic helpers.
   if name=='NumName'and word:
    body=re.sub(r'\bsub\b','ScanCursorNumNameWord.sub',body);body=re.sub(r'\bu32\b','ScanCursorNumNameWord.u32',body)
   # Alpha-renaming of a discarded result has no effect on control or values.
   body=body.replace('_x','x');wanted=wanted.replace('_x','x')
   assert compact(body)==compact(wanted),(mod,'direct body differs from exact source transcription')
   for wrapper in [f'scan{name}Loop',f'scan{name}']:
    definition=text[text.index('Definition '+wrapper+'('):];definition=definition[:definition.index('.\n')]
    expr=definition.split(':=',1)[1]
    if wrapper.endswith('Loop'):expected_expr=f"loopFuel {'width 'if word else ''}(length b-i)b i wantMember seen {spec['names']}"
    else:expected_expr=f"if ScanCursor.byteAt b i=?123 then scan{name}Loop {'width 'if word else ''}b{ '((i+1)mod width)'if word else '(S i)'}true 0 {spec['initial']} else Failure expectedObject i"
    assert compact(expr)==compact(expected_expr),(mod,wrapper,'entry defaults/control')
   report.append({'module':mod,'branches':len(spec['branches']),'required_mask':spec['required'],'source_sha256':hashlib.sha256(spec['source'].encode()).hexdigest(),'definition_sha256':hashlib.sha256(compact(wanted).encode()).hexdigest(),'file_sha256':hashlib.sha256(text.encode()).hexdigest()})
 return {'status':'PASS','pinned_fast_sha256':hashlib.sha256(FAST.encode()).hexdigest(),'modules':report,'scope':'Concrete direct object implementations only. Generic slot/list theorem modules are composition machinery and intentionally have no separate source-definition claim. Syntax compared modulo whitespace, local numeric-name arithmetic qualification, and unused result binder renaming. No branch or value-expression normalization is assumed.'}
if __name__=='__main__':print(json.dumps(check(),indent=2))
