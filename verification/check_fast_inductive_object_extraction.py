#!/usr/bin/env python3
"""Check direct inductive object transcription against the pinned Fast source.

The accepted grammar fixes every outer branch, error tag/position, required
mask, duplicate test, reader, progress test, state update and default. The
checker regenerates only the direct definitions and compares exact bytes;
Rocq proofs are independently checked by the kernel.
"""
from pathlib import Path
import re,hashlib,json
repo=Path(__file__).resolve().parents[2]
root=repo/'port/rocq'
fast=(repo/'upstream-con-leche/ConLeche/Frontend/Scan/Fast.lean').read_text()
scan=(root/'Scan.v').read_text()
report=[]
configs=[('IndCtor','indCtorFields','IndCtorRec','mkIndCtorRec(mkCVRec nm lps ty)isUns nF nP ci ind'),('IndType','indTypeFields','IndTypeRec','mkIndTypeRec(mkCVRec nm lps ty)ctors isRec isRefl isUns nIdx nNest nP'),('IndRec','indRecFields','IndRecRec','mkIndRecRec(mkCVRec nm lps ty)isUns kf nIdx nMin nMot nP rules')]
reader_map={'scanNatList':'ScanCursorNatList.scanNatList','scanBool':'ScanCursorResult.scanBool','scanRules':'ScanCursorRuleList.scanRules'}
word_map={'scanNatList':'ScanCursorNatListWord.scanNatList width','scanBool':'ScanCursorBoolWord.scanBool width','scanRules':'ScanCursorRuleListWord.scanRules width'}
old_map={'naiveNat':'ScanCursorObjectReaders.natural','naiveNatList':reader_map['scanNatList'],'naiveBool':reader_map['scanBool'],'naiveRules':reader_map['scanRules']}
commonimports='''From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey ScanFastKeyWord ScanFastKeyWordProof
 ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorNumNameWord ScanCursorMask ScanCursorObject ScanCursorObjectReaders
 ScanCursorNatList ScanCursorNatListWord ScanCursorBoolWord ScanCursorRuleList ScanCursorRuleListWord'''
norm=lambda s:' '.join(s.split())
for name,old,typ,cons in configs:
 source=fast[fast.index('def scan'+name+'Loop '):];source=source[:source.index('termination_by')]
 header,body=source.split(':=',1)
 params=re.findall(r'\((\w+) : (Bool|List \w+|Nat|Option Nat)\)',header)[1:]
 # First Bool is wantMember; all remaining source state parameters are retained.
 names=[x for x,t in params];ns=' '.join(names)
 typemap=lambda t:t.replace('Option','option').replace('List','list').replace('Bool','bool').replace('Nat','nat')
 decl=''.join('('+x+':'+typemap(t)+')'for x,t in params)
 req=int(re.search(r'\(seen &&& (\d+)\) != \1',body)[1])
 result=re.search(r'else \.ok \((.+)\) \(i \+ 1\)',body)[1]
 expected_result={'IndCtor':'⟨⟨nm, lps, ty⟩, isUns, nF, nP, ci, ind⟩','IndType':'⟨⟨nm, lps, ty⟩, ctors, isRec, isRefl, isUns, nIdx, nNest, nP⟩','IndRec':'⟨⟨nm, lps, ty⟩, isUns, kf, nIdx, nMin, nMot, nP, rules⟩'}[name]
 assert norm(result)==norm(expected_result)
 expected_header=f"def scan{name}Loop (b : @& ByteArray) (i : USize) (wantMember : Bool) (seen : UInt32) "+' '.join(f'({x} : {t})'for x,t in params)+f' : ScanRes {typ}'
 assert norm(header)==norm(expected_header),(name,'parameter types/order')
 expected_prefix=f'''if h : i < b.usize then
 let c := b.uget i (usizeInBounds b i h)
 if isWs c then scan{name}Loop b (i + 1) wantMember seen {ns}
 else if c == 125 then
 if wantMember && seen != 0 then .err ⟨i.toNat, .expectedKey⟩
 else if (seen &&& {req}) != {req} then .err ⟨i.toNat, .missingKey⟩
 else .ok ({expected_result}) (i + 1)
 else if c == 44 then
 if wantMember then .err ⟨i.toNat, .expectedKey⟩
 else scan{name}Loop b (i + 1) true seen {ns}
 else if c == 34 then
 if !wantMember then .err ⟨i.toNat, .expectedComma⟩
 else let ke := keyEnd b (i + 1)
 let v := valueAt b i ke
 if ke == 0 then .err ⟨i.toNat, .expectedKey⟩
 else if v == i then .err ⟨i.toNat, .expectedColon⟩
 else match keyAt b i (ke - (i + 1)) with'''
 prefix,branches=body.split('        | .',1)
 assert norm(prefix)==norm(expected_prefix),(name,'control prefix')
 branches='        | .'+branches
 chunks=re.split(r'        \| \.(k\w+) =>',branches)[1:]
 info=[]
 for k,tail in zip(chunks[::2],chunks[1::2]):
  if '        | _ =>'in tail:
   tail,footer=tail.split('        | _ =>',1)
   assert norm(footer)==norm('.err ⟨i.toNat, .unknownKey⟩ else .err ⟨i.toNat, .expectedComma⟩ else .err ⟨i.toNat, .expectedComma⟩')
  bit=int(re.search(r'\(seen &&& (\d+)\)',tail)[1])
  rargs=re.search(r'scan'+name+r'Loop b e false \(seen \|\|\| '+str(bit)+r'\)\s*(.*?)\s*else \.err',tail,re.S)[1]
  rargs=norm(rargs)
  if 'let e := numEnd b v' in tail:
   reader='nat';x=None
   expected=f'''if (seen &&& {bit}) != 0 then .err ⟨i.toNat, .duplicateKey⟩ else
   let e := numEnd b v
   if e == v then .err ⟨v.toNat, .expectedNat⟩
   else if _hj : i < e then scan{name}Loop b e false (seen ||| {bit}) {rargs}
   else .err ⟨i.toNat, .noProgress⟩'''
  else:
   reader=re.search(r'match (\w+) b v with',tail)[1];assert reader in reader_map
   x=re.search(r'\| \.ok (\w+) e =>',tail)[1]
   expected=f'''if (seen &&& {bit}) != 0 then .err ⟨i.toNat, .duplicateKey⟩ else
   match {reader} b v with | .err err => .err err | .ok {x} e =>
   if _hj : i < e then scan{name}Loop b e false (seen ||| {bit}) {rargs}
   else .err ⟨i.toNat, .noProgress⟩'''
  assert norm(tail)==norm(expected),(name,k,'branch control')
  info.append((k,bit,reader,x,rargs.replace('some','Some').replace('readNatAt','ScanCursorWord.readNatAt')))
 wrapper=fast[fast.index('def scan'+name+' ('):];wrapper=wrapper[:wrapper.index('\ndef ')]
 init=norm(re.search(r'scan'+name+r'Loop b \(i \+ 1\) true 0 (.*?)\s*else \.err',wrapper,re.S)[1]).replace('none','None')
 expected_wrapper=f"def scan{name} (b : @& ByteArray) (i : USize) : ScanRes {typ} := if byteAt b i == 123 then scan{name}Loop b (i + 1) true 0 "+init.replace('None','none')+' else .err ⟨i.toNat, .expectedObject⟩'
 assert norm(wrapper)==norm(expected_wrapper),(name,'wrapper')
 # Exact existing reference field updates, composed with the proved indexed readers.
 fieldsrc=scan[scan.index('Definition '+old+' '):];fieldsrc=fieldsrc[:fieldsrc.index('Definition naive')]
 fs=fieldsrc[fieldsrc.index(':=match'):] if ':=match'in fieldsrc else fieldsrc[fieldsrc.index(':= match'):]
 fs=fs.replace(':= match',':=match')
 fs=fs[:fs.index('end.')+4]
 for a,b in old_map.items():fs=re.sub(r'\b'+a+r'\b',b,fs)
 fs=re.sub(r'\bslotOf\b','ScanCursorObject.slotOf',fs);fs=re.sub(r'\bslotDrop\b','ScanCursorObjectReaders.slotDrop',fs)
 fs=re.sub(r'\bset_\w+\b',lambda m:'Scan.'+m[0],fs)
 updates=sorted(set(re.findall(r'Scan\.set_\w+',fs)))
 projections='cvName cvLevelParams cvType ctorCV ctorIsUnsafe ctorNumFields ctorNumParams ctorCidx ctorInduct typeCV typeCtors typeIsRec typeIsReflexive typeIsUnsafe typeNumIndices typeNumNested typeNumParams recCV recIsUnsafe recK recNumIndices recNumMinors recNumMotives recNumParams recRules'
 initcons=cons
 # Replace source identifiers with their actual wrapper defaults, preserving parentheses.
 def split_args(s):return re.findall(r'\([^()]*\)|\[\]|\w+',s)
 vals=split_args(init);assert len(vals)==len(names),(name,vals,names)
 initcons=re.sub(r'\b('+ '|'.join(names)+r')\b',lambda m:vals[names.index(m[0])],initcons)
 for word in [False,True]:
  mod='ScanCursor'+name+('Word' if word else '')
  width='(width:nat)'if word else '';largs='width fuel'if word else 'fuel'
  step='((i+1)mod width)'if word else '(S i)';ip='((i+1)mod width)'if word else '(i+1)'
  value='ScanCursorValue.valueAtWord width'if word else 'ScanCursorValue.valueAt'
  key='ScanFastKeyWord.keyAt width b i(ScanCursorNumNameWord.sub width ke'+ip+')'if word else 'ScanFastKey.keyAt b i(ke-(i+1))'
  src=f'''(** Mechanically transcribed Fast.lean scan{name}Loop control and state
    updates. Each source branch is checked against the accepted extraction grammar. *)
{commonimports}{(' ScanCursor'+name)if word else ''}.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module {mod}.
Fixpoint loopFuel{width}(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat){decl}:Result {typ}:=
 match fuel with
 |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel {largs} b{step}wantMember seen {ns}
   else if c=?125 then
     if wantMember&&negb(seen=?0)then Failure expectedKey i
     else if negb(Nat.land seen {req}=?{req})then Failure missingKey i
     else Success({cons}){step}
   else if c=?44 then
     if wantMember then Failure expectedKey i else loopFuel {largs} b{step}true seen {ns}
   else if c=?34 then
     if negb wantMember then Failure expectedComma i else
     let ke:=ScanCursorKey.keyEnd b{ip}in let v:={value} b i ke in
     if ke=?0 then Failure expectedKey i else if v=?i then Failure expectedColon i else
     match {key} with
'''
  for k,bit,reader,x,rargs in info:
   mask=f'(ScanCursorNumNameWord.u32(Nat.lor seen {bit}))'if word else f'(Nat.lor seen {bit})'
   recur=f'loopFuel {largs} b e false{mask} {rargs}'
   src+=f'     |{k}=>if negb(Nat.land seen {bit}=?0)then Failure duplicateKey i else\n'
   if reader=='nat':src+=f'''       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then {recur} else Failure noProgress i
'''
   else:src+=f'''       match {(word_map if word else reader_map)[reader]} b v with
       |Failure tag position=>Failure tag position
       |Success {x} e=>if i<?e then {recur} else Failure noProgress i end
'''
  src+=f'''     |_=>Failure unknownKey i end
   else Failure expectedComma i
   else Failure expectedComma i
 end.
Definition scan{name}Loop{width}(b:Bytes)(i:nat)(wantMember:bool)(seen:nat){decl}:Result {typ}:=
 loopFuel {'width 'if word else ''}(length b-i)b i wantMember seen {ns}.
Definition scan{name}{width}(b:Bytes)(i:nat):Result {typ}:=
 if ScanCursor.byteAt b i=?123 then scan{name}Loop {'width 'if word else ''}b{step}true 0 {init} else Failure expectedObject i.
'''
  actual=(root/(mod+'.v')).read_text()
  assert actual.startswith(src),(mod,'direct definitions differ from transcription')
  report.append({'module':mod,'branches':len(info),'required_mask':req,'source_sha256':hashlib.sha256(source.encode()).hexdigest(),'definition_sha256':hashlib.sha256(src.encode()).hexdigest(),'file_sha256':hashlib.sha256(actual.encode()).hexdigest()})
 # All actual record-list loops have the same fixed branch grammar, differing
 # only in the actual item reader and item type. Check both sides literally.
 def list_body(kind):
  text=fast[fast.index('def scan'+kind+'ListLoop '):]
  return text[:text.index('termination_by')]
 assert norm(list_body(name))==norm(list_body('Rule').replace('Rule',name)),(name,'list source')
 for suffix in ['', 'Word']:
  marker='Theorem loopFuel_refines:'if suffix else 'Theorem loop_spec:'
  expected=(root/('ScanCursorRuleList'+suffix+'.v')).read_text().split(marker)[0].replace('Rule',name)
  mod='ScanCursor'+name+'List'+suffix;actual=(root/(mod+'.v')).read_text()
  assert actual.startswith(expected),(mod,'list definitions differ')
  report.append({'module':mod,'source_sha256':hashlib.sha256(list_body(name).encode()).hexdigest(),'definition_sha256':hashlib.sha256(expected.encode()).hexdigest(),'file_sha256':hashlib.sha256(actual.encode()).hexdigest()})
print(json.dumps({'status':'PASS','pinned_fast_sha256':hashlib.sha256(fast.encode()).hexdigest(),'modules':report,'scope':'Exact direct object and list definitions, not the proof bodies. Source control grammar and all per-key readers/updates checked. Modular expression changes explicitly transcribed and separately proved equivalent in Rocq.'},indent=2))
