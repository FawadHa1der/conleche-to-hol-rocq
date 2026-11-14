#!/usr/bin/env python3
"""Check complete source grammar and paired direct natural/modular line loops.

Checks every source outer guard, result/error, grouped key dispatch, child-reader
selection, state update and progress branch. The paired syntax file is an
explicit reviewed translation, not read from the implementation under test.
"""
from pathlib import Path
import hashlib,json,re
from fast_line_transcription import NATURAL,word,library
REPO=Path(__file__).resolve().parents[2]
FAST=REPO/'upstream-con-leche/ConLeche/Frontend/Scan/Fast.lean'
source=FAST.read_text()
norm=lambda s:' '.join(s.split())
compact=lambda s:re.sub(r'\s+','',s)
sha=lambda b:hashlib.sha256(b).hexdigest()
run=source[source.index('def scanLineLoop '):];run=run[:run.index('termination_by')]
header,body=run.split(':=',1)
assert norm(header)==norm('def scanLineLoop (b : @& ByteArray) (i : USize) (wantMember : Bool) (idxKind : UInt8) (idx : Nat) (pl : LinePayload) : ScanRes LineRec')
prefix,branches=body.split('          | .',1)
expected_prefix='''if h : i < b.usize then let c := b.uget i (usizeInBounds b i h)
 if isWs c then scanLineLoop b (i + 1) wantMember idxKind idx pl
 else if c == 125 then if wantMember && (idxKind != 0 || !pl.isAbsent) then .err ⟨i.toNat, .expectedKey⟩
 else match pl, idxKind with
 | .name r, 1 => .ok (.name idx r) (i + 1)
 | .level r, 2 => .ok (.level idx r) (i + 1)
 | .expr r, 3 => .ok (.expr idx r) (i + 1)
 | .decl d, 0 => .ok (.decl d) (i + 1)
 | .header, 0 => .ok .header (i + 1)
 | .absent, _ => .err ⟨i.toNat, .missingKey⟩ | _, _ => .err ⟨i.toNat, .mixedKeys⟩
 else if c == 44 then if wantMember then .err ⟨i.toNat, .expectedKey⟩
 else scanLineLoop b (i + 1) true idxKind idx pl
 else if c == 34 then if !wantMember then .err ⟨i.toNat, .expectedComma⟩
 else let ke := keyEnd b (i + 1) let v := valueAt b i ke
 if ke == 0 then .err ⟨i.toNat, .expectedKey⟩ else if v == i then .err ⟨i.toNat, .expectedColon⟩
 else let k := keyAt b i (ke - (i + 1)) match k with'''
assert norm(prefix)==norm(expected_prefix),'line outer control and close result'
chunks=re.split(r'(?m)^          \| (.*?) =>\n','          | .'+branches)[1:]
groups=[(tuple(re.findall(r'\.([A-Za-z0-9]+)',keys)),tail)for keys,tail in zip(chunks[::2],chunks[1::2])]
expected_keys=[('kIn','kIl','kIe'),('kBvar','kSort','kSucc','kParam'),('kMax','kImax'),('kStr','kNum'),('kApp','kLam','kForallE','kLetE','kConst','kProj'),('kNatVal',),('kStrVal',),('kAxiom','kDef','kThm','kOpaque','kQuot','kInductive'),('kMeta',)]
assert [g[0]for g in groups]==expected_keys,'exact grouped source key order'
duplicate='if !pl.isAbsent then .err ⟨i.toNat, .duplicateKey⟩ else '
progress=lambda payload:f'if _hj : i < e then scanLineLoop b e false idxKind idx {payload} else .err ⟨i.toNat, .noProgress⟩'
expected=[]
expected.append('''if idxKind != 0 then .err ⟨i.toNat, .duplicateKey⟩ else
 let e := numEnd b v if e == v then .err ⟨v.toNat, .expectedNat⟩
 else if _hj : i < e then scanLineLoop b e false
 (match k with | .kIn => 1 | .kIl => 2 | _ => 3) (readNatAt b v e) pl
 else .err ⟨i.toNat, .noProgress⟩''')
expected.append(duplicate+'''let e := numEnd b v if e == v then .err ⟨v.toNat, .expectedNat⟩
 else if _hj : i < e then let n := readNatAt b v e
 scanLineLoop b e false idxKind idx
 (match k with | .kBvar => .expr (.bvar n) | .kSort => .expr (.sort n)
 | .kSucc => .level (.succ n) | _ => .level (.param n)) else .err ⟨i.toNat, .noProgress⟩''')
expected.append(duplicate+'''match scanNatList b v with | .err err => .err err
 | .ok us e => match us with | [a, d] => '''+progress('(match k with | .kMax => .level (.max a d) | _ => .level (.imax a d))')+''' | _ => .err ⟨v.toNat, .expectedList⟩''')
def reader(read,binder,payload):return duplicate+f'match {read} with | .err err => .err err | .ok {binder} e => '+progress(payload)
expected.append(reader('(match k with | .kStr => scanStrName b v | _ => scanNumName b v)','r','(.name r)'))
expected.append(reader('(match k with | .kApp => scanAppExpr b v | .kLam => scanLamExpr b v | .kForallE => scanForallExpr b v | .kLetE => scanLetExpr b v | .kConst => scanConstExpr b v | _ => scanProjExpr b v)','r','(.expr r)'))
expected.append(reader('scanQuotedNat b v','n','(.expr (.natVal n))'))
expected.append(reader('scanString b v','str','(.expr (.strVal str))'))
expected.append(reader('(match k with | .kAxiom => scanAxiomDecl b v | .kDef => scanDefDecl b v | .kThm => scanThmDecl b v | .kOpaque => scanOpaqueDecl b v | .kQuot => scanQuotDecl b v | _ => scanIndDecl b v)','d','(.decl d)'))
expected.append(duplicate+'''if byteAt b v != 123 then .err ⟨v.toNat, .expectedObject⟩ else
 let e := skipBraced b (v + 1) 0 if e == 0 then .err ⟨v.toNat, .expectedObject⟩
 else '''+progress('.header')+''' | _ => .err ⟨i.toNat, .unknownKey⟩
 else .err ⟨i.toNat, .expectedComma⟩ else .err ⟨i.toNat, .expectedComma⟩''')
for (keys,actual),wanted in zip(groups,expected):assert norm(actual)==norm(wanted),(keys,'reader/control/update')
report=[]
for mod,wanted in [('ScanFastLineLoop',NATURAL),('ScanFastLineLoopWord',word()),('ScanFastLibraryLineLoop',library())]:
 path=REPO/'port/rocq'/(mod+'.v');text=path.read_text();impl=text[text.index('Fixpoint loopFuel'):text.index('Theorem loop')]
 assert compact(impl)==compact(wanted),(mod,'full paired definition, types, arithmetic and wrapper')
 report.append({'module':mod,'sha256':sha(path.read_bytes()),'definition_sha256':sha(impl.encode())})
# Only the proved pure string primitive changes in the two nested object copies.
for name in ['StrName','DefDecl']:
 old=(REPO/'port/rocq'/('ScanCursor'+name+'Word.v')).read_text();newp=REPO/'port/rocq'/('ScanFastLibrary'+name+'.v');new=newp.read_text()
 old=old[old.index('Fixpoint loopFuel'):old.index('Theorem loopFuel_refines')]
 new=new[new.index('Fixpoint loopFuel'):new.index('Theorem loopFuel_refines')]
 assert compact(new)==compact(old.replace('ScanFastStringWord.scanString','ScanFastLibraryString.scanString')),(name,'only exact concrete library replacement')
 report.append({'module':'ScanFastLibrary'+name,'sha256':sha(newp.read_bytes()),'definition_sha256':sha(new.encode())})

forward=source[source.index('def scanLineFwd '):];forward=forward[:forward.index('/--')].strip()
expected_forward_source="""def scanLineFwd (b : @& ByteArray) (i : USize) : ScanRes LineRec :=
 let s := skipWs b i if byteAt b s == 10 then .ok .blank (s + 1)
 else if b.usize ≤ s then .ok .blank 0
 else if byteAt b s != 123 then .err ⟨s.toNat, .expectedObject⟩ else
 match scanLineLoop b (s + 1) true 0 0 .absent with
 | .err e => .err e | .ok r j => let p := skipWs b j
 if byteAt b p == 10 then .ok r (p + 1) else if b.usize ≤ p then .ok r 0
 else .err ⟨p.toNat, .trailing⟩"""
assert norm(forward)==norm(expected_forward_source),'complete line forward source guards and sentinel'
forward_natural="""Definition scanLineFwd(b:Bytes)(i:nat):Result LineRec:=
 let s:=ScanCursor.skipWs b i in
 if ScanCursor.byteAt b s=?10 then Success LRBlank(s+1)
 else if length b<=?s then Success LRBlank 0
 else if negb(ScanCursor.byteAt b s=?123)then Failure expectedObject s else
 match ScanFastLineLoop.scanLineLoop b(s+1)true 0 0 LPAbsent with
 |Failure tag position=>Failure tag position
 |Success value j=>let p:=ScanCursor.skipWs b j in
 if ScanCursor.byteAt b p=?10 then Success value(p+1)
 else if length b<=?p then Success value 0 else Failure trailing p end."""
forward_word=forward_natural.replace('Definition scanLineFwd(b:Bytes)','Definition scanLineFwd(width:nat)(b:Bytes)').replace('ScanCursor.skipWs b','ScanCursorSkipWord.skipWs width b').replace('(s+1)','((s+1)mod width)').replace('(p+1)','((p+1)mod width)').replace('ScanFastLineLoop.scanLineLoop b','ScanFastLibraryLineLoop.scanLineLoop width b')
for mod,wanted in [('ScanFastLineNatural',forward_natural),('ScanFastLine',forward_word)]:
 path=REPO/'port/rocq'/(mod+'.v');text=path.read_text();actual=text[text.index('Definition scanLineFwd'):text.index('Theorem ')]
 assert compact(actual)==compact(wanted),(mod,'full source forward newline/sentinel/errors')
 report.append({'module':mod,'sha256':sha(path.read_bytes()),'definition_sha256':sha(actual.encode())})
skip=source[source.index('def skipWs '):];skip=skip[:skip.index('termination_by')]
assert norm(skip)==norm("""def skipWs (b : @& ByteArray) (i : USize) : USize :=
 if h : i < b.usize then if isWs (b.uget i (usizeInBounds b i h)) then skipWs b (i + 1) else i else i"""),'skipWs source guard and step'
path=REPO/'port/rocq/ScanCursorSkipWord.v';text=path.read_text();actual=text[text.index('Fixpoint skipFuel'):text.index('Theorem ')]
wanted="""Fixpoint skipFuel(width fuel:nat)(p:nat->bool)(b:Bytes)(i:nat):nat:=match fuel with
 |0=>i|S fuel=>if i<?length b then if p(ScanCursor.byteAt b i)then
 skipFuel width fuel p b((i+1)mod width)else i else i end.
 Definition skip width p b i:=skipFuel width(length b-i)p b i.
 Definition skipWs width:=skip width Scan.isWs."""
assert compact(actual)==compact(wanted),'skipWs paired source implementation'
report.append({'module':'ScanCursorSkipWord','sha256':sha(path.read_bytes()),'definition_sha256':sha(actual.encode())})
print(json.dumps({'status':'PASS','upstream_file_sha256':sha(FAST.read_bytes()),'source_function_sha256':sha(run.encode()),'forward_source_sha256':sha(forward.encode()),'skip_source_sha256':sha(skip.encode()),'source_groups':[list(x)for x in expected_keys],'checked_definitions':report,'scope':'Every source grouped branch and outer control validated, paired direct definitions compared modulo whitespace; concrete string object copies differ only by the proved pure-library implementation. Kernel refinement proofs are separately audited.'},indent=2))
