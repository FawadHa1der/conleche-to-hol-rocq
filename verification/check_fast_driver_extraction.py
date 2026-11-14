#!/usr/bin/env python3
"""Check the pinned source driver control against its explicit Rocq transcription.

The full source equations below preserve every guard, result order and state
update. Kernel proofs separately discharge measured-fuel irrelevance, modular
scanner refinement, carry locality and successful chunk partition equivalence.
This does not claim native extern linkage or equality of auxiliary error tails.
"""
from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parents[2]
source_path=ROOT/'upstream-con-leche/ConLeche/Frontend/ExportC.lean'
fast_path=ROOT/'upstream-con-leche/ConLeche/Frontend/Scan/Fast.lean'
source=source_path.read_text();fast=fast_path.read_text()
norm=lambda s:' '.join(s.split())
compact=lambda s:re.sub(r'\s+','',s)
sha=lambda b:hashlib.sha256(b).hexdigest()
def lean(src,name):
 s=src[src.index('def '+name+' '):]
 stops=[p for marker in ['\n/--','\nend ConLeche','termination_by']if(p:=s.find(marker))>=0]
 s=s[:min(stops)] if stops else s
 return re.sub(r'--[^\n]*','',s).strip()
expected={
'applyFinalLine':'''def applyFinalLine (st : StateD) (b : @& ByteArray) (i : USize) (lineNo : Nat) : Except (CheckError × Nat) StateD :=
 match scanLineSpec b i with
 | .err e => .error (.internal (ScanErr.render ⟨e.offset - i.toNat, e.what⟩), lineNo)
 | .ok r _ => match applyLine st r with
 | .error msg => .error (.internal msg, lineNo)
 | .ok (.inr v) => .error (v.toError, lineNo)
 | .ok (.inl st) => .ok st''',
'feedChunk':'''def feedChunk (st : StateD) (b : @& ByteArray) (i : USize) (lineNo : Nat) : Except (CheckError × Nat) (StateD × Nat × USize) :=
 if _h : i < b.usize then match scanLineSpec b i with
 | .err e => if newlineFrom b i then .error (.internal (ScanErr.render ⟨e.offset - i.toNat, e.what⟩), lineNo + 1)
 else .ok (st, lineNo, i)
 | .ok r j => if j == 0 then .ok (st, lineNo, i) else match applyLine st r with
 | .error msg => .error (.internal msg, lineNo + 1)
 | .ok (.inr v) => .error (v.toError, lineNo + 1)
 | .ok (.inl st) => if _hj : i < j then feedChunk st b j (lineNo + 1)
 else .error (.internal "the line scanner made no progress", lineNo + 1)
 else .ok (st, lineNo, i)''',
'parseBytes':'''def parseBytes (b : ByteArray) : Except (CheckError × Nat) ParseResultD := do
 if b.size ≥ USize.size then throw sizeError
 let (st, lineNo, tail) ← feedChunk .init b 0 0
 if tail < b.usize then let st ← applyFinalLine st b tail (lineNo + 1)
 return .ofState st else return .ofState st''',
'chunkStep':'''def chunkStep (st : StateD) (carry : ByteArray) (lineNo total : Nat) (buf0 : ByteArray) :
 Except (CheckError × Nat) (StateD × ByteArray × Nat × Nat) :=
 if total + buf0.size ≥ USize.size then .error sizeError else
 let buf := if carry.isEmpty then buf0 else carry ++ buf0
 match feedChunk st buf 0 lineNo with | .error e => .error e
 | .ok (st, lineNo, tail) => .ok (st, buf.extract tail.toNat buf.size, lineNo, total + buf0.size)''',
'chunkFinish':'''def chunkFinish (st : StateD) (carry : ByteArray) (lineNo : Nat) : Except (CheckError × Nat) ParseResultD :=
 if carry.isEmpty then .ok (.ofState st) else match applyFinalLine st carry 0 (lineNo + 1) with
 | .error e => .error e | .ok st => .ok (.ofState st)''',
'parseChunks':'''def parseChunks (chunks : List ByteArray) : Except (CheckError × Nat) ParseResultD :=
 go .init .empty 0 0 chunks where
 go (st : StateD) (carry : ByteArray) (lineNo total : Nat) : List ByteArray → Except (CheckError × Nat) ParseResultD
 | [] => chunkFinish st carry lineNo
 | c :: cs => match chunkStep st carry lineNo total c with
 | .error e => .error e | .ok (st, carry, lineNo, total) => go st carry lineNo total cs'''}
source_report=[]
for name,wanted in expected.items():
 actual=lean(source,name);assert norm(actual)==norm(wanted),(name,'complete source control equation')
 source_report.append({'function':name,'sha256':sha(actual.encode()),'source':actual})
newline='''def newlineFrom (b : @& ByteArray) (i : USize) : Bool :=
 if h : i < b.usize then b.uget i (usizeInBounds b i h) == 10 || newlineFrom b (i + 1) else false'''
assert norm(lean(fast,'newlineFrom'))==norm(newline),'exact newlineFrom operation order'
# Paired source equation and concrete driver definitions, independent of proofs.
path=ROOT/'port/rocq/ExportFastDriver.v';port=path.read_text()
def block(name,nextname):
 return port[port.index(name):port.index(nextname)].strip()
paired={
('Definition scanError','Fixpoint feedFuel'):'''Definition scanError(b:Bytes)(i number:nat)(tag:ErrTag)(position:nat):ExportLocated.Failure:=
 ExportLocated.Located number(Some(position-i))(ExportC.ScanFailure tag(skipn position b)).
Definition applyRecord(st:StateD)(number:nat)(record:LineRec):ExportLocated.Result StateD:=
 match ExportC.applyLine st record with |inl reason=>inl(ExportLocated.Located number None reason)|inr next=>inr next end.
Definition applyFinalLine(width:nat)(st:StateD)(b:Bytes)(i number:nat):ExportLocated.Result StateD:=
 match ScanFastLine.scanLineFwd width b i with |Failure tag position=>inl(scanError b i number tag position)|Success record _=>applyRecord st number record end.''',
('Theorem feed_source','Proof.\n intros width st b i number;unfold feedChunk'):'''Theorem feed_source:forall width st b i number,
 feedChunk width st b i number=
 if i<?length b then match ScanFastLine.scanLineFwd width b i with
 |Failure tag position=>if ScanFastNewline.newlineFrom width b i then inl(scanError b i(S number)tag position)else inr(st,number,i)
 |Success record j=>if j=?0 then inr(st,number,i)else match applyRecord st(S number)record with
 |inl reason=>inl reason|inr next=>if i<?j then feedChunk width next b j(S number)
 else inl(ExportLocated.Located(S number)None(ExportC.ScanFailure noProgress(skipn i b)))end end
 else inr(st,number,i).''',
('Definition finishChunk','Theorem feedFuel_irrelevant'):'''Definition finishChunk width b(r:ExportLocated.Result(StateD*nat*nat)):ExportLocated.Result StateD:=
 match r with |inl reason=>inl reason|inr((st,number),tail)=>if tail<?length b then applyFinalLine width st b tail(S number)else inr st end.
Definition parseBytesAt width b:ExportLocated.Result StateD:=
 if width<=?length b then inl ExportLocated.SizeFailure else finishChunk width b(feedChunk width StateD_init b 0 0).
Definition chunkStep width st carry number total(buffer:Bytes):ExportLocated.Result(StateD*Bytes*nat*nat):=
 if width<=?total+length buffer then inl ExportLocated.SizeFailure else
 let b:=match carry with []=>buffer|_=>carry++buffer end in
 match feedChunk width st b 0 number with |inl reason=>inl reason|inr((next,lineNo),tail)=>inr(next,skipn tail b,lineNo,total+length buffer)end.
Definition chunkFinish width st carry number:ExportLocated.Result StateD:=
 match carry with []=>inr st|_=>applyFinalLine width st carry 0(S number)end.
Fixpoint chunks width st carry number total(input:list Bytes):ExportLocated.Result StateD:=
 match input with |[]=>chunkFinish width st carry number
 |buffer::rest=>match chunkStep width st carry number total buffer with
 |inl reason=>inl reason|inr(((next,tail),lineNo),sum)=>chunks width next tail lineNo sum rest end end.
Definition parseChunksAt width input:=chunks width StateD_init[]0 0 input.
Definition parseBytes:=parseBytesAt ExportLocated.addressSpace.
Definition parseChunks:=parseChunksAt ExportLocated.addressSpace.'''}
port_report=[]
for (start,end),wanted in paired.items():
 actual=block(start,end);assert compact(actual)==compact(wanted),(start,'full paired driver equation')
 port_report.append({'start':start,'sha256':sha(actual.encode())})
np=ROOT/'port/rocq/ScanFastNewline.v';ntext=np.read_text();actual=ntext[ntext.index('Fixpoint loop'):ntext.index('Theorem loop_refines')]
wanted='''Fixpoint loop(width fuel:nat)(b:Bytes)(i:nat):bool:=match fuel with
 |0=>false|S fuel=>if i<?length b then
 (ScanCursor.byteAt b i=?10)||loop width fuel b((i+1)mod width)else false end.
Definition newlineFrom width b i:=loop width(length b-i)b i.'''
assert compact(actual)==compact(wanted),'direct modular newlineFrom'
diagnostic=ROOT/'port/rocq/ExportFastDiagnostic.v';dtext=diagnostic.read_text()
actual=dtext[dtext.index('Definition render'):dtext.index('Theorem progress')]
wanted='''Definition render(e:ExportLocated.Failure):option ExportDiagnosticRender.Diagnostic:=
 match e with |ExportLocated.Located n None(ExportC.ScanFailure ScanTypes.noProgress _)=>
 Some(ExportDiagnosticRender.mkDiagnostic ExportLocated.Internal
 (ScanTypes.bytes("the line scanner made no progress"%string))n)
 |_=>ExportDiagnosticRender.render e end.'''
assert compact(actual)==compact(wanted),'exact distinct driver progress literal'
print(json.dumps({'status':'PASS','source_files':{str(source_path.relative_to(ROOT)):sha(source_path.read_bytes()),str(fast_path.relative_to(ROOT)):sha(fast_path.read_bytes())},'source_functions':source_report,'paired_driver_equations':port_report,'checked_files':{str(p.relative_to(ROOT/'port')):sha(p.read_bytes())for p in [path,np,diagnostic]},'scope':'Complete source guards, branch/result order, carry extraction and cumulative-count updates checked against explicit paired equations. ScanFastLine is the proved direct modular reader; ExportC.applyLine retains existing reconstructed failure classes. StateD carries source ofState declarations plus internal tables. Kernel proofs establish measured recursion and successful byte/chunk equivalence; native extern linkage and full diagnostic outcome equality are not claimed.'},indent=2))
