#!/usr/bin/env python3
"""Recheck direct source driver control and exact byte-list error semantics.

The kernel proofs supply cursor bounds and whole/chunk observable equality.
This check preserves the complete upstream equations and their port interfaces;
it does not assert native extern linkage or equality of auxiliary error suffixes.
"""
from pathlib import Path
import hashlib,json,re,subprocess,sys
ROOT=Path(__file__).resolve().parents[2]
PORT=ROOT/'port'
sha=lambda b:hashlib.sha256(b).hexdigest()
compact=lambda s:re.sub(r'\s+','',s)
driver=json.loads(subprocess.check_output([sys.executable,str(PORT/'verification/check_fast_driver_extraction.py')]))
assert driver['status']=='PASS'
source=ROOT/'upstream-con-leche/ConLeche/Verify/Frontend/Lines.lean'
s=source.read_text();actual=s[s.index('@[expose] def parseLines '):s.index('termination_by l.length')]
expected='''@[expose] def parseLines (st : StateD) (l : List UInt8) (lineNo : Nat) :
 Except (CheckError × Nat) StateD :=
 match naiveLine l with
 | .err e rest => .error (.internal (ScanErr.render ⟨l.length - rest.length, e⟩), lineNo + 1)
 | .ok (r, none) _ => match applyLine st r with
   | .error msg => .error (.internal msg, lineNo + 1)
   | .ok (.inr v) => .error (v.toError, lineNo + 1)
   | .ok (.inl st) => .ok st
 | .ok (r, some rest) _ => match applyLine st r with
   | .error msg => .error (.internal msg, lineNo + 1)
   | .ok (.inr v) => .error (v.toError, lineNo + 1)
   | .ok (.inl st) => if _h : rest.length < l.length then parseLines st rest (lineNo + 1)
     else .error (.internal "the line scanner made no progress", lineNo + 1)'''
assert compact(actual)==compact(expected),'complete source parseLines equation'
p=PORT/'rocq/ExportByteLines.v';ps=p.read_text();equation=ps[ps.index('Theorem source:'):ps.index('Proof.',ps.index('Theorem source:'))]
expected_port='''Theorem source:forall st input number,
 parseLines st input number=match Scan.naiveLine input with
 |err tag rest=>inl(scanError input(S number)tag rest)
 |ok(record,next) _=>match ExportFastDriver.applyRecord st(S number)record with
   |inl reason=>inl reason|inr st'=>match next with
     |None=>inr st'|Some rest=>if length rest<?length input then parseLines st' rest(S number)
       else inl(ExportLocated.Located(S number)None(ExportC.ScanFailure noProgress input))end end end.'''
assert compact(equation)==compact(expected_port),'source-shaped measured parser equation'
obs=PORT/'rocq/ExportFailureObservation.v';os=obs.read_text();erase=os[os.index('Definition failure'):os.index('Definition result')]
expected_erase='''Definition failure(reason:ExportLocated.Failure):ExportLocated.Failure:=match reason with
 |ExportLocated.Located number column(ExportC.ScanFailure tag _)=>
   ExportLocated.Located number column(ExportC.ScanFailure tag nil)
 |_=>reason end.'''
assert compact(erase)==compact(expected_erase),'erase auxiliary suffix only'
files=['ScanCursorBounds','ScanContainerBounds','ScanSpecialBounds','ScanObjectBounds','ScanFastErrorPosition','ExportFastFeedResult','ExportFailureObservation','ExportFastPrefixObservation','ExportFastOutcome','ExportFastOutcomeTests']
print(json.dumps({'status':'PASS','source_file':str(source.relative_to(ROOT)),'source_sha256':sha(source.read_bytes()),'source_parseLines':actual.strip(),'source_equation_sha256':sha(actual.encode()),'reference_equation_sha256':sha(equation.encode()),'driver_transcription_rechecked':driver,'proof_sources':{'rocq/'+m+'.v':sha((PORT/'rocq'/(m+'.v')).read_bytes())for m in files},'scope':'Actual scalar/object/line EOF bounds, exact same-buffer full outcomes, and suffix-erased chunk/source-byte outcomes. Total-byte bound is explicit for partition equality; cumulative guard and earlier-error precedence are retained independently. Source tag, line, column, error payload and rendering are preserved; auxiliary suffix equality and native extern linkage are not asserted.'},indent=2))
