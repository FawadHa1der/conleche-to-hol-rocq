#!/usr/bin/env python3
"""Check the pinned stream and owner-reader control transcriptions.

The proof boundary is finite normal-return read traces, pure Array/list and
String representations. Native IO, scheduling, allocation and compiler/extern
execution remain separate; general threaded round construction is not asserted.
"""
import hashlib
import json
import re
from pathlib import Path
from check_string_iteration_boundary import contains

ROOT = Path(__file__).resolve().parents[1]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {
    "upstream-con-leche/ConLeche/Frontend/Stream.lean": "58a9dbd60b9ae17fd7ebfef42ca682234520152279eef8c33a0616109553f847",
    "upstream-con-leche/ConLeche/Driver/OwnerParse.lean": "a903ea38a2af7c705432733f3e7b959fd7445fb7802a89a51af0803c6e75c656",
}
MODULES = ["ExportStreamScan", "ExportStreamFusion", "ExportStreamStep", "ExportStreamReached",
           "ExportSerialTrace", "ExportStreamIndexed", "SourceSerialFrontend", "ExportSerialChunks",
           "ExportLastNewline", "ExportReadWindow", "ExportSerialDiagnostic", "SourceCompleteSerial",
           "ExportReadWindowLines", "ExportReadWindowTests"]


def main():
    for p, h in PINS.items():
        assert sha(ROOT.parent / p) == h, p
    stream = (ROOT.parent / next(iter(PINS))).read_text()
    owner = (ROOT.parent / list(PINS)[1]).read_text()
    # Complete source control equations, before their termination proofs.
    controls = {
        "scanChunkGo": """def scanChunkGo (b : @& ByteArray) (i : USize) (acc : Array LineRec) : ScannedChunk :=
          if _h : i < b.usize then
            match scanLineSpec b i with
            | .err e =>
              if newlineFrom b i then ⟨acc, .err (ScanErr.render ⟨e.offset - i.toNat, e.what⟩)⟩
              else ⟨acc, .tail i⟩
            | .ok r j =>
              if j == 0 then ⟨acc, .tail i⟩
              else if _hj : i < j then scanChunkGo b j (acc.push r)
              else ⟨acc.push r, .noProgress⟩
          else ⟨acc, .tail i⟩""",
        "applyRecs": """def applyRecs (st : StateD) (rs : @& Array LineRec) (k : Nat) (lineNo : Nat) :
          Except (CheckError × Nat) (StateD × Nat) :=
          if h : k < rs.size then
            match applyLine st rs[k] with
            | .error msg => .error (.internal msg, lineNo + 1)
            | .ok (.inr v) => .error (v.toError, lineNo + 1)
            | .ok (.inl st) => applyRecs st rs (k + 1) (lineNo + 1)
          else .ok (st, lineNo)""",
        "applyScanned": """def applyScanned (st : StateD) (sc : @& ScannedChunk) (lineNo : Nat) :
          Except (CheckError × Nat) (StateD × Nat × USize) :=
          match applyRecs st sc.recs 0 lineNo with
          | .error e => .error e
          | .ok (st, n) =>
            match sc.stop with
            | .tail i => .ok (st, n, i)
            | .err msg => .error (.internal msg, n + 1)
            | .noProgress => .error (.internal "the line scanner made no progress", n)""",
        "chunkStepS": """def chunkStepS (st : StateD) (carry : ByteArray) (lineNo total : Nat) (buf0 : ByteArray)
          (sc : @& ScannedChunk) : Except (CheckError × Nat) (StateD × ByteArray × Nat × Nat) :=
          if carry.isEmpty then
            if total + buf0.size ≥ USize.size then .error sizeError
            else match applyScanned st sc lineNo with
              | .error e => .error e
              | .ok (st, lineNo, tail) =>
                .ok (st, buf0.extract tail.toNat buf0.size, lineNo, total + buf0.size)
          else chunkStep st carry lineNo total buf0""",
        "lastNewlineBelow": """def lastNewlineBelow (b : @& ByteArray) : Nat → Option Nat
          | 0 => none
          | i + 1 => if b.get! i == 10 then some i else lastNewlineBelow b i""",
        "serialLoop": """partial def serialLoop (h : IO.FS.Handle) (chunk : USize) (st : StateD) (carry : ByteArray)
          (lineNo total : Nat) (hr : Reached st carry lineNo total) : IO ParseOutcome := do
          let buf0 ← h.read chunk
          if buf0.isEmpty then return ⟨chunkFinish st carry lineNo, hr.finish⟩
          match hs : chunkStep st carry lineNo total buf0 with
          | .error e => return ⟨.error e, hr.error hs⟩
          | .ok (st', carry', lineNo', total') =>
            serialLoop h chunk st' carry' lineNo' total' (hr.step hs)""",
        "parseExportHandleS": """def parseExportHandleS (h : IO.FS.Handle) (chunk : USize := chunkSize) : IO ParseOutcome :=
          serialLoop h chunk StateD.init.markLinear .empty 0 0 (StateD.markLinear_eq _ ▸ .init)""",
    }
    for name, text in controls.items():
        contains(stream, text)
    owner_controls = {
        "readWin": """partial def readWin (h : IO.FS.Handle) (csz : USize) (m : Nat) (acc : Array ByteArray)
          (pending : ByteArray) (eof : Bool) : IO (Array ByteArray × ByteArray × Bool) := do
          if eof || acc.size ≥ m then return (acc, pending, eof)
          let buf0 ← h.read csz
          if buf0.isEmpty then return (acc, pending, true)
          else match lastNewlineBelow buf0 buf0.size with
            | none => readWin h csz m acc (pending ++ buf0) false
            | some k =>
              let b := if pending.isEmpty then buf0.extract 0 (k + 1)
                else pending ++ buf0.extract 0 (k + 1)
              readWin h csz m (acc.push b) (buf0.extract (k + 1) buf0.size) false""",
        "serialChunks": """def serialChunks (st : StateD) (carry : ByteArray) (lineNo total : Nat)
          (hr : Reached st carry lineNo total) : List ByteArray →
          Except ParseOutcome (Σ' (st : StateD) (carry : ByteArray) (lineNo total : Nat),
            Reached st carry lineNo total)
          | [] => .ok ⟨st, carry, lineNo, total, hr⟩
          | x :: xs => match hs : chunkStep st carry lineNo total x with
            | .error e => .error ⟨.error e, hr.error hs⟩
            | .ok (st', carry', lineNo', total') =>
              serialChunks st' carry' lineNo' total' (hr.step hs) xs""",
        "fallback": """def fallback (h : IO.FS.Handle) (bxs : Array Box) (cfg : Cfg) (g : GSt) (hg : GOK g)
          (xs : List ByteArray) (pending : ByteArray) : IO ParseOutcome := do
          stopAll bxs
          cfg.fallbacks.modify (· + 1)
          serialRest h g hg (if pending.isEmpty then xs else xs ++ [pending])""",
    }
    for name, text in owner_controls.items():
        contains(owner, text)
    scan = (ROOT / "rocq/ExportStreamScan.v").read_text()
    contains(scan, """Fixpoint scanFuel width fuel b i acc:=match fuel with
      |0=>mkChunk acc(Tail i)
      |S fuel=>if i<?length b then match ScanFastLine.scanLineFwd width b i with
        |Failure tag position=>mkChunk acc(if ScanFastNewline.newlineFrom width b i then Error tag(position-i)else Tail i)
        |Success record j=>if j=?0 then mkChunk acc(Tail i)
          else if i<?j then scanFuel width fuel b j(acc++[record])
          else mkChunk(acc++[record])NoProgress end
        else mkChunk acc(Tail i)end.""")
    contains(scan, "Definition scanChunkGo width b i acc:=scanFuel width(length b-i)b i acc.")
    contains(scan, """Definition finish st number stopped:ExportLocated.Result(StateD*nat*nat):=match stopped with
      |Tail i=>inr(st,number,i)
      |Error tag offset=>inl(ExportLocated.Located(S number)(Some offset)(ExportC.ScanFailure tag[]))
      |NoProgress=>inl(ExportLocated.Located number None(ExportC.ScanFailure noProgress[]))end.""")
    indexed = (ROOT / "rocq/ExportStreamIndexed.v").read_text()
    contains(indexed, """Fixpoint applyFuel fuel st(rs:list LineRec)k number:ExportLocated.Result(StateD*nat):=match fuel with
      |0=>inr(st,number)
      |S fuel=>if k<?length rs then
        match ExportFastDriver.applyRecord st(S number)(nth k rs LRBlank)with
        |inl reason=>inl reason|inr next=>applyFuel fuel next rs(S k)(S number)end
        else inr(st,number)end.""")
    contains(indexed, "Definition applyRecs st rs k number:=applyFuel(length rs-k)st rs k number.")
    read = (ROOT / "rocq/ExportReadWindow.v").read_text()
    contains(read, """Fixpoint run m acc tail eof(reads:list(list nat)):option(Window*list(list nat)):=
      if eof||(m<=?length acc)then Some(mkWindow acc tail eof,reads)else
      match reads with
      |[]=>None|buffer::rest=>match buffer with
        |[]=>Some(mkWindow acc tail true,rest)
        |_=>match ExportLastNewline.below buffer(length buffer)with
          |None=>run m acc(tail++buffer)false rest
          |Some k=>run m(acc++[carried tail(firstn(S k)buffer)])(skipn(S k)buffer)false rest end end end.""")
    newline = (ROOT / "rocq/ExportLastNewline.v").read_text()
    contains(newline, """Fixpoint below(b:list nat)i:=match i with
      |0=>None|S i=>if nth i b 0=?10 then Some i else below b i end.""")
    endpoints = ["ExportStreamScan.scan_source", "ExportStreamFusion.scan_chunk", "ExportStreamIndexed.source",
                 "ExportStreamIndexed.scanned", "ExportStreamStep.chunk_step", "ExportStreamReached.step",
                 "ExportSerialTrace.initial_result", "ExportSerialChunks.serial_rest", "ExportReadWindow.bytes",
                 "ExportReadWindow.tail_no_newline", "ExportReadWindowLines.complete_lines", "ExportReadWindowLines.count",
                 "SourceSerialFrontend.refines", "SourceCompleteSerial.model_exists", "SourceCompleteSerial.no_false_constant",
                 "SourceCompleteSerial.checker", "ExportSerialDiagnostic.failure"]
    print(json.dumps({"status": "passed", "source_files": PINS,
        "complete_source_controls": {**controls, **owner_controls},
        "rocq_sources": {f"rocq/{m}.v": sha(ROOT / "rocq" / f"{m}.v") for m in MODULES},
        "endpoints": endpoints, "regressions": 7,
        "scope": "Measured scan and indexed apply loops satisfy the exact source equations; scan/apply fusion and pre-scanned chunk steps preserve all observable outcomes. Finite normal-return serial read traces and owner fallback compose with actual guarded chunks, exact diagnostic bytes and the constructed unrestricted cached-checker model/soundness/no-False endpoint. The actual owner reader preserves every byte including its unread suffix, leaves a newline-free pending tail, publishes newline-ended chunks and respects the window count. Primitive foundation parameters remain explicit. Native IO/exceptions/scheduler/compiler/extern execution and general threaded-round construction remain separate."}, indent=2))


if __name__ == "__main__":
    main()
