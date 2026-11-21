(** Cursor progress and source input histories for the unified original
    scanner, including names, universes, all expressions, and headers. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Scan ScanTypes ScanCursor ScanCursorResult ScanFastLineNatural
 AguaLFrontSourceLineForward AguaLFrontMixedRecord.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceLineForward AguaLFrontMixedRecord.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontMixedInput.
Theorem mixed_scan_progress input cursor record ending:
 ScanFastLineNatural.scanLineFwd input cursor=Success(mixedScanLine record)ending->
 cursor<List.length input /\(ending=0 \/cursor<ending<=List.length input).
Proof.
 intro Parsed;destruct(line_forward_source input cursor _ ending Parsed(mixed_scan_nonblank record))as[Inside[Brace[inner[Object[Bounds End]]]]].
 pose proof(ScanCursor.skip_bounds Scan.isWs input cursor)as[StartLow StartHigh].
 pose proof(ScanCursor.skip_bounds Scan.isWs input inner)as[StopLow StopHigh].
 unfold ScanCursor.skipWs in Inside,Bounds,End;unfold SourceLineEnd,ScanCursor.skipWs in End.
 split;[lia|];destruct End as[[Stop[Newline Ending]]|[Stop Ending]];[right|left];lia.
Qed.
Inductive MixedInputLines(input:list nat):nat->list mixedRecord->Prop:=
| MixedInputDone cursor:List.length input<=cursor->MixedInputLines input cursor[]
| MixedInputEof cursor record:
 ScanFastLineNatural.scanLineFwd input cursor=Success(mixedScanLine record)0->
 MixedInputLines input cursor[record]
| MixedInputNext cursor record ending rest:ending<>0->
 ScanFastLineNatural.scanLineFwd input cursor=Success(mixedScanLine record)ending->
 MixedInputLines input ending rest->MixedInputLines input cursor(record::rest).
End AguaLFrontMixedInput.
Print Assumptions AguaLFrontMixedInput.mixed_scan_progress.
