(** The pure basic-expression fragment uses the original direct scanner.
    Its EOF sentinel and strict nonzero cursor progress are derived here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Scan ScanTypes ScanCursor ScanCursorResult ScanFastLineNatural
 AguaLFrontSourceLineForward AguaLFrontBasicSourceState.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceLineForward AguaLFrontBasicSourceState.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontBasicInput.
Theorem basic_scan_progress input cursor i record ending:
 ScanFastLineNatural.scanLineFwd input cursor=Success(LRExpr i(basicScanRecord record))ending->
 cursor<List.length input /\(ending=0 \/cursor<ending<=List.length input).
Proof.
 intro Parsed;destruct(line_forward_source input cursor _ ending Parsed ltac:(discriminate))as[Inside[Brace[inner[Object[Bounds End]]]]].
 pose proof(ScanCursor.skip_bounds Scan.isWs input cursor)as[StartLow StartHigh].
 pose proof(ScanCursor.skip_bounds Scan.isWs input inner)as[StopLow StopHigh].
 unfold ScanCursor.skipWs in Inside,Bounds,End;unfold SourceLineEnd,ScanCursor.skipWs in End.
 split;[lia|];destruct End as[[Stop[Newline Ending]]|[Stop Ending]];[right|left];lia.
Qed.
Inductive BasicInputLines(input:list nat):nat->list(nat*basicExprRecord)->Prop:=
| BasicInputDone cursor:List.length input<=cursor->BasicInputLines input cursor[]
| BasicInputEof cursor i record:
 ScanFastLineNatural.scanLineFwd input cursor=Success(LRExpr i(basicScanRecord record))0->
 BasicInputLines input cursor[(i,record)]
| BasicInputNext cursor i record ending rest:ending<>0->
 ScanFastLineNatural.scanLineFwd input cursor=Success(LRExpr i(basicScanRecord record))ending->
 BasicInputLines input ending rest->BasicInputLines input cursor((i,record)::rest).
End AguaLFrontBasicInput.
Print Assumptions AguaLFrontBasicInput.basic_scan_progress.
