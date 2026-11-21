(** The pure eight-expression fragment uses the original direct scanner.
    Its EOF sentinel and strict nonzero cursor progress are derived here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Scan ScanTypes ScanCursor ScanCursorResult ScanFastLineNatural
 AguaLFrontSourceLineForward AguaLFrontEightSourceState.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceLineForward AguaLFrontEightSourceState.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontEightInput.
Theorem eight_scan_progress input cursor i record ending:
 ScanFastLineNatural.scanLineFwd input cursor=Success(LRExpr i(eightScanRecord record))ending->
 cursor<List.length input /\(ending=0 \/cursor<ending<=List.length input).
Proof.
 intro Parsed;destruct(line_forward_source input cursor _ ending Parsed ltac:(discriminate))as[Inside[Brace[inner[Object[Bounds End]]]]].
 pose proof(ScanCursor.skip_bounds Scan.isWs input cursor)as[StartLow StartHigh].
 pose proof(ScanCursor.skip_bounds Scan.isWs input inner)as[StopLow StopHigh].
 unfold ScanCursor.skipWs in Inside,Bounds,End;unfold SourceLineEnd,ScanCursor.skipWs in End.
 split;[lia|];destruct End as[[Stop[Newline Ending]]|[Stop Ending]];[right|left];lia.
Qed.
Inductive EightInputLines(input:list nat):nat->list(nat*eightExprRecord)->Prop:=
| EightInputDone cursor:List.length input<=cursor->EightInputLines input cursor[]
| EightInputEof cursor i record:
 ScanFastLineNatural.scanLineFwd input cursor=Success(LRExpr i(eightScanRecord record))0->
 EightInputLines input cursor[(i,record)]
| EightInputNext cursor i record ending rest:ending<>0->
 ScanFastLineNatural.scanLineFwd input cursor=Success(LRExpr i(eightScanRecord record))ending->
 EightInputLines input ending rest->EightInputLines input cursor((i,record)::rest).
End AguaLFrontEightInput.
Print Assumptions AguaLFrontEightInput.eight_scan_progress.
