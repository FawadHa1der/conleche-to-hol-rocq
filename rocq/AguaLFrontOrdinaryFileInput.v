(** Source-only finite input evidence for interleaved ordinary declarations
    and mixed/blank lines; no successful runtime calls occur in this relation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Scan ScanTypes ScanCursor ScanCursorResult ScanFastLineNatural
 AguaLFrontSourceLineForward AguaLFrontFileInput AguaLFrontOrdinaryFileRecord.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceLineForward AguaLFrontFileInput AguaLFrontOrdinaryFileRecord.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontOrdinaryFileInput.
Theorem ordinary_file_scan_progress input cursor record ending:
 cursor<List.length input->
 ScanFastLineNatural.scanLineFwd input cursor=Success(ordinaryFileScanLine record)ending->
 ending=0\/cursor<ending<=List.length input.
Proof.
 intros Inside Parsed;destruct record as[plain|declaration];cbn[ordinaryFileScanLine]in Parsed.
 - exact(file_scan_progress input cursor plain ending Inside Parsed).
 - destruct(line_forward_source input cursor _ ending Parsed ltac:(discriminate))as[InBounds[Brace[inner[Object[Bounds End]]]]].
   pose proof(ScanCursor.skip_bounds Scan.isWs input cursor)as[StartLow StartHigh].
   pose proof(ScanCursor.skip_bounds Scan.isWs input inner)as[StopLow StopHigh].
   unfold ScanCursor.skipWs in InBounds,Bounds,End;unfold SourceLineEnd,ScanCursor.skipWs in End.
   destruct End as[[Stop[Newline Ending]]|[Stop Ending]];[right|left];lia.
Qed.
Inductive OrdinaryFileInputLines(input:list nat):nat->list ordinaryFileRecord->Prop:=
| OrdinaryFileInputDone cursor:List.length input<=cursor->OrdinaryFileInputLines input cursor[]
| OrdinaryFileInputEof cursor record:cursor<List.length input->ordinaryFileAllowed record->
 ScanFastLineNatural.scanLineFwd input cursor=Success(ordinaryFileScanLine record)0->
 OrdinaryFileInputLines input cursor[record]
| OrdinaryFileInputNext cursor record ending rest:cursor<List.length input->ending<>0->ordinaryFileAllowed record->
 ScanFastLineNatural.scanLineFwd input cursor=Success(ordinaryFileScanLine record)ending->
 OrdinaryFileInputLines input ending rest->OrdinaryFileInputLines input cursor(record::rest).
End AguaLFrontOrdinaryFileInput.
Print Assumptions AguaLFrontOrdinaryFileInput.ordinary_file_scan_progress.
