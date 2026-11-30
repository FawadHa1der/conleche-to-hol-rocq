(** Source-only finite input evidence for interleaved all declaration forms
    and mixed/blank lines; no successful runtime calls occur in this relation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Scan ScanTypes ScanCursor ScanCursorResult ScanFastLineNatural
 AguaLFrontSourceLineForward AguaLFrontFileInput AguaLFrontAllFileRecord.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceLineForward AguaLFrontFileInput AguaLFrontAllFileRecord.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontAllFileInput.
Theorem all_file_scan_progress input cursor record ending:
 cursor<List.length input->
 ScanFastLineNatural.scanLineFwd input cursor=Success(allFileScanLine record)ending->
 ending=0\/cursor<ending<=List.length input.
Proof.
 intros Inside Parsed;destruct record as[plain|declaration];cbn[allFileScanLine]in Parsed.
 - exact(file_scan_progress input cursor plain ending Inside Parsed).
 - destruct(line_forward_source input cursor _ ending Parsed ltac:(discriminate))as[InBounds[Brace[inner[Object[Bounds End]]]]].
   pose proof(ScanCursor.skip_bounds Scan.isWs input cursor)as[StartLow StartHigh].
   pose proof(ScanCursor.skip_bounds Scan.isWs input inner)as[StopLow StopHigh].
   unfold ScanCursor.skipWs in InBounds,Bounds,End;unfold SourceLineEnd,ScanCursor.skipWs in End.
   destruct End as[[Stop[Newline Ending]]|[Stop Ending]];[right|left];lia.
Qed.
Inductive AllFileInputLines(input:list nat):nat->list allFileRecord->Prop:=
| AllFileInputDone cursor:List.length input<=cursor->AllFileInputLines input cursor[]
| AllFileInputEof cursor record:cursor<List.length input->
 ScanFastLineNatural.scanLineFwd input cursor=Success(allFileScanLine record)0->
 AllFileInputLines input cursor[record]
| AllFileInputNext cursor record ending rest:cursor<List.length input->ending<>0->
 ScanFastLineNatural.scanLineFwd input cursor=Success(allFileScanLine record)ending->
 AllFileInputLines input ending rest->AllFileInputLines input cursor(record::rest).
End AguaLFrontAllFileInput.
Print Assumptions AguaLFrontAllFileInput.all_file_scan_progress.
