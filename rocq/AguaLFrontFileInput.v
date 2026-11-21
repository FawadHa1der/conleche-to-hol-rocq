(** Source progress for every line, including actual whitespace/newline EOF
    control. This is not a sequence of supplied successful runtime calls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursorResult ScanFastLineNatural
 AguaLFrontSourceBlank AguaLFrontMixedInput AguaLFrontFileRecord.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceBlank AguaLFrontMixedInput AguaLFrontFileRecord.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontFileInput.
Theorem file_scan_progress input cursor record ending:
 cursor<List.length input->
 ScanFastLineNatural.scanLineFwd input cursor=Success(fileScanLine record)ending->
 ending=0 \/cursor<ending<=List.length input.
Proof.
 intros Inside Parsed;destruct record as[record|];cbn[fileScanLine]in Parsed.
 - exact(proj2(mixed_scan_progress input cursor record ending Parsed)).
 - exact(source_blank_progress input cursor ending Inside(source_line_blank input cursor ending Parsed)).
Qed.
Inductive FileInputLines(input:list nat):nat->list fileRecord->Prop:=
| FileInputDone cursor:List.length input<=cursor->FileInputLines input cursor[]
| FileInputEof cursor record:cursor<List.length input->
 ScanFastLineNatural.scanLineFwd input cursor=Success(fileScanLine record)0->
 FileInputLines input cursor[record]
| FileInputNext cursor record ending rest:cursor<List.length input->ending<>0->
 ScanFastLineNatural.scanLineFwd input cursor=Success(fileScanLine record)ending->
 FileInputLines input ending rest->FileInputLines input cursor(record::rest).
End AguaLFrontFileInput.
Print Assumptions AguaLFrontFileInput.file_scan_progress.
