(** Exact ExportC interpretation of a finite mixed input file. Source
    scanning discharges UTF-8 validity, and all nested expression lookups
    carry the byte-to-scalar interpretation through subsequent records. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ScanTypes ScanStringValidity ExportC AguaLFrontTenSourceRecord AguaLFrontMixedRecord
 AguaLFrontFileRecord AguaLFrontFileInput AguaLFrontUtf8State AguaLFrontRichLine AguaLFrontRichApply AguaLFrontSourceUtf8Validity.
Import ListNotations ScanTypes AguaLFrontTenSourceRecord AguaLFrontMixedRecord AguaLFrontFileRecord AguaLFrontFileInput
 AguaLFrontUtf8State AguaLFrontRichLine AguaLFrontRichApply AguaLFrontSourceUtf8Validity.
Unset Implicit Arguments.
Module AguaLFrontRichFile.
Theorem file_input_utf8 input cursor records:FileInputLines input cursor records->
 Forall(fun record=>ScanStringValidity.record(fileScanLine record))records.
Proof.
 intro Input;induction Input;constructor;try assumption;try constructor;eapply source_record_utf8;eassumption.
Qed.
Theorem rich_file_apply raw rich record after:
 Utf8State raw rich->ScanStringValidity.record(fileScanLine record)->Frontend.applyLine raw(fileFrontendLine record)=inr after->
 exists final,ExportC.applyLine rich(fileScanLine record)=inr final /\Utf8State after final.
Proof.
 intros Related Valid Applied;destruct record as[[i record|i record|i record|]|];cbn[fileScanLine fileFrontendLine mixedScanLine mixedFrontendLine]in *.
 - exact(rich_name_apply raw rich i record after Related Applied).
 - exact(rich_level_apply raw rich i record after Related Applied).
 - rewrite ten_frontend_raw in Applied;exact(rich_expression_apply raw rich i(tenScanRecord record)after Related Valid Applied).
 - cbn[Frontend.applyLine]in Applied;injection Applied as Same;subst after;exists rich;split;[reflexivity|exact Related].
 - cbn[Frontend.applyLine]in Applied;injection Applied as Same;subst after;exists rich;split;[reflexivity|exact Related].
Qed.
Fixpoint applyRichFileLines st records:ExportC.Result StateD:=match records with
|[]=>inr st|record::rest=>match ExportC.applyLine st(fileScanLine record)with
|inl error=>inl error|inr next=>applyRichFileLines next rest end end.
Theorem file_fold_rich records:
 Forall(fun record=>ScanStringValidity.record(fileScanLine record))records->
 forall raw rich after,Utf8State raw rich->applyFileLines raw records=inr after->
 exists final,applyRichFileLines rich records=inr final /\Utf8State after final.
Proof.
 intro Valid;induction Valid as[|record rest Head Tail IH];intros raw rich after Related Applied.
 - injection Applied as Same;subst after;exists rich;split;[reflexivity|exact Related].
 - cbn[applyFileLines]in Applied;destruct(Frontend.applyLine raw(fileFrontendLine record))as[error|middle]eqn:Step;[discriminate|].
   destruct(rich_file_apply raw rich record middle Related Head Step)as[richMiddle[RichStep Next]].
   destruct(IH middle richMiddle after Next Applied)as[final[Fold Last]].
   exists final;split;[cbn[applyRichFileLines];rewrite RichStep;exact Fold|exact Last].
Qed.
End AguaLFrontRichFile.
Print Assumptions AguaLFrontRichFile.file_fold_rich.
