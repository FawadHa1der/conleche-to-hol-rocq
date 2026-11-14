(** Discharge the record loop's value-reader interface using the complete
    actual five-way scanner proof. This introduces no caller-supplied semantic
    certificate: every branch follows the explicit emitted callee lookups. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchCode AguaLFrontBinderCode AguaLFrontBoolCode
 AguaLFrontNatListCode AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontSlotNatCode
 AguaLFrontStrCloseCode AguaLFrontEscapeLoopCode AguaLFrontUtf8ValidCode AguaLFrontUnescapeContracts
 AguaLFrontScanStringCode AguaLFrontScanStringContracts AguaLFrontSubValCode AguaLFrontSourceSubVal
 AguaLFrontSubRecordContracts.
Import ListNotations X64Words AguaL AguaLFrontMatchCode AguaLFrontBinderCode AguaLFrontBoolCode
 AguaLFrontNatListCode AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontSlotNatCode
 AguaLFrontStrCloseCode AguaLFrontEscapeLoopCode AguaLFrontUtf8ValidCode AguaLFrontUnescapeContracts
 AguaLFrontScanStringCode AguaLFrontScanStringContracts AguaLFrontSubValCode AguaLFrontSourceSubVal
 AguaLFrontSubRecordContracts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceSubRecordContract.
Theorem sub_value_source_contract p name binderName boolName listName stringName slotName
 wordName litName numName digitsName closeName hasName unescapeName validName m:
 lookup p name=Some(exactSubVal binderName boolName listName stringName slotName) ->
 lookup p binderName=Some(exactBinder wordName) ->lookup p wordName=Some(exactMatch wordLiteralBytes) ->
 lookup p boolName=Some(exactBool litName) ->lookup p litName=Some(exactMatch boolLiteralBytes) ->
 lookup p listName=Some(exactNatList numName) ->lookup p slotName=Some(exactSlotNat numName) ->
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 lookup p stringName=Some(exactScanString closeName hasName unescapeName validName) ->
 StrCloseContract p stringCloseClasses closeName ->HasEscapeContract p escapeClasses hasName ->
 UnescapeContract p asciiClasses unescapeName ->Utf8ValidContract p asciiClasses validName ->
 Z.of_nat(List.length(bytes m 243))+4<wordModulus ->SubValueContract p name m(subValSource m).
Proof.
 intros Name Binder Word Boolean Lit List Slot Number Digits String Close Has Unescape Valid Size
 fuel s position key start values final Heap Run.
 destruct(sub_val_source p fuel name binderName boolName listName stringName slotName
 wordName litName numName digitsName closeName hasName unescapeName validName s position key start values final
 Name Binder Word Boolean Lit List Slot Number Digits String Close Has Unescape Valid
 ltac:(rewrite Heap;lia)ltac:(intros;rewrite Heap;exact Size)Run)as[Values Same].
 rewrite Heap in Values;auto.
Qed.
End AguaLFrontSourceSubRecordContract.
Print Assumptions AguaLFrontSourceSubRecordContract.sub_value_source_contract.
