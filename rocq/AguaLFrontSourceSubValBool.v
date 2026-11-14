(** Boolean-field dispatch keeps the successful false endpoint and maps
    only a source parse failure to zero. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontMatchCode
 AguaLFrontMatchRange AguaLFrontBoolCode AguaLFrontSubValCode AguaLFrontSubValBool
 AguaLFrontSourceMatchSlices AguaLFrontSourceBool ScanTypes ScanCursorLiteral ScanCursorResult.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontMatchCode
 AguaLFrontMatchRange AguaLFrontBoolCode AguaLFrontSubValCode AguaLFrontSubValBool
 AguaLFrontSourceMatchSlices AguaLFrontSourceBool ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceSubValBool.
Definition boolSourceEnd input index:=match ScanCursorResult.scanBool input index with
 |Success _ endpoint=>W(Z.of_nat endpoint)|Failure _ _=>W 0 end.
Local Opaque word byte U W eqb.
Theorem bool_end_source m index :Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 boolEnd m index=boolSourceEnd(frontInput m)(Z.to_nat(U index)).
Proof.
 intro Size;unfold boolEnd;rewrite true_literal,false_literal by exact Size;
 rewrite !match_word_nonzero;unfold boolSourceEnd,ScanCursorResult.scanBool.
 destruct(ScanCursorLiteral.matchLit(frontInput m)(Z.to_nat(U index))(ScanTypes.bytes "true")0);
 [|destruct(ScanCursorLiteral.matchLit(frontInput m)(Z.to_nat(U index))(ScanTypes.bytes "false")0)];cbn.
 - apply(index_add_word index 4).
 - apply(index_add_word index 5).
 - reflexivity.
Qed.
Theorem sub_val_bool_source p fuel name binderName boolName listName stringName slotName matchName s position value values final :
 lookup p name=Some(exactSubVal binderName boolName listName stringName slotName) ->
 lookup p boolName=Some(exactBool matchName) ->lookup p matchName=Some(exactMatch boolLiteralBytes) ->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[position;W 37;value]s=Ok(values,final) ->
 values=[boolSourceEnd(frontInput(heap s))(Z.to_nat(U value))] /\ final=s.
Proof.
 intros Name Boolean Match Size Run.
 destruct(sub_val_bool_invoke p fuel name binderName boolName listName stringName slotName matchName
 s position value values final Name Boolean Match Run)as[Values Same].
 rewrite bool_end_source in Values by exact Size;auto.
Qed.
End AguaLFrontSourceSubValBool.
Print Assumptions AguaLFrontSourceSubValBool.sub_val_bool_source.
