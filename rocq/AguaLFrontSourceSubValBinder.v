(** Binder-info field dispatch returns the actual direct source cursor. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontMatchCode
 AguaLFrontBinderCode AguaLFrontSubValCode AguaLFrontSubValBinder AguaLFrontSourceBinder ScanCursorBinderInfo.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontMatchCode
 AguaLFrontBinderCode AguaLFrontSubValCode AguaLFrontSubValBinder AguaLFrontSourceBinder.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceSubValBinder.
Theorem sub_val_binder_source p fuel name binderName boolName listName stringName slotName matchName s position value values final :
 lookup p name=Some(exactSubVal binderName boolName listName stringName slotName) ->
 lookup p binderName=Some(exactBinder matchName) ->lookup p matchName=Some(exactMatch wordLiteralBytes) ->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[position;W 5;value]s=Ok(values,final) ->
 values=[W(Z.of_nat(ScanCursorBinderInfo.scanBinderInfo(frontInput(heap s))(Z.to_nat(U value))))] /\ final=s.
Proof.
 intros Name Binder Match Size Run.
 destruct(sub_val_binder_invoke p fuel name binderName boolName listName stringName slotName matchName
 s position value values final Name Binder Match Run)as[Values Same].
 rewrite binder_source in Values by exact Size;auto.
Qed.
End AguaLFrontSourceSubValBinder.
Print Assumptions AguaLFrontSourceSubValBinder.sub_val_binder_source.
