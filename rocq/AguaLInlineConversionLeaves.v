(** Verified leaves of the inliner's continuation conversion. The loop
    continuation and its allowed signals are explicit source interpreter
    properties, discharged separately by induction on fuel. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import AguaL AguaLInlineShift AguaLInlineState AguaLInlineStep AguaLInlineSignals
  AguaLInlineConvert AguaLInlineReturn AguaLInlineConversionPost.
Import ListNotations AguaL AguaLInlineShift AguaLInlineState AguaLInlineStep AguaLInlineSignals
  AguaLInlineConvert AguaLInlineReturn AguaLInlineConversionPost.
Set Implicit Arguments.
Module AguaLInlineConversionLeaves.
Theorem shifted_prefix_correct p q k l o caller xs c shifted continuation s t :
  ShiftContinuation o caller k l -> AllowedContinuation o k ->
  shiftStmt o false c=Some shifted -> ShiftFrame o caller s t ->
  Converted o caller xs (step q l continuation) (step p k c s) (step q l (Seq shifted continuation) t).
Proof.
  intros K Allowed Shift Rel.
  pose proof (@shift_step_correct p q k l o caller K c false shifted s t Shift Rel) as Sim.
  destruct (step p k c s) as [[r u]|err] eqn:Source;
    destruct (step q l shifted t) as [[rr v]|err'] eqn:Target; cbn [ShiftResult] in Sim; try contradiction.
  - destruct Sim as [Eq After]; subst rr.
    pose proof (@step_allowed_signal p k o Allowed c false shifted s r u Shift Source) as Control.
    destruct Control as [->|[Bad _]]; [|discriminate].
    cbn [step]; rewrite Target; cbn [bind Converted]; exists v; split; [exact After|reflexivity].
  - subst err'; cbn [step]; rewrite Target; reflexivity.
Qed.
Theorem converted_return_correct o caller xs es code p q k l continuation s t :
  (forall x,In x xs -> x<o) -> ShiftFrame o caller s t -> retAssign xs (map (shiftExpr o) es)=Some code ->
  Converted o caller xs (step q l continuation) (step p k (Return es) s) (step q l code t).
Proof.
  intros Low Rel Code; rewrite (@ret_assign_shift_result o xs es code q l s t Low (proj1 Rel) Code).
  cbn [step]; destruct (evalArgs es s) as [vs|err]; cbn [bind Converted]; [|reflexivity].
  exists (setLocs t xs vs); split; [apply shift_frame_lower_sets; assumption|reflexivity].
Qed.
Theorem converted_break_correct o caller xs code p q k l continuation s t :
  (forall x,In x xs -> x<o) -> ShiftFrame o caller s t -> retAssign xs []=Some code ->
  Converted o caller xs (step q l continuation) (step p k Break s) (step q l code t).
Proof.
  intros Low Rel Code; rewrite (@ret_assign_shift_result o xs [] code q l s t Low (proj1 Rel) Code).
  cbn [step evalArgs Converted retVal]; exists (setLocs t xs []); split;
    [apply shift_frame_lower_sets; assumption|reflexivity].
Qed.
Print Assumptions shifted_prefix_correct.
End AguaLInlineConversionLeaves.
