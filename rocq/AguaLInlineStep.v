(** The inliner's call-free statement renaming preserves errors, control
    signals and memory, with the actual loop continuation made explicit. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLInlineShift AguaLInlineState.
Import ListNotations X64Words AguaL AguaLInlineShift AguaLInlineState.
Set Implicit Arguments.
Module AguaLInlineStep.
Definition ShiftContinuation o caller (k l:stmt->state->result (signal*state)) :=
  forall c d s t,shiftStmt o true c=Some d -> ShiftFrame o caller s t -> ShiftResult o caller (k c s) (l d t).
Ltac shift_eval e Rel := rewrite (@shift_expr_correct e _ _ _ (proj1 Rel)).
Ltac shift_warr e Rel := rewrite (@shift_warr_correct e _ _ _ (proj1 Rel)).
Ltac shift_heap Rel := rewrite (proj1 (proj1 Rel)).
Ltac shift_finish Rel := first [reflexivity|apply shift_result_ok; first [exact Rel|apply shift_frame_set; exact Rel|apply shift_frame_heap; exact Rel]].
Theorem shift_step_correct p q k l o caller : ShiftContinuation o caller k l ->
  forall c inLoop d s t,shiftStmt o inLoop c=Some d -> ShiftFrame o caller s t ->
  ShiftResult o caller (step p k c s) (step q l d t).
Proof.
  intro K; induction c as [|x e|a i e|a i e|a IHa b IHb|c a IHa b IHb|c a IHa| |es|xs f args|e|g e|
    a u i e|d di a si n|d di a si n|x a i e classes|a u i e];
    intros inLoop target s t Shift Rel; cbn [shiftStmt] in Shift.
  - inversion Shift; subst; cbn [step]; shift_finish Rel.
  - inversion Shift; subst; cbn [step]; shift_eval e Rel; destruct (evalE e s); cbn [bind]; shift_finish Rel.
  - inversion Shift; subst; cbn [step]; shift_eval i Rel; shift_eval e Rel; shift_heap Rel.
    destruct (evalE i s),(evalE e s); cbn [bind]; try reflexivity.
    destruct (bound w (bytes (heap s) a)); shift_finish Rel.
  - inversion Shift; subst; cbn [step]; shift_eval i Rel; shift_eval e Rel; shift_heap Rel.
    destruct (evalE i s),(evalE e s); cbn [bind]; try reflexivity.
    destruct (bound w (words (heap s) (tier0 a))); shift_finish Rel.
  - destruct (shiftStmt o inLoop a) as [aa|] eqn:SA; cbn [optionBind] in Shift; [|discriminate].
    destruct (shiftStmt o inLoop b) as [bb|] eqn:SB; cbn [option_map] in Shift; [|discriminate].
    inversion Shift; subst; cbn [step]; eapply shift_result_bind; [exact (IHa _ _ _ _ SA Rel)|].
    intros r u v Frame; destruct r; [exact (IHb _ _ _ _ SB Frame)|shift_finish Frame|shift_finish Frame].
  - destruct (shiftStmt o inLoop a) as [aa|] eqn:SA; cbn [optionBind] in Shift; [|discriminate].
    destruct (shiftStmt o inLoop b) as [bb|] eqn:SB; cbn [option_map] in Shift; [|discriminate].
    inversion Shift; subst; cbn [step]; rewrite (shift_cond_correct c (proj1 Rel)).
    destruct (evalC c s) as [v|err]; cbn [bind]; [destruct v|reflexivity].
    + exact (IHa _ _ _ _ SA Rel).
    + exact (IHb _ _ _ _ SB Rel).
  - destruct (shiftStmt o true a) as [aa|] eqn:SA; cbn [option_map] in Shift; [|discriminate].
    inversion Shift; subst; cbn [step]; rewrite (shift_cond_correct c (proj1 Rel)).
    destruct (evalC c s) as [v|err]; cbn [bind]; [destruct v|reflexivity].
    + eapply shift_result_bind; [exact (IHa _ _ _ _ SA Rel)|].
      intros r u v Frame; destruct r; try (shift_finish Frame).
      apply K; [cbn [shiftStmt]; rewrite SA; reflexivity|exact Frame].
    + shift_finish Rel.
  - destruct inLoop; [inversion Shift; subst; cbn [step]; shift_finish Rel|discriminate].
  - discriminate.
  - discriminate.
  - inversion Shift; subst; cbn [step]; shift_eval e Rel; destruct (evalE e s); reflexivity.
  - inversion Shift; subst; cbn [step]; shift_eval e Rel; shift_heap Rel.
    destruct (evalE e s); cbn [bind]; shift_finish Rel.
  - inversion Shift; subst; cbn [step]; shift_eval u Rel; shift_eval i Rel; shift_eval e Rel; shift_heap Rel.
    destruct (evalE u s),(evalE i s),(evalE e s); cbn [bind]; try reflexivity.
    destruct (bound w0 (words (heap s) (tierA a w))); shift_finish Rel.
  - inversion Shift; subst; cbn [step]; shift_warr d Rel; shift_eval di Rel; shift_warr a Rel; shift_eval si Rel; shift_eval n Rel; shift_heap Rel.
    destruct (evalWarr d s),(evalE di s),(evalWarr a s),(evalE si s),(evalE n s); cbn [bind]; try reflexivity.
    destruct (blockBound w w1 (words (heap s) t0) && blockBound w0 w1 (words (heap s) t1)); shift_finish Rel.
  - inversion Shift; subst; cbn [step]; shift_warr d Rel; shift_eval di Rel; shift_eval si Rel; shift_eval n Rel; shift_heap Rel.
    destruct (evalWarr d s),(evalE di s),(evalE si s),(evalE n s); cbn [bind]; try reflexivity.
    destruct (blockBound w w1 (words (heap s) t0) && blockBound w0 w1 (src8 (heap s) a)); shift_finish Rel.
  - inversion Shift; subst; cbn [step]; shift_eval i Rel; shift_eval e Rel; shift_heap Rel.
    destruct (evalE i s),(evalE e s); cbn [bind]; try reflexivity.
    destruct ((U w<=?U w0)%Z && (U w0<=?Z.of_nat (List.length (src8 (heap s) a)))%Z); shift_finish Rel.
  - inversion Shift; subst; cbn [step]; shift_eval u Rel; shift_eval i Rel; shift_eval e Rel; shift_heap Rel.
    destruct (evalE u s),(evalE i s),(evalE e s); cbn [bind]; try reflexivity.
    destruct (U w0 / 2 <? Z.of_nat (List.length (words (heap s) (tierA a w))))%Z; shift_finish Rel.
Qed.
Print Assumptions shift_step_correct.
End AguaLInlineStep.
