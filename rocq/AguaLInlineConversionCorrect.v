(** Structural correctness of the exact optimized exit conversion, including
    one-sided exiting branches, ordinary continuation branches, and loops. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import AguaL AguaLInlineShift AguaLInlineState AguaLInlineStep AguaLInlineSignals
  AguaLInlineConvert AguaLInlineExitFacts AguaLInlineConversionPost AguaLInlineConversionLeaves.
Import ListNotations AguaL AguaLInlineShift AguaLInlineState AguaLInlineStep AguaLInlineSignals
  AguaLInlineConvert AguaLInlineExitFacts AguaLInlineConversionPost AguaLInlineConversionLeaves.
Set Implicit Arguments.
Module AguaLInlineConversionCorrect.
Theorem convert_step_correct p q k l o caller xs :
  ShiftContinuation o caller k l -> AllowedContinuation o k -> (forall x,In x xs -> x<o) ->
  forall c continuation target s t,convert o xs c continuation=Some target -> ShiftFrame o caller s t ->
  Converted o caller xs (step q l continuation) (step p k c s) (step q l target t).
Proof.
  intros K Allowed Low; induction c as [|x e|a i e|a i e|a IHa b IHb|condition a IHa b IHb|condition a IHa| |es|ys f args|e|g e|
    a u i e|d di a si n|d di a si n|x a i e classes|a u i e];
    intros continuation target s t Code Rel; cbn [convert] in Code; try discriminate;
    try (inversion Code; subst target; eapply shifted_prefix_correct; [exact K|exact Allowed|reflexivity|exact Rel]).
  - destruct (convert o xs b continuation) as [bb|] eqn:B; cbn [optionBind] in Code; [|discriminate].
    eapply converted_sequence with (B:=step q l bb).
    + apply IHa; [exact Code|exact Rel].
    + intros u v Frame; apply IHb; [exact B|exact Frame].
  - destruct (allExit a) eqn:A.
    + destruct (convert o xs a Skip) as [aa|] eqn:EA; cbn [optionBind] in Code; [|discriminate].
      destruct (convert o xs b continuation) as [bb|] eqn:EB; cbn [option_map] in Code; [|discriminate].
      inversion Code; subst target; cbn [step]; rewrite (shift_cond_correct condition (proj1 Rel)).
      destruct (evalC condition s) as [v|err]; cbn [bind]; [destruct v|reflexivity].
      * eapply converted_exit_continuation with (K:=step q l Skip).
        -- exact (@all_exit_step a A p k s).
        -- apply IHa; [exact EA|exact Rel].
      * apply IHb; [exact EB|exact Rel].
    + destruct (allExit b) eqn:B.
      * destruct (convert o xs a continuation) as [aa|] eqn:EA; cbn [optionBind] in Code; [|discriminate].
        destruct (convert o xs b Skip) as [bb|] eqn:EB; cbn [option_map] in Code; [|discriminate].
        inversion Code; subst target; cbn [step]; rewrite (shift_cond_correct condition (proj1 Rel)).
        destruct (evalC condition s) as [v|err]; cbn [bind]; [destruct v|reflexivity].
        -- apply IHa; [exact EA|exact Rel].
        -- eapply converted_exit_continuation with (K:=step q l Skip).
           ++ exact (@all_exit_step b B p k s).
           ++ apply IHb; [exact EB|exact Rel].
      * destruct (shiftStmt o false (Ite condition a b)) as [shifted|] eqn:Shift; cbn [option_map] in Code; [|discriminate].
        inversion Code; subst target; eapply shifted_prefix_correct; eassumption.
  - destruct (shiftStmt o true a) as [shifted|] eqn:Shift; cbn [option_map] in Code; [|discriminate].
    inversion Code; subst target; eapply shifted_prefix_correct; [exact K|exact Allowed| |exact Rel].
    cbn [shiftStmt]; rewrite Shift; reflexivity.
  - eapply converted_break_correct; eassumption.
  - eapply converted_return_correct; eassumption.
  - inversion Code; subst target; cbn [step]; rewrite (shift_expr_correct e (proj1 Rel)).
    destruct (evalE e s); reflexivity.
Qed.
Print Assumptions convert_step_correct.
End AguaLInlineConversionCorrect.
