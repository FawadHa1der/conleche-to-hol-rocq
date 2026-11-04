(** Source failures in all tiered expression forms, composed with actual
    selected descriptor addresses and machine error branches. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64FrameExit AguaL AguaLTemps
  AguaLCompileExpr AguaLTier AguaLHeapView AguaLExprFacts AguaLExprContract AguaLTierIndex
  AguaLCompilerRead AguaLExprTierReads AguaLFramedErrorContract AguaLErrorFacts AguaLReadFramedErrors AguaLTierFramedErrors.
Import ListNotations X64Words X64 X64Frames X64FrameExit AguaLTemps AguaLCompileExpr AguaLTier
  AguaLHeapView AguaLExprFacts AguaLExprContract AguaLTierIndex AguaLCompilerRead AguaLExprTierReads
  AguaLFramedErrorContract AguaLErrorFacts AguaLReadFramedErrors AguaLTierFramedErrors.
Set Implicit Arguments.
Module AguaLExprTierFrames.
Theorem word_tier_expression_error_framed ctx w l a t i :
  FramedErrorCorrect ctx w l t -> FramedErrorCorrect ctx w l i -> FramedErrorCorrect ctx w l (AguaL.Ld64T a t i).
Proof.
  intros IHT IHI k budget d err Eval P.
  destruct (pre_facts P) as [FT [FI A]]; destruct (pre_safe P) as [ST [SI Safe]];
    destruct (pre_layouts P) as [LT [LI Layout]].
  rewrite compile_word_tier; eapply tier_error_framed;
    [exact IHT|exact IHI|exact Eval|exact P|reflexivity|exact FT|exact FI|exact ST|exact SI|exact LT|exact LI|].
  intros u j x ET F Index Mask E.
  unfold SelectedFacts in A; unfold SelectedSafe in Safe; rewrite ET in A,Safe.
  rewrite ldWord_checked; eapply word_read_exits_framed.
  - eapply wordFacts_frame; [exact A|exact Safe|exact F].
  - apply tdesc_word_length; assumption.
  - rewrite Index; exact E.
Qed.
Theorem half_tier_expression_error_framed ctx w l a t i high :
  FramedErrorCorrect ctx w l t -> FramedErrorCorrect ctx w l i -> FramedErrorCorrect ctx w l (AguaL.Ld32H a t i high).
Proof.
  intros IHT IHI k budget d err Eval P.
  destruct (pre_facts P) as [FT [FI A]]; destruct (pre_safe P) as [ST [SI Safe]];
    destruct (pre_layouts P) as [LT [LI Layout]].
  rewrite compile_half_tier; eapply tier_error_framed;
    [exact IHT|exact IHI|exact Eval|exact P|reflexivity|exact FT|exact FI|exact ST|exact SI|exact LT|exact LI|].
  intros u j x ET F Index Mask E.
  unfold SelectedFacts in A; unfold SelectedSafe in Safe; rewrite ET in A,Safe.
  rewrite ld32h_checked; eapply half_read_exits_framed.
  - eapply wordFacts_frame; [exact A|exact Safe|exact F].
  - apply tdesc_word_length; assumption.
  - rewrite Index; exact E.
Qed.
Theorem packed_tier_expression_error_framed ctx w l a t i :
  FramedErrorCorrect ctx w l t -> FramedErrorCorrect ctx w l i -> FramedErrorCorrect ctx w l (AguaL.Ld32T a t i).
Proof.
  intros IHT IHI k budget d err Eval P.
  destruct (pre_facts P) as [FT [FI A]]; destruct (pre_safe P) as [ST [SI Safe]];
    destruct (pre_layouts P) as [LT [LI Layout]].
  destruct t eqn:Shape.
  { cbn [compileE isT]; eapply index_error_framed;
      [exact IHI|exact Eval|exact P|reflexivity|exact FI|exact SI|exact LI|].
    intros j x V E; cbn [SelectedFacts SelectedSafe AguaL.evalE] in A,Safe.
    rewrite ld32_checked; eapply packed_read_exits_framed.
    - eapply wordFacts_frame; [exact A|exact Safe|exact (value_frame V)].
    - reflexivity.
    - rewrite (value_rax V); exact E. }
  all: rewrite compile_packed_tier by discriminate; eapply tier_error_framed with (action:=fun u j=>AguaL.ld32 (AguaL.heap l) (AguaL.tierA a u) j);
    [exact IHT|exact IHI|exact Eval|exact P|reflexivity|exact FT|exact FI|exact ST|exact SI|exact LT|exact LI|];
    intros u j x ET F Index Mask E;
    unfold SelectedFacts in A; unfold SelectedSafe in Safe; rewrite ET in A,Safe;
    rewrite ld32_checked; eapply packed_read_exits_framed.
  all: try (eapply wordFacts_frame; [exact A|exact Safe|exact F]); try (rewrite Index; exact E).
  all: cbn [isT] in Layout.
  all: try match type of Layout with (if ?test then _ else _) => destruct test end.
  all: apply tdesc_half_length; [exact Layout|exact Mask].
Qed.
Theorem length_tier_expression_error_framed ctx w l a t :
  FramedErrorCorrect ctx w l t -> FramedErrorCorrect ctx w l (AguaL.Len64T a t).
Proof.
  intros IH k budget d err Eval P.
  cbn [AguaL.evalE] in Eval; destruct (AguaL.evalE t l) as [u|error] eqn:E; [discriminate|].
  cbn [compileE]; destruct (isT ctx t) eqn:C.
  - exfalso; eapply simple_no_error; [eapply isT_simple; exact C|exact E].
  - eapply child_error_framed; [exact IH|exact E|exact P|reflexivity|exact (proj1 (pre_facts P))|exact (proj1 (pre_safe P))|exact (proj1 (pre_layouts P))].
Qed.
Print Assumptions packed_tier_expression_error_framed.
End AguaLExprTierFrames.
