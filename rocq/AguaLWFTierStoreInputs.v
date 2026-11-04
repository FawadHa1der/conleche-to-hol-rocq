(** Shared WF/frame facts discharge the actual tiered and packed store
    preconditions, including their total simple tier evaluation. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLTemps AguaLCompileContext AguaLExprContract AguaLExprFacts AguaLHeapView
  AguaLEvalStore AguaLTierWordCommand AguaLPackedCommand AguaLErrorFacts AguaLCompilerWF AguaLTable AguaLTableFacts
  AguaLTableState AguaLEvaluationState AguaLWFPool AguaLWFExprFacts AguaLWFExprSafe AguaLWFLeafSafe AguaLWFLayouts AguaLWFStoreInputs.
Import ListNotations X64Words AguaLTemps AguaLCompileContext AguaLExprContract AguaLExprFacts AguaLHeapView
  AguaLEvalStore AguaLTierWordCommand AguaLPackedCommand AguaLErrorFacts AguaLCompilerWF AguaLTable AguaLTableFacts
  AguaLTableState AguaLEvaluationState AguaLWFPool AguaLWFExprFacts AguaLWFExprSafe AguaLWFLeafSafe AguaLWFLayouts AguaLWFStoreInputs.
Set Implicit Arguments.
Module AguaLWFTierStoreInputs.
Lemma evaluation_pair_table c t w l d budget i e : EvaluationState c t w l d budget ->
  (tempsE (pairExpr i e)<=budget)%nat -> TableSafe c t w l d (pairRegion c d i e).
Proof. intros State Bound; eapply table_safe_mono; [|exact (evaluation_separate State)]; unfold pairRegion,footprint; apply temp_mono; lia. Qed.
Lemma evaluation_pair_safe c t w l d budget i e tier : EvaluationState c t w l d budget ->
  (tempsE (pairExpr i e)<=budget)%nat -> exprWF (localsCount c) t tier=true -> Safe (exprContext c) w l d tier (pairRegion c d i e).
Proof.
  intros State Bound WF; eapply exprWF_safe;
    [exact (table_projection (evaluation_table State))|exact (evaluation_allocation State)|eapply evaluation_pair_table; eauto| |exact WF].
  unfold pairRegion,footprint; apply locals_temp_safe; pose proof (evaluation_fit State); lia.
Qed.
Theorem evaluation_tier_pre c t p w l d budget a tier i e : EvaluationState c t w l d budget -> RelativeTable t w d ->
  stmtWF p (localsCount c) t (AguaL.St64T a tier i e)=true -> (tempsE (pairExpr i e)<=budget)%nat ->
  exists value,AguaL.evalE tier l=AguaL.Ok value /\ TierPre c w l d a tier i e value budget.
Proof.
  intros State Rel WF Bound; cbn [stmtWF] in WF; rewrite !andb_true_iff in WF; destruct WF as [[[[Dom Simple] T] I] E].
  destruct (simple_total tier l Simple) as [value Eval]; exists value; split; [exact Eval|constructor].
  - eapply evaluation_pair_pre; eauto.
  - eapply evaluation_pool_pre; eauto.
  - eapply evaluation_pool_pre; eauto.
  - exact Simple.
  - eapply exprWF_facts; [exact (evaluation_table State)|exact (evaluation_locals State)|exact T].
  - eapply evaluation_pair_safe; eauto.
  - eapply table_tier_layout; [exact (table_projection (evaluation_table State))|exact Dom].
  - apply (table_words (evaluation_table State)); apply table_tier_domain,Dom.
  - apply (safe_table_words (@evaluation_pair_table c t w l d budget i e State Bound)); apply table_tier_domain,Dom.
Qed.
Theorem evaluation_packed_pre c t p w l d budget a tier i e : EvaluationState c t w l d budget ->
  stmtWF p (localsCount c) t (AguaL.St32T a tier i e)=true -> (tempsE (pairExpr i e)<=budget)%nat ->
  exists value,AguaL.evalE tier l=AguaL.Ok value /\ PackedPre c w l d a tier i e value budget.
Proof.
  intros State WF Bound; cbn [stmtWF] in WF; rewrite !andb_true_iff in WF; destruct WF as [[[[Dom Simple] T] I] E].
  destruct (simple_total tier l Simple) as [value Eval]; exists value; split; [exact Eval|constructor].
  - eapply evaluation_pair_pre; eauto.
  - exact Simple.
  - eapply exprWF_facts; [exact (evaluation_table State)|exact (evaluation_locals State)|exact T].
  - eapply evaluation_pair_safe; eauto.
  - apply tier32WF_layout with (t:=t); [exact (table_projection (evaluation_table State))|exact Dom].
  - pose proof (@table_selected32 c t w l d a tier (evaluation_table State) Dom) as Selected.
    unfold SelectedFacts in Selected; rewrite Eval in Selected; exact Selected.
  - pose proof (@table_selected32_safe c t w l d a tier _ (@evaluation_pair_table c t w l d budget i e State Bound) Dom) as Selected.
    unfold SelectedSafe in Selected; rewrite Eval in Selected; exact Selected.
Qed.
Print Assumptions evaluation_tier_pre.
Print Assumptions evaluation_packed_pre.
End AguaLWFTierStoreInputs.
