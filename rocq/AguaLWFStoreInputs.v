(** Exact St8/St64 operand-evaluation and optimized-store observations are
    derived from statement WF and the shared physical state. *)
From Stdlib Require Import Lists.List Bool.Bool micromega.Lia.
From ConLeche Require Import AguaL AguaLTemps AguaLCompileContext AguaLExprContract AguaLHeapView AguaLEvalStore AguaLByteCommand
  AguaLWordCommand AguaLCompilerWF AguaLTableState AguaLEvaluationState AguaLWFPool.
Import ListNotations AguaLTemps AguaLCompileContext AguaLExprContract AguaLHeapView AguaLEvalStore AguaLByteCommand
  AguaLWordCommand AguaLCompilerWF AguaLTableState AguaLEvaluationState AguaLWFPool.
Set Implicit Arguments.
Module AguaLWFStoreInputs.
Lemma evaluation_pair_pre c t w l d budget i e : EvaluationState c t w l d budget ->
  exprWF (localsCount c) t i=true -> exprWF (localsCount c) t e=true -> (tempsE (pairExpr i e)<=budget)%nat ->
  PairPre c w l d i e budget.
Proof.
  intros State I E Bound; eapply evaluation_expr_pre; [exact State| |exact Bound].
  unfold pairExpr; cbn [exprWF]; rewrite I,E; reflexivity.
Qed.
Theorem evaluation_byte_pre c t p w l d budget a i e : EvaluationState c t w l d budget ->
  stmtWF p (localsCount c) t (AguaL.St8 a i e)=true -> (tempsE (pairExpr i e)<=budget)%nat -> BytePre c w l d a i e budget.
Proof.
  intros State WF Bound; cbn [stmtWF] in WF; rewrite !andb_true_iff in WF; destruct WF as [[Dom I] E].
  split; [eapply evaluation_pair_pre; eauto|split].
  - exact (table_bytes (evaluation_table State) a Dom).
  - eapply AguaLExprFacts.AguaLExprFacts.byteSafe_mono; [|exact (safe_table_bytes (evaluation_separate State) a Dom)].
    unfold pairRegion,footprint; apply temp_mono; lia.
Qed.
Theorem evaluation_word_pre c t p w l d budget a i e : EvaluationState c t w l d budget -> RelativeTable t w d ->
  stmtWF p (localsCount c) t (AguaL.St64 a i e)=true -> (tempsE (pairExpr i e)<=budget)%nat -> WordPre c w l d a i e budget.
Proof.
  intros State Rel WF Bound; cbn [stmtWF] in WF; rewrite !andb_true_iff in WF; destruct WF as [[Dom I] E]; constructor.
  - eapply evaluation_pair_pre; eauto.
  - eapply evaluation_pool_pre; eauto.
  - eapply evaluation_pool_pre; eauto.
  - exact (table_words (evaluation_table State) (AguaL.tier0 a) Dom).
  - eapply AguaLExprFacts.AguaLExprFacts.wordSafe_mono; [|exact (safe_table_words (evaluation_separate State) (AguaL.tier0 a) Dom)].
    unfold pairRegion,footprint; apply temp_mono; lia.
Qed.
Print Assumptions evaluation_word_pre.
End AguaLWFStoreInputs.
