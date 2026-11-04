(** All fifteen expression separation obligations follow from the shared
    table/local separation invariant and actual WF domains. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import AguaL AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLHeapView AguaLExprFacts
  AguaLAllocationFacts AguaLTable AguaLTableFacts AguaLCompilerWF AguaLRomTable AguaLTableState AguaLWFLeafSafe.
Import ListNotations AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLHeapView AguaLExprFacts
  AguaLAllocationFacts AguaLTable AguaLTableFacts AguaLCompilerWF AguaLRomTable AguaLTableState AguaLWFLeafSafe.
Set Implicit Arguments.
Module AguaLWFExprSafe.
Lemma table_selected_safe c t w l d a e A : TableSafe c t w l d A -> dom64 t (tier1 a)=true ->
  SelectedSafe (exprContext c) w l d a e A.
Proof.
  intros Safe Dom; unfold SelectedSafe; destruct (AguaL.evalE e l); [|exact I].
  apply (safe_table_words Safe); apply table_tier_domain,Dom.
Qed.
Lemma table_selected32_safe c t w l d a e A : TableSafe c t w l d A -> tier32Ok t a e=true ->
  SelectedSafe (exprContext c) w l d a e A.
Proof.
  intros Safe Dom; destruct e; cbn [tier32Ok] in Dom; try solve [eapply table_selected_safe; eauto].
  change (WordSafe (exprContext c) w l d (AguaL.tierA a w0) A); apply (safe_table_words Safe),Dom.
Qed.
Theorem exprWF_safe c t w l d e A : tab c=projectTable t -> AllocationGood c ->
  TableSafe c t w l d A -> LocalsSafe c d A -> exprWF (localsCount c) t e=true ->
  Safe (exprContext c) w l d e A.
Proof.
  intros Table Good TableSafe LocalSafe; induction e; intro WF; cbn [Safe];
    try solve [eapply simpleWF_safe; [exact Table|exact Good|exact TableSafe|exact LocalSafe|exact WF|reflexivity]];
    cbn [exprWF] in WF; repeat rewrite andb_true_iff in WF.
  - destruct WF; split; auto.
  - destruct WF as [Dom WF]; split; [apply IHe,WF|apply (safe_table_bytes TableSafe),Dom].
  - destruct WF as [Dom WF]; split; [apply IHe,WF|apply (safe_table_words TableSafe),Dom].
  - destruct WF; split; auto.
  - destruct WF as [Dom WF]; split; [apply IHe,WF|eapply table_rom_safe; [exact Table|exact (safe_table_rom TableSafe)|exact Dom]].
  - destruct WF as [[Dom WF1] WF2]; split; [apply IHe1,WF1|split; [apply IHe2,WF2|eapply table_selected_safe; eauto]].
  - destruct WF as [Dom WF]; split; [apply IHe,WF|eapply table_selected_safe; eauto].
  - destruct WF as [Dom WF]; split; [apply IHe,WF|eapply table_source_safe; eauto].
  - destruct WF as [[Dom WF1] WF2]; split; [apply IHe1,WF1|split; [apply IHe2,WF2|eapply table_selected32_safe; eauto]].
  - destruct WF as [[Dom WF1] WF2]; split; [apply IHe1,WF1|split; [apply IHe2,WF2|eapply table_selected_safe; eauto]].
Qed.
Print Assumptions exprWF_safe.
End AguaLWFExprSafe.
