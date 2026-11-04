(** Derive all fifteen expression representation obligations structurally
    from the compiler WF check and the shared finite table/local invariant. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import AguaL AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLHeapView AguaLExprFacts
  AguaLLocalState AguaLTable AguaLTableFacts AguaLCompilerWF AguaLTableState AguaLWFLeaf.
Import ListNotations AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLHeapView AguaLExprFacts
  AguaLLocalState AguaLTable AguaLTableFacts AguaLCompilerWF AguaLTableState AguaLWFLeaf.
Set Implicit Arguments.
Module AguaLWFExprFacts.
Theorem table_selected c t w l d a e : TableState c t w l d -> dom64 t (tier1 a)=true ->
  SelectedFacts (exprContext c) w l d a e.
Proof.
  intros State Dom; unfold SelectedFacts; destruct (AguaL.evalE e l); [|exact I].
  apply (table_words State); apply table_tier_domain,Dom.
Qed.
Theorem table_selected32 c t w l d a e : TableState c t w l d -> tier32Ok t a e=true ->
  SelectedFacts (exprContext c) w l d a e.
Proof.
  intros State Dom; destruct e; cbn [tier32Ok] in Dom; try solve [eapply table_selected; eauto].
  change (WordFacts (exprContext c) w l d (AguaL.tierA a w0)); apply (table_words State),Dom.
Qed.
Theorem exprWF_facts c t w l d e : TableState c t w l d -> LocalsAt c l d ->
  exprWF (localsCount c) t e=true -> Facts (exprContext c) w l d e.
Proof.
  intros State Locals; induction e; intro WF; cbn [Facts];
    try solve [eapply simpleWF_facts; [exact State|exact Locals|exact WF|reflexivity]];
    cbn [exprWF] in WF; repeat rewrite andb_true_iff in WF.
  - destruct WF; split; auto.
  - destruct WF as [Dom WF]; split; [apply IHe,WF|apply (table_bytes State),Dom].
  - destruct WF as [Dom WF]; split; [apply IHe,WF|apply (table_words State),Dom].
  - destruct WF; split; auto.
  - destruct WF as [Dom WF]; split; [apply IHe,WF|eapply table_literal; eauto].
  - destruct WF as [[Dom WF1] WF2]; split; [apply IHe1,WF1|split; [apply IHe2,WF2|eapply table_selected; eauto]].
  - destruct WF as [Dom WF]; split; [apply IHe,WF|eapply table_selected; eauto].
  - destruct WF as [Dom WF]; split; [apply IHe,WF|eapply table_source; eauto].
  - destruct WF as [[Dom WF1] WF2]; split; [apply IHe1,WF1|split; [apply IHe2,WF2|eapply table_selected32; eauto]].
  - destruct WF as [[Dom WF1] WF2]; split; [apply IHe1,WF1|split; [apply IHe2,WF2|eapply table_selected; eauto]].
Qed.
Print Assumptions exprWF_facts.
End AguaLWFExprFacts.
