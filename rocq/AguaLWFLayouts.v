(** The finite layout check discharges every expression/condition tier
    adjacency requirement, including the constant-tier packed-load exception. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import AguaL AguaLCompileExpr AguaLCompileContext AguaLTier AguaLExprFacts
  AguaLCondContract AguaLTable AguaLTableFacts AguaLCompilerWF.
Import ListNotations AguaLCompileExpr AguaLCompileContext AguaLTier AguaLExprFacts
  AguaLCondContract AguaLTable AguaLTableFacts AguaLCompilerWF.
Set Implicit Arguments.
Module AguaLWFLayouts.
Lemma tier32WF_layout c t a e : tab c=projectTable t -> tier32Ok t a e=true ->
  (if isT (exprContext c) e then TierLayout (exprContext c) a else
    match e with AguaL.Const _=>True|_=>TierLayout (exprContext c) a end).
Proof.
  intros Table WF; destruct e; cbn [tier32Ok] in WF;
    try solve [assert (Layout:TierLayout (exprContext c) n) by (eapply table_tier_layout; eauto);
      destruct (isT (exprContext c) _); exact Layout];
    try solve [assert (Layout:TierLayout (exprContext c) a) by (eapply table_tier_layout; eauto);
      destruct (isT (exprContext c) _); exact Layout].
  change True; exact I.
Qed.
Theorem exprWF_layouts c t nl e : tab c=projectTable t -> exprWF nl t e=true -> Layouts (exprContext c) e.
Proof.
  intro Table; induction e; intro WF; cbn [Layouts]; try exact I;
    cbn [exprWF] in WF; repeat rewrite andb_true_iff in WF.
  - destruct WF; split; auto.
  - apply IHe; exact (proj2 WF).
  - apply IHe; exact (proj2 WF).
  - destruct WF; split; auto.
  - apply IHe; exact (proj2 WF).
  - destruct WF as [[Dom WF1] WF2]; split; [apply IHe1,WF1|split; [apply IHe2,WF2|eapply table_tier_layout; eauto]].
  - destruct WF as [Dom WF]; split; [apply IHe,WF|eapply table_tier_layout; eauto].
  - apply IHe; exact (proj2 WF).
  - destruct WF as [[Dom WF1] WF2]; split; [apply IHe1,WF1|split; [apply IHe2,WF2|eapply tier32WF_layout; eauto]].
  - destruct WF as [[Dom WF1] WF2]; split; [apply IHe1,WF1|split; [apply IHe2,WF2|eapply table_tier_layout; eauto]].
Qed.
Theorem condWF_layouts c t nl condition : tab c=projectTable t -> condWF nl t condition=true -> LayoutsC (exprContext c) condition.
Proof.
  intro Table; induction condition; cbn [condWF LayoutsC]; intro WF.
  - apply exprWF_layouts with (t:=t) (nl:=nl); [exact Table|exact WF].
  - apply andb_true_iff in WF; intuition.
  - apply andb_true_iff in WF; intuition.
  - auto.
Qed.
Print Assumptions exprWF_layouts.
Print Assumptions condWF_layouts.
End AguaLWFLayouts.
