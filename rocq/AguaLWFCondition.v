(** Actual condition WF and the shared state supply every short-circuit
    compiler observation, layout, separation, allocation and frame premise. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64 X64Frames AguaL AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLExprFacts
  AguaLCondContract AguaLConditionCommand AguaLAllocationFacts AguaLCommandRegisters AguaLLocalState AguaLHeapView
  AguaLCompilerWF AguaLTableState AguaLWFExprFacts AguaLWFExprSafe AguaLWFLeafSafe AguaLWFLayouts AguaLAllocationObservations
  AguaLEvaluationState AguaLWFPool AguaLDirectReturnFacts.
Import ListNotations X64 X64Frames AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLExprFacts
  AguaLCondContract AguaLConditionCommand AguaLAllocationFacts AguaLCommandRegisters AguaLLocalState AguaLHeapView
  AguaLCompilerWF AguaLTableState AguaLWFExprFacts AguaLWFExprSafe AguaLWFLeafSafe AguaLWFLayouts AguaLAllocationObservations
  AguaLEvaluationState AguaLWFPool AguaLDirectReturnFacts.
Set Implicit Arguments.
Module AguaLWFCondition.
Lemma condWF_facts c t w l d condition : TableState c t w l d -> LocalsAt c l d ->
  condWF (localsCount c) t condition=true -> FactsC (exprContext c) w l d condition.
Proof.
  intros State Locals; induction condition; cbn [condWF FactsC]; intro WF.
  - eapply exprWF_facts; [exact State|exact Locals|exact WF].
  - apply andb_true_iff in WF; intuition.
  - apply andb_true_iff in WF; intuition.
  - auto.
Qed.
Lemma condWF_safe c t w l d condition A : AguaLCompileContext.tab c=AguaLTable.AguaLTable.projectTable t -> AllocationGood c ->
  TableSafe c t w l d A -> LocalsSafe c d A -> condWF (localsCount c) t condition=true -> SafeC (exprContext c) w l d condition A.
Proof.
  intros Table Good Safe Locals; induction condition; cbn [condWF SafeC]; intro WF.
  - eapply exprWF_safe; [exact Table|exact Good|exact Safe|exact Locals|exact WF].
  - apply andb_true_iff in WF; intuition.
  - apply andb_true_iff in WF; intuition.
  - auto.
Qed.
Lemma condition_pool_observations c condition : AllocationGood c -> RegSafeC (exprContext c) condition (fun r=>In r (pool c)).
Proof. intro Good; induction condition; cbn [RegSafeC]; try (split; assumption); try assumption; apply pool_observations,Good. Qed.
Theorem evaluation_condition_pre c t w l d budget condition : EvaluationState c t w l d budget -> RelativeTable t w d ->
  condWF (localsCount c) t condition=true -> (tempsC condition<=budget)%nat -> ConditionPre c w l d condition budget.
Proof.
  intros State Rel WF Bound; constructor.
  - exact Bound.
  - exact (evaluation_fit State).
  - exact (evaluation_reserved State).
  - eapply condWF_facts; [exact (evaluation_table State)|exact (evaluation_locals State)|exact WF].
  - eapply condWF_safe.
    + exact (table_projection (evaluation_table State)).
    + exact (evaluation_allocation State).
    + eapply table_safe_mono; [|exact (evaluation_separate State)]; unfold regionOf; apply temp_mono; lia.
    + unfold regionOf; apply locals_temp_safe; pose proof (evaluation_fit State); change
        (8*Z.of_nat (localsCount c+0+tempsC condition)<=X64Words.X64Words.wordModulus)%Z; lia.
    + exact WF.
  - apply condition_pool_observations; exact (evaluation_allocation State).
  - eapply condWF_layouts; [exact (table_projection (evaluation_table State))|exact WF].
  - apply pool_distinct.
  - intro Member; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Member))) eq_refl).
  - intro Member; exact (proj1 (@pool_no_reserved c RSP Member) eq_refl).
  - apply pool_cached.
  - exact (evaluation_cache State).
  - eapply relative_table_facts; [exact (table_projection (evaluation_table State))|exact Rel].
  - apply scratch_in_pool.
Qed.
Print Assumptions evaluation_condition_pre.
End AguaLWFCondition.
