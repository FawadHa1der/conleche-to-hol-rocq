(** One expression-independent invariant supplies the exact compileE
    precondition for every well-formed expression within the reserved frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Ownership AguaL AguaLTemps AguaLCompileExpr AguaLCompileContext
  AguaLArithmetic AguaLTier AguaLHeapView AguaLExprFacts AguaLExprContract AguaLAllocationFacts AguaLLocalState
  AguaLTable AguaLCompilerWF AguaLTableState AguaLWFExprFacts AguaLWFLayouts AguaLWFLeafSafe AguaLWFExprSafe.
Import ListNotations X64Words X64 X64Ownership AguaLTemps AguaLCompileExpr AguaLCompileContext
  AguaLArithmetic AguaLTier AguaLHeapView AguaLExprFacts AguaLExprContract AguaLAllocationFacts AguaLLocalState
  AguaLTable AguaLCompilerWF AguaLTableState AguaLWFExprFacts AguaLWFLayouts AguaLWFLeafSafe AguaLWFExprSafe.
Set Implicit Arguments.
Module AguaLEvaluationState.
Record EvaluationState c t w l d budget : Prop := {
  evaluation_table : TableState c t w l d;
  evaluation_locals : LocalsAt c l d;
  evaluation_allocation : AllocationGood c;
  evaluation_cache : CachedTier (exprContext c) l d;
  evaluation_fit : (8*Z.of_nat (localsCount c+budget)<=wordModulus)%Z;
  evaluation_reserved : Reserves (regs d RSP) (localsCount c) budget d;
  evaluation_separate : TableSafe c t w l d (tempRegion (regs d RSP) (localsCount c) 0 budget)
}.
Lemma table_safe_mono c t w l d A B : (forall q,A q -> B q) -> TableSafe c t w l d B -> TableSafe c t w l d A.
Proof.
  intros Sub Safe; constructor.
  - intros a Dom; eapply byteSafe_mono; [exact Sub|exact (safe_table_bytes Safe a Dom)].
  - intros a Dom; eapply wordSafe_mono; [exact Sub|exact (safe_table_words Safe a Dom)].
  - intros g Bound j J Q; apply (safe_table_globals Safe Bound J),Sub,Q.
  - intros j J Q; apply (safe_table_rom Safe J),Sub,Q.
Qed.
Theorem evaluation_expr_pre c t w l d budget e k : EvaluationState c t w l d budget ->
  exprWF (localsCount c) t e=true -> (k+tempsE e<=budget)%nat -> Pre (exprContext c) w l d e k budget.
Proof.
  intros State WF Bound; constructor.
  - exact Bound.
  - exact (evaluation_fit State).
  - exact (evaluation_reserved State).
  - eapply exprWF_facts; [exact (evaluation_table State)|exact (evaluation_locals State)|exact WF].
  - eapply exprWF_safe.
    + exact (table_projection (evaluation_table State)).
    + exact (evaluation_allocation State).
    + eapply table_safe_mono; [|exact (evaluation_separate State)]. unfold footprint; apply temp_mono; lia.
    + unfold footprint; apply locals_temp_safe; pose proof (evaluation_fit State); lia.
    + exact WF.
  - eapply exprWF_layouts; [exact (table_projection (evaluation_table State))|exact WF].
  - exact (evaluation_cache State).
Qed.
Print Assumptions evaluation_expr_pre.
End AguaLEvaluationState.
