(** Optimized generator observations are obtained from the same shared
    state. The one optional table-relative word array has an explicit base
    equation; the computed allocation supplies all register-pool facts. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64 X64RegFrame AguaL AguaLCompileExpr AguaLCompileContext AguaLHeapView AguaLGen
  AguaLGenContract AguaLGenStoreValue AguaLCommandRegisters AguaLAllocationObservations AguaLTable AguaLCompilerWF
  AguaLTableState AguaLWFExprFacts AguaLEvaluationState.
Import ListNotations X64 X64RegFrame AguaLCompileExpr AguaLCompileContext AguaLHeapView AguaLGen
  AguaLGenContract AguaLGenStoreValue AguaLCommandRegisters AguaLAllocationObservations AguaLTable AguaLCompilerWF
  AguaLTableState AguaLWFExprFacts AguaLEvaluationState.
Set Implicit Arguments.
Module AguaLWFPool.
Definition RelativeTable t w d := match tbl t with
  | Some (a,off)=>wordBase w (AguaL.tier0 a)=descriptor d (Z.of_nat off)|None=>True end.
Theorem relative_table_facts c t w d : tab c=projectTable t -> RelativeTable t w d -> TableFacts (genContext c) w d.
Proof.
  intros Table Rel a off Found; change (tRelative (tab c) a=Some off) in Found; rewrite Table in Found.
  change (tbl64 t a=Some off) in Found; unfold tbl64 in Found; unfold RelativeTable in Rel.
  destruct (tbl t) as [[id pos]|] eqn:Entry; [|discriminate].
  destruct (negb (AguaL.hi a) && Nat.eqb (AguaL.arr a) id) eqn:Selected; [|discriminate].
  inversion Found; subst off; apply andb_true_iff in Selected; destruct Selected as [Hi Id].
  apply negb_true_iff in Hi; apply Nat.eqb_eq in Id; destruct a; cbn [AguaL.arr AguaL.hi] in *; subst; exact Rel.
Qed.
Theorem evaluation_pool_pre c t w l d budget e : EvaluationState c t w l d budget -> RelativeTable t w d ->
  exprWF (localsCount c) t e=true -> PoolPre c w l d e (pool c).
Proof.
  intros State Rel WF; constructor.
  - apply AguaLCommandRegisters.pool_distinct.
  - intro Member; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Member))) eq_refl).
  - apply pool_cached.
  - eapply exprWF_facts; [exact (evaluation_table State)|exact (evaluation_locals State)|exact WF].
  - apply pool_observations; exact (evaluation_allocation State).
  - exact (evaluation_cache State).
  - eapply relative_table_facts; [exact (table_projection (evaluation_table State))|exact Rel].
Qed.
Print Assumptions evaluation_pool_pre.
End AguaLWFPool.
