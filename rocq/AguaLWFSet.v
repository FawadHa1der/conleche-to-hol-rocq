(** The exact assignment selectors obtain their generator, in-place,
    allocated-target and fallback contracts from WF and the shared state. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import X64 X64RegFrame AguaL AguaLGenObserve AguaLGenContract AguaLGenStoreValue AguaLGenInto
  AguaLCompileContext AguaLCompileValues AguaLGenSet AguaLAssignmentCommand AguaLAllocationFacts AguaLAllocationObservations
  AguaLCommandRegisters AguaLRegisterArgsFacts AguaLDirectReturnFacts AguaLCompilerWF AguaLTableState AguaLWFLayouts
  AguaLEvaluationState AguaLStackState AguaLWFPool.
Import ListNotations X64 X64RegFrame AguaLGenObserve AguaLGenContract AguaLGenStoreValue AguaLGenInto
  AguaLCompileContext AguaLCompileValues AguaLGenSet AguaLAssignmentCommand AguaLAllocationFacts AguaLAllocationObservations
  AguaLCommandRegisters AguaLRegisterArgsFacts AguaLDirectReturnFacts AguaLCompilerWF AguaLTableState AguaLWFLayouts
  AguaLEvaluationState AguaLStackState AguaLWFPool.
Set Implicit Arguments.
Module AguaLWFSet.
Lemma pool_rax_pre c w l d e : PoolPre c w l d e (pool c) -> Pre (genContext c) w l d e RAX (without RAX (pool c)).
Proof.
  intro P; constructor.
  - apply without_distinct; exact (AguaLGenStoreValue.pool_distinct P).
  - intro Q; exact (pool_table P (@rax_pool_subset c R15 Q)).
  - intros x X Q; exact (pool_tier P X (@rax_pool_subset c RSI Q)).
  - exact (pool_source P).
  - eapply regSafe_mono; [exact (@rax_pool_subset c)|exact (pool_registers P)].
  - exact (pool_cache P).
  - exact (pool_relative P).
Qed.
Theorem allocated_into_pre c w l d x e r : AllocationGood c -> lookupAlloc x (allocation c)=Some r ->
  PoolPre c w l d e (pool c) -> IntoPre c w l d e r (pool c).
Proof.
  intros Good Alloc P; unfold IntoPre; destruct (readsReg (allocation c) r e) eqn:Read; [apply pool_rax_pre,P|].
  destruct (@allocation_reserved c Good x r Alloc) as [Scratch [SP [Table Tier]]]; constructor.
  - constructor; [eapply allocated_pool_free; eauto|exact (AguaLGenStoreValue.pool_distinct P)].
  - intros [Eq|Member]; [congruence|exact (pool_table P Member)].
  - intros y Y [Eq|Member]; [apply Tier; [change (tierVariable c=Some y) in Y; congruence|congruence]|exact (pool_tier P Y Member)].
  - exact (pool_source P).
  - eapply regSafe_mono with (B:=regUnion (oneReg r) (fun q=>In q (pool c))).
    + intros q [Eq|Member]; [left; unfold oneReg; symmetry; exact Eq|right; exact Member].
    + apply regSafe_union; [apply readsReg_false_safe; assumption|exact (pool_registers P)].
  - exact (pool_cache P).
  - exact (pool_relative P).
Qed.
Theorem evaluation_set_pre c t w l d budget x e : EvaluationState c t w l d budget -> RelativeTable t w d ->
  (x<localsCount c)%nat -> exprWF (localsCount c) t e=true -> SetPre c w l d x e.
Proof.
  intros State Rel X WF; pose proof (@evaluation_pool_pre c t w l d budget e State Rel WF) as Pool; constructor.
  - exact Pool.
  - eapply exprWF_layouts; [exact (table_projection (evaluation_table State))|exact WF].
  - apply locals_owned with (l:=l); [exact (evaluation_locals State)|exact X].
  - destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc.
    + eapply allocated_into_pre; [exact (evaluation_allocation State)|exact Alloc|exact Pool].
    + apply pool_rax_pre,Pool.
Qed.
Theorem evaluation_assignment_pre c t w l d budget x e : EvaluationState c t w l d budget -> RelativeTable t w d ->
  (x<localsCount c)%nat -> exprWF (localsCount c) t e=true -> (AguaLTemps.AguaLTemps.tempsE e<=budget)%nat ->
  AssignmentPre c w l d x e budget.
Proof.
  intros State Rel X WF Bound; split.
  - eapply evaluation_expr_pre; [exact State|exact WF|exact Bound].
  - eapply evaluation_set_pre; eauto.
Qed.
Print Assumptions evaluation_assignment_pre.
End AguaLWFSet.
