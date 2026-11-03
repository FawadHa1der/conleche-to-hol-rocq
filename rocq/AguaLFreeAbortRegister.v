(** The conditional-abort optimization may preload RBX only when the finite
    allocation test says it is unused. That test preserves all source
    expression and condition observations, including the condition contract. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import X64 X64Frames X64RegFrame X64FullFrame AguaL AguaLCompileExpr AguaLGen
  AguaLGenObserve AguaLGenContract AguaLFullObserve AguaLCompileCond AguaLCondContract
  AguaLCompileContext AguaLCompileValues AguaLCommandRegisters AguaLConditionCommand.
Import ListNotations X64 X64Frames X64RegFrame X64FullFrame AguaLCompileExpr AguaLGen
  AguaLGenObserve AguaLFullObserve AguaLCompileCond AguaLCondContract AguaLCompileContext AguaLCompileValues
  AguaLCommandRegisters AguaLConditionCommand.
Set Implicit Arguments.
Module AguaLFreeAbortRegister.
Lemma rbx_free_lookup c x r : rbxFree c=true -> lookupAlloc x (allocation c)=Some r -> regEq r RBX=false.
Proof.
  unfold rbxFree; intros Free Alloc; apply negb_true_iff in Free.
  destruct (regEq r RBX) eqn:Equal; [|reflexivity].
  assert (Present : existsb (fun xr=>regEq (snd xr) RBX) (allocation c)=true).
  { apply existsb_exists; exists (x,r); split; [eapply lookupAlloc_member; exact Alloc|exact Equal]. }
  congruence.
Qed.
Lemma rbx_free_reads c e : rbxFree c=true -> readsReg (allocation c) RBX e=false.
Proof.
  intro Free; induction e; cbn [readsReg]; try reflexivity; try rewrite IHe; try rewrite IHe1,IHe2; try reflexivity.
  destruct (lookupAlloc n (allocation c)) as [r|] eqn:Alloc; [eapply rbx_free_lookup; eauto|reflexivity].
Qed.
Lemma rbx_free_expr c e : rbxFree c=true -> RegSafe (exprContext c) e (oneReg RBX).
Proof. intro Free; apply readsReg_false_safe; [discriminate|discriminate|apply rbx_free_reads,Free]. Qed.
Lemma rbx_free_condition c condition : rbxFree c=true -> RegSafeC (exprContext c) condition (oneReg RBX).
Proof.
  intro Free; induction condition; cbn [RegSafeC]; try tauto.
  apply rbx_free_expr,Free.
Qed.
Lemma condition_facts_regFrame ctx w l condition d t A : RegFrame A d t -> ~A R15 ->
  RegSafeC ctx condition A -> FactsC ctx w l d condition -> FactsC ctx w l t condition.
Proof.
  intros Frame Table; induction condition; cbn [FactsC RegSafeC]; intros Safe Facts;
    [eapply facts_regFrame; eauto|tauto|tauto|apply IHcondition; assumption].
Qed.
Theorem condition_pre_rbx c w l d condition budget v : rbxFree c=true ->
  ConditionPre c w l d condition budget -> ConditionPre c w l (setReg d RBX v) condition budget.
Proof.
  intros Free P; pose proof (@rf_reg d RBX v) as F.
  assert (Table : ~oneReg RBX R15) by (unfold oneReg; discriminate).
  pose proof (@rbx_free_condition c condition Free) as Safe.
  constructor.
  - exact (pre_bound P).
  - exact (pre_fit P).
  - cbn [regs setReg]; rewrite putReg_other by discriminate; exact (pre_reserved P).
  - eapply condition_facts_regFrame; [exact F|exact Table|exact Safe|exact (pre_facts P)].
  - unfold regionOf; cbn [regs setReg]; rewrite putReg_other by discriminate.
    eapply safeC_full with (B:=regionOf (genContext c) d condition 0); [apply full_from_register; exact F|exact Table|exact Safe|exact (pre_safe P)].
  - exact (pre_registers P).
  - exact (pre_layouts P).
  - exact (pre_distinct P).
  - exact (pre_table_reg P).
  - exact (pre_stack_reg P).
  - exact (pre_tier_reg P).
  - eapply cachedTier_regFrame; [exact F|unfold oneReg; discriminate|exact (pre_cached P)].
  - eapply AguaLGenContract.tableFacts_frame; [exact F|exact Table|exact (pre_relative P)].
  - exact (pre_scratch P).
Qed.
Lemma pool_no_rbx c : ~In RBX (pool c).
Proof.
  unfold pool,registerPool; rewrite in_app_iff; intros [R|R]; [cbn in R; intuition discriminate|].
  apply filter_In in R; destruct R as [R _]; cbn in R; intuition discriminate.
Qed.
Print Assumptions condition_pre_rbx.
End AguaLFreeAbortRegister.
