(** The actual rbxFree allocation test makes the conditional-abort preload
    preserve the full physical compiler state, not merely condition reads. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLOperands AguaLCompileExpr AguaLCompileContext AguaLLocalTarget AguaLLocalState AguaLTier
  AguaLFreeAbortRegister AguaLEvaluationState AguaLCompilerState AguaLFramedState AguaLPhysicalLayout AguaLPhysicalMemoryState
  AguaLPhysicalGlobalState AguaLProtectedMemory AguaLStatementPost.
Import X64Words X64 AguaLOperands AguaLCompileExpr AguaLCompileContext AguaLLocalTarget AguaLLocalState AguaLTier
  AguaLFreeAbortRegister AguaLEvaluationState AguaLCompilerState AguaLFramedState AguaLPhysicalLayout AguaLPhysicalMemoryState
  AguaLPhysicalGlobalState AguaLProtectedMemory AguaLStatementPost.
Set Implicit Arguments.
Module AguaLFramedAbortRegister.
Lemma preload_spost G F d v : SPost G F d (setReg d RBX v).
Proof. constructor; cbn [regs dmem setReg]; try (rewrite putReg_other by discriminate); try reflexivity; apply pres_refl. Qed.
Lemma preload_locals c l d v : rbxFree c=true -> LocalsAt c l d -> LocalsAt c l (setReg d RBX v).
Proof.
  intros Free Locals x X; specialize (Locals x X); unfold localValue,localRM in *.
  destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc.
  - cbn [operandValue regs setReg] in *; rewrite putReg_other; [exact Locals|].
    intro Eq; subst r; pose proof (@rbx_free_lookup c x RBX Free Alloc); discriminate.
  - cbn [operandValue dmem setReg] in *; rewrite !local_slot_offset; cbn [regs setReg]; rewrite putReg_other by discriminate.
    rewrite local_slot_offset in Locals; exact Locals.
Qed.
Theorem framed_preload G c l d F budget v : LayoutOk G -> FramedState G c l d F budget -> rbxFree c=true ->
  FramedState G c l (setReg d RBX v) F budget.
Proof.
  intros L State Free; pose proof (@preload_spost G F d v) as Post; pose proof (framed_evaluation State) as Eval.
  eapply framed_after with (c:=c) (l:=l) (d:=d);
    [repeat split; reflexivity|exact State| |exact (framed_memory State)|exact Post].
  eapply fit_compiler_state; [exact L|exact (framed_memory State)|exact (framed_projection State)|
    rewrite (sp_table Post); exact (framed_table State)|eapply spost_frame_bounds; [exact (framed_bounds State)|exact Post]|
    exact (framed_locals_fit State)|exact (framed_temps_fit State)|exact (framed_slots_fit State)|
    apply preload_locals; [exact Free|exact (evaluation_locals Eval)]|exact (evaluation_allocation Eval)| |exact (compiler_flow (framed_compiler State))].
  intros x X; cbn [regs setReg]; rewrite putReg_other by discriminate; apply (evaluation_cache Eval),X.
Qed.
Print Assumptions framed_preload.
End AguaLFramedAbortRegister.
