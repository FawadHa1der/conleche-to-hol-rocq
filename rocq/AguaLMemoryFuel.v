(** The actual R14 fuel decrement preserves the shared memory/compiler
    invariant under the checked allocator's reserved-register condition. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64RegFrame X64FullFrame AguaLOperands AguaL AguaLCompileContext AguaLCompileExpr AguaLHeapView AguaLLocalTarget AguaLLocalState
  AguaLCompilerFuel AguaLFuelCommand AguaLTier AguaLTableStateFrames AguaLEvaluationState AguaLStackState AguaLCompilerState AguaLWFPool
  AguaLStableBases AguaLWriteSeparation AguaLAddressLayout AguaLMemoryState AguaLReservedFrameRegisters.
Import ListNotations X64 X64RegFrame X64FullFrame AguaLOperands AguaLCompileContext AguaLCompileExpr AguaLHeapView AguaLLocalTarget AguaLLocalState
  AguaLCompilerFuel AguaLFuelCommand AguaLTier AguaLTableStateFrames AguaLEvaluationState AguaLStackState AguaLCompilerState AguaLWFPool
  AguaLStableBases AguaLWriteSeparation AguaLAddressLayout AguaLMemoryState AguaLReservedFrameRegisters.
Set Implicit Arguments.
Module AguaLMemoryFuel.
Lemma burned_bases d : StableBases d (burned d).
Proof. constructor; apply burned_frame; discriminate. Qed.
Lemma burned_locals c l d : ControlAllocation c -> LocalsAt c l d -> LocalsAt c l (burned d).
Proof.
  intros Control Locals x X; specialize (Locals x X); unfold localValue,localRM in *.
  destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc.
  - cbn [operandValue] in *; rewrite (burned_frame d (proj1 (Control x r Alloc))); exact Locals.
  - cbn [operandValue] in *; unfold localSlot; rewrite (stable_local_address _ (burned_bases d)),burned_memory; exact Locals.
Qed.
Theorem stack_burned c t w l d budget : ControlAllocation c -> StackState c t w l d budget -> StackState c t w l (burned d) budget.
Proof.
  intros Control State; pose proof (stack_evaluation State) as Eval; constructor.
  - constructor.
    + eapply table_state_regFrame; [exact (evaluation_table Eval)|apply burned_regFrame|unfold oneReg; discriminate].
    + apply burned_locals; [exact Control|exact (evaluation_locals Eval)].
    + exact (evaluation_allocation Eval).
    + intros x X; change (regs (burned d) RSI=tierBit (AguaL.locals l x)); rewrite burned_frame by discriminate; apply (evaluation_cache Eval),X.
    + exact (evaluation_fit Eval).
    + rewrite burned_frame by discriminate; exact (evaluation_reserved Eval).
    + rewrite burned_frame by discriminate; eapply table_safe_regFrame; [exact (evaluation_separate Eval)|apply burned_regFrame|unfold oneReg; discriminate].
  - intros x X; pose proof (stack_separate State X) as Separate; unfold localRegion,localSlot in Separate|-*.
    destruct (lookupAlloc x (allocation c)) as [r|].
    + eapply table_safe_regFrame; [exact Separate|apply burned_regFrame|unfold oneReg; discriminate].
    + rewrite (stable_local_address _ (burned_bases d)); eapply table_safe_regFrame;
        [exact Separate|apply burned_regFrame|unfold oneReg; discriminate].
Qed.
Theorem memory_burned c t w l d budget : ControlAllocation c -> MemoryState c t w l d budget -> MemoryState c t w l (burned d) budget.
Proof.
  intros Control State; constructor.
  - constructor.
    + apply stack_burned; [exact Control|exact (compiler_stack (memory_compiler State))].
    + pose proof (compiler_relative (memory_compiler State)) as Relative; unfold RelativeTable in *.
      destruct (AguaLTable.AguaLTable.tbl t) as [[a off]|]; [rewrite (stable_descriptor _ (burned_bases d)); exact Relative|exact I].
    + exact (compiler_flow (memory_compiler State)).
  - exact (memory_domain State).
  - eapply write_separation_preserved; [exact (memory_separate State)|split; reflexivity|apply burned_bases].
  - eapply address_layout_preserved; [exact (memory_layout State)|split; reflexivity|apply burned_bases].
Qed.
Print Assumptions memory_burned.
End AguaLMemoryFuel.
