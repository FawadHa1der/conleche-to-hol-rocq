(** Shared evaluation/stack state from exact upstream TmpFit and Inv.slot.
    Allocated locals need no physical frame slot and zero temporaries need
    no temporary region. The arithmetic local bound comes from actual WF. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLCompileContext AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLEvaluationState AguaLStackState AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalFrame AguaLTemporaryFit AguaLPhysicalFrameFit.
Import X64Words X64 AguaLCompileContext AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLEvaluationState AguaLStackState AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalFrame AguaLTemporaryFit AguaLPhysicalFrameFit.
Set Implicit Arguments.
Module AguaLPhysicalStackFit.
Theorem fit_evaluation_state G c l d F budget : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  LocalsFit c -> TmpFit (localsCount c) F 0 budget -> LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d ->
  EvaluationState c (layoutTable G) (layoutWorld G) l d budget.
Proof.
  intros L M T R B Local Fit Loc Alloc Cache; constructor.
  - apply physical_table_state; assumption.
  - exact Loc.
  - exact Alloc.
  - exact Cache.
  - eapply fit_word_arithmetic; eauto.
  - eapply fit_physical_reserves; eauto.
  - eapply physical_stack_table_safe; [exact L|exact M|exact T|exact R|]. eapply fit_temporary_stack; eauto.
Qed.
Theorem fit_stack_state G c l d F budget : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  LocalsFit c -> TmpFit (localsCount c) F 0 budget -> SlotFit c F ->
  LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d ->
  StackState c (layoutTable G) (layoutWorld G) l d budget.
Proof.
  intros L M T R B Local Fit Slots Loc Alloc Cache; constructor.
  - eapply fit_evaluation_state; eauto.
  - intros x X; eapply physical_stack_table_safe; [exact L|exact M|exact T|exact R|]. eapply fit_local_stack; eauto.
Qed.
Print Assumptions fit_stack_state.
End AguaLPhysicalStackFit.
