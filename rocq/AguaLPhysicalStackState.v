(** The actual physical MemRel and Inv frame bounds discharge all heap,
    temporary-ownership, and separation fields of the shared StackState. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLCompileContext AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLEvaluationState AguaLStackState AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalFrame.
Import X64Words X64 AguaLCompileContext AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLEvaluationState AguaLStackState AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalFrame.
Set Implicit Arguments.
Module AguaLPhysicalStackState.
Theorem physical_evaluation_state G c l d F budget : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  (localsCount c+budget<=F)%nat -> LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d ->
  EvaluationState c (layoutTable G) (layoutWorld G) l d budget.
Proof.
  intros L M T R B Fit Loc Alloc Cache; constructor.
  - apply physical_table_state; assumption.
  - exact Loc.
  - exact Alloc.
  - exact Cache.
  - eapply physical_frame_fit; eauto.
  - eapply physical_reserves; eauto.
  - eapply physical_stack_table_safe; [exact L|exact M|exact T|exact R|].
    eapply temporary_stack_addresses; [exact L|exact B|lia].
Qed.
Theorem physical_stack_state G c l d F budget : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  (localsCount c+budget<=F)%nat -> LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d ->
  StackState c (layoutTable G) (layoutWorld G) l d budget.
Proof.
  intros L M T R B Fit Loc Alloc Cache; constructor.
  - eapply physical_evaluation_state; eauto.
  - intros x X; eapply physical_stack_table_safe; [exact L|exact M|exact T|exact R|].
    eapply local_stack_addresses; [exact L|exact B|lia|exact X].
Qed.
Print Assumptions physical_stack_state.
End AguaLPhysicalStackState.
