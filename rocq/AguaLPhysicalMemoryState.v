(** Construct the complete shared data-command invariant from upstream
    physical frame and memory observations. DeclaredHeap remains a source
    domain invariant; no additional physical-separation hypotheses occur. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLCompileContext AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLDeclaredHeap AguaLFlowState AguaLCompilerState AguaLMemoryState AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalRelative AguaLPhysicalFrame AguaLTemporaryFit AguaLPhysicalStackFit AguaLPhysicalWriteSeparation.
Import X64Words X64 AguaLCompileContext AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLDeclaredHeap AguaLFlowState AguaLCompilerState AguaLMemoryState AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalRelative AguaLPhysicalFrame AguaLTemporaryFit AguaLPhysicalStackFit AguaLPhysicalWriteSeparation.
Set Implicit Arguments.
Module AguaLPhysicalMemoryState.
Theorem fit_compiler_state G c l d F budget : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  LocalsFit c -> TmpFit (localsCount c) F 0 budget -> SlotFit c F ->
  LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d -> FlowState c l ->
  CompilerState c (layoutTable G) (layoutWorld G) l d budget.
Proof.
  intros L M T R Bounds Local Fit Slots Loc Alloc Cache Flow; constructor.
  - eapply fit_stack_state; eauto.
  - apply physical_relative_table; assumption.
  - exact Flow.
Qed.
Theorem fit_memory_state G c l d F budget : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  LocalsFit c -> TmpFit (localsCount c) F 0 budget -> SlotFit c F ->
  LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d -> FlowState c l -> DeclaredHeap (layoutTable G) (AguaL.heap l) ->
  MemoryState c (layoutTable G) (layoutWorld G) l d budget.
Proof.
  intros L M T R Bounds Local Fit Slots Loc Alloc Cache Flow Domain; constructor.
  - eapply fit_compiler_state; eauto.
  - exact Domain.
  - eapply physical_write_separation; eauto.
  - apply physical_address_layout; assumption.
Qed.
Print Assumptions fit_compiler_state.
Print Assumptions fit_memory_state.
End AguaLPhysicalMemoryState.
