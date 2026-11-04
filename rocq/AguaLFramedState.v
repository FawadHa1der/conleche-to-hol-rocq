(** One physical invariant at intra-function command boundaries. This records
    the exact local/temporary frame geometry and actual allocator reservation;
    it does not assume call/body execution or initial-layout construction. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLCompileContext AguaLTable AguaLTableState AguaLEvaluationState AguaLStackState
  AguaLCompilerState AguaLStateContext AguaLFlowState AguaLAllocationFacts AguaLReservedFrameRegisters AguaLSteadyRegisters
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLTemporaryFit
  AguaLStatementPost AguaLPhysicalGlobalState.
Import X64Words X64 AguaLCompileContext AguaLTable AguaLTableState AguaLEvaluationState AguaLStackState
  AguaLCompilerState AguaLStateContext AguaLFlowState AguaLAllocationFacts AguaLReservedFrameRegisters AguaLSteadyRegisters
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLTemporaryFit
  AguaLStatementPost AguaLPhysicalGlobalState.
Set Implicit Arguments.
Module AguaLFramedState.
Record FramedState G c l d F budget : Prop := {
  framed_memory : MemRel G (AguaL.heap l) (dmem d);
  framed_compiler : CompilerState c (layoutTable G) (layoutWorld G) l d budget;
  framed_table : U (regs d R15)=Z.of_nat (tableAddress G);
  framed_bounds : FrameBounds G d F;
  framed_locals_fit : LocalsFit c;
  framed_temps_fit : TmpFit (localsCount c) F 0 budget;
  framed_slots_fit : SlotFit c F;
  framed_control : ControlAllocation c
}.
Lemma framed_projection G c l d F budget : FramedState G c l d F budget -> tab c=projectTable (layoutTable G).
Proof. intro State; exact (table_projection (evaluation_table (stack_evaluation (compiler_stack (framed_compiler State))))). Qed.
Lemma framed_evaluation G c l d F budget : FramedState G c l d F budget -> EvaluationState c (layoutTable G) (layoutWorld G) l d budget.
Proof. intro State; exact (stack_evaluation (compiler_stack (framed_compiler State))). Qed.
Theorem framed_after G c c' l l' d u F budget : SamePhysicalContext c c' -> FramedState G c l d F budget ->
  CompilerState c' (layoutTable G) (layoutWorld G) l' u budget -> MemRel G (AguaL.heap l') (dmem u) -> SPost G F d u ->
  FramedState G c' l' u F budget.
Proof.
  intros [Tab [NL [Alloc Tier]]] State Compiler Memory Post; constructor.
  - exact Memory.
  - exact Compiler.
  - rewrite (sp_table Post); exact (framed_table State).
  - eapply spost_frame_bounds; [exact (framed_bounds State)|exact Post].
  - unfold LocalsFit; rewrite NL; exact (framed_locals_fit State).
  - rewrite NL; exact (framed_temps_fit State).
  - unfold SlotFit; rewrite NL,Alloc; exact (framed_slots_fit State).
  - eapply control_allocation_context; [exact Alloc|exact (framed_control State)].
Qed.
Theorem framed_recontext G c c' l d F budget : SamePhysicalContext c c' -> FramedState G c l d F budget ->
  FlowState c' l -> FramedState G c' l d F budget.
Proof.
  intros Same State Flow; eapply framed_after; [exact Same|exact State| |exact (framed_memory State)|apply spost_refl].
  constructor; [eapply physical_context_state; [exact Same|exact (compiler_stack (framed_compiler State))]|
    exact (compiler_relative (framed_compiler State))|exact Flow].
Qed.
Print Assumptions framed_after.
Print Assumptions framed_recontext.
End AguaLFramedState.
