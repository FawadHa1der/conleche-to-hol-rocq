(** Construct the shared copy-loop state from the actual physical command
    invariant and the separate finite source-heap domain invariant. *)
From ConLeche Require Import AguaL AguaLMemoryState AguaLDeclaredHeap AguaLPhysicalLayout AguaLFramedState
  AguaLCompilerState AguaLStackState AguaLEvaluationState AguaLPhysicalMemoryState.
Import AguaLMemoryState AguaLDeclaredHeap AguaLPhysicalLayout AguaLFramedState
  AguaLCompilerState AguaLStackState AguaLEvaluationState AguaLPhysicalMemoryState.
Set Implicit Arguments.
Module AguaLFramedMemory.
Theorem framed_memory_state G c l d F budget : LayoutOk G -> FramedState G c l d F budget ->
  DeclaredHeap (layoutTable G) (AguaL.heap l) -> MemoryState c (layoutTable G) (AguaLPhysicalTableState.AguaLPhysicalTableState.layoutWorld G) l d budget.
Proof.
  intros L State Domain; pose proof (framed_evaluation State) as Eval.
  eapply fit_memory_state; [exact L|exact (framed_memory State)|exact (framed_projection State)|exact (framed_table State)|
    exact (framed_bounds State)|exact (framed_locals_fit State)|exact (framed_temps_fit State)|exact (framed_slots_fit State)|
    exact (evaluation_locals Eval)|exact (evaluation_allocation Eval)|exact (evaluation_cache Eval)|
    exact (compiler_flow (framed_compiler State))|exact Domain].
Qed.
Print Assumptions framed_memory_state.
End AguaLFramedMemory.
