(** Compiler control-flow metadata changes do not alter the concrete shared
    state relation. This connects sequential, branch and loop contexts to
    the same checked allocation and descriptor/frame layout. *)
From ConLeche Require Import AguaLCompileContext AguaLTableState AguaLEvaluationState AguaLStackState.
Import AguaLCompileContext AguaLTableState AguaLEvaluationState AguaLStackState.
Set Implicit Arguments.
Module AguaLStateContext.
Definition SamePhysicalContext c c' := tab c'=tab c /\ localsCount c'=localsCount c /\
  allocation c'=allocation c /\ tierVariable c'=tierVariable c.
Theorem physical_context_state c c' t w l d budget : SamePhysicalContext c c' -> StackState c t w l d budget -> StackState c' t w l d budget.
Proof.
  destruct c,c'; unfold SamePhysicalContext; cbn [tab localsCount allocation tierVariable].
  intros [Table [Locals [Alloc Tier]]]; subst; intros [Eval Separate]; constructor.
  - destruct Eval as [Heap Locals Good Cache Fit Reserved Safe]; constructor; try assumption.
    + destruct Heap; constructor; assumption.
    + destruct Good; constructor; assumption.
    + destruct Safe; constructor; assumption.
  - intros x X; destruct (Separate x X); constructor; assumption.
Qed.
Theorem state_withFacts c t w l d budget facts : StackState c t w l d budget -> StackState (withFacts c facts) t w l d budget.
Proof. apply physical_context_state; repeat split; reflexivity. Qed.
Theorem state_withBreakFacts c t w l d budget target facts : StackState c t w l d budget -> StackState (withBreakFacts c target facts) t w l d budget.
Proof. apply physical_context_state; repeat split; reflexivity. Qed.
Theorem state_withoutFacts c t w l d budget facts : StackState (withFacts c facts) t w l d budget -> StackState c t w l d budget.
Proof. apply physical_context_state; repeat split; reflexivity. Qed.
Theorem state_withoutBreakFacts c t w l d budget target facts : StackState (withBreakFacts c target facts) t w l d budget -> StackState c t w l d budget.
Proof. apply physical_context_state; repeat split; reflexivity. Qed.
Print Assumptions state_withBreakFacts.
End AguaLStateContext.
