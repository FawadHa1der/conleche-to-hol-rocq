(** Statement frames preserve table/stack bases and, under the actual
    allocator condition, fuel/caller registers. The conditional control
    field records a proved frame implication rather than a machine premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64FullFrame AguaLCompileContext AguaLCommandRegisters AguaLAllocationFacts AguaLAssignmentCommand
  AguaLStableBases AguaLReservedFrameRegisters.
Import ListNotations X64 X64FullFrame AguaLCompileContext AguaLCommandRegisters AguaLAllocationFacts AguaLAssignmentCommand
  AguaLStableBases AguaLReservedFrameRegisters.
Set Implicit Arguments.
Module AguaLSteadyRegisters.
Record Steady c d u : Prop := {
  steady_bases : StableBases d u;
  steady_control : ControlAllocation c -> StableControl d u
}.
Lemma steady_refl c d : Steady c d d.
Proof. constructor; [constructor|intro; constructor]; reflexivity. Qed.
Lemma control_allocation_context c c' : allocation c'=allocation c -> ControlAllocation c -> ControlAllocation c'.
Proof. intros Same Control x r Alloc; rewrite Same in Alloc; exact (Control x r Alloc). Qed.
Theorem steady_context c c' d u : allocation c'=allocation c -> Steady c d u -> Steady c' d u.
Proof.
  intros Same Steady; constructor; [exact (steady_bases Steady)|intro Control; apply (steady_control Steady)].
  eapply control_allocation_context; [symmetry; exact Same|exact Control].
Qed.
Theorem steady_trans c c' d u v : allocation c'=allocation c -> Steady c d u -> Steady c' u v -> Steady c d v.
Proof.
  intros Same First Second; constructor.
  - constructor; [rewrite (stable_stack (steady_bases Second)),(stable_stack (steady_bases First))|
      rewrite (stable_table (steady_bases Second)),(stable_table (steady_bases First))]; reflexivity.
  - intro Control; pose proof (steady_control First Control) as A.
    pose proof (steady_control Second (@control_allocation_context c c' Same Control)) as B; constructor;
      [rewrite (stable_fuel B),(stable_fuel A)|rewrite (stable_caller B),(stable_caller A)]; reflexivity.
Qed.
Theorem pool_steady c d u A : FullFrame (fun r=>In r (pool c)) A d u -> Steady c d u.
Proof. intro Frame; constructor; [eapply pool_stable_bases; exact Frame|intro; eapply pool_stable_control; exact Frame]. Qed.
Theorem assignment_steady c x e d u value : AllocationGood c -> AssignmentResult c x e d value u -> Steady c d u.
Proof.
  intros Good Result; constructor; [eapply assignment_stable_bases; eauto|intro Control; eapply assignment_stable_control; eauto].
Qed.
Print Assumptions steady_trans.
Print Assumptions assignment_steady.
End AguaLSteadyRegisters.
