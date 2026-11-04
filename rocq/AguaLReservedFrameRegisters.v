(** The actual checked allocator reserves R14 (execution fuel) and RBP
    (caller frame). These concrete allocation facts close a stronger frame
    obligation needed by loops and calls; AllocationGood alone is weaker. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import X64 X64Frames X64FullFrame AguaL AguaLCompileContext AguaLCommandRegisters AguaLLocalTarget
  AguaLLocalUpdate AguaLAssignmentCommand AguaLFunctionAllocation AguaLFunctionAllocationFacts.
Import ListNotations X64 X64Frames X64FullFrame AguaLCompileContext AguaLCommandRegisters AguaLLocalTarget
  AguaLLocalUpdate AguaLAssignmentCommand AguaLFunctionAllocation AguaLFunctionAllocationFacts.
Set Implicit Arguments.
Module AguaLReservedFrameRegisters.
Definition ControlAllocation c := forall x r,lookupAlloc x (allocation c)=Some r -> r<>R14 /\ r<>RBP.
Record StableControl d u : Prop := {
  stable_fuel : regs u R14=regs d R14;
  stable_caller : regs u RBP=regs d RBP
}.
Theorem function_control_allocation c fd : allocation c=functionAllocation fd -> ControlAllocation c.
Proof.
  intros Alloc x r Lookup; rewrite Alloc in Lookup; unfold functionAllocation in Lookup.
  destruct (negb (AguaLAllocationUses.AguaLAllocationUses.stmtCalls (AguaL.body fd)) &&
    allocOk (AguaL.nparams fd) (leafAllocation fd) && tierFree (tierOf fd) (leafAllocation fd)) eqn:Selected; [|discriminate].
  rewrite !andb_true_iff in Selected; destruct Selected as [[_ Ok] _].
  destruct (@allocOk_components (AguaL.nparams fd) (leafAllocation fd) Ok) as [Members _].
  pose proof (@lookupAlloc_member x (leafAllocation fd) r Lookup) as Member.
  destruct (Members x r Member) as [Reg _]; cbn [allocRegisters In] in Reg; intuition congruence.
Qed.
Theorem pool_stable_control c d u A : FullFrame (fun r=>In r (pool c)) A d u -> StableControl d u.
Proof.
  intro Frame; constructor; apply (full_regs Frame); intro Q.
  - exact (proj1 (proj2 (proj2 (@pool_no_reserved c R14 Q))) eq_refl).
  - exact (proj1 (proj2 (@pool_no_reserved c RBP Q)) eq_refl).
Qed.
Lemma assignment_control_free c x r : r=R14 \/ r=RBP -> ~assignmentRegisters c x r.
Proof.
  intros R [Pool|[Scratch|[_ Eq]]].
  - destruct (@pool_no_reserved c r Pool) as [_ [BP [Fuel _]]]; destruct R; contradiction.
  - unfold scratch in Scratch; intuition congruence.
  - unfold X64RegFrame.X64RegFrame.oneReg in Eq; intuition congruence.
Qed.
Lemma local_control_free c x r : ControlAllocation c -> r=R14 \/ r=RBP -> ~localRegisters c x r.
Proof.
  intros Control Reserved; unfold localRegisters; destruct (lookupAlloc x (allocation c)) as [q|] eqn:Lookup; [|tauto].
  unfold X64RegFrame.X64RegFrame.oneReg; intro Eq; subst q; destruct (Control x r Lookup); destruct Reserved; contradiction.
Qed.
Theorem assignment_stable_control c x e d u value : ControlAllocation c -> AssignmentResult c x e d value u -> StableControl d u.
Proof.
  intros Control Result; constructor; apply (full_regs (local_update_frame Result)); intros [R|R].
  - exact (@assignment_control_free c x R14 (or_introl eq_refl) R).
  - exact (@local_control_free c x R14 Control (or_introl eq_refl) R).
  - exact (@assignment_control_free c x RBP (or_intror eq_refl) R).
  - exact (@local_control_free c x RBP Control (or_intror eq_refl) R).
Qed.
Print Assumptions function_control_allocation.
Print Assumptions assignment_stable_control.
End AguaLReservedFrameRegisters.
