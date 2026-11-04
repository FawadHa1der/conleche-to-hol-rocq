(** Exact unallocated local slots and expression temporaries are writable
    inside the current frame. The actual allocator reserves caller/fuel
    registers, so all assignment selectors obtain protected physical posts. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64FullFrame X64Ownership
  AguaL AguaLCompilerLeaf AguaLTemps AguaLCompileContext AguaLExprContract AguaLLocalTarget AguaLLocalState AguaLAssignmentCommand
  AguaLAssignmentErrorFrames AguaLAllocationFacts AguaLStackState AguaLReservedFrameRegisters
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation AguaLPhysicalFrame AguaLTemporaryFit
  AguaLPhysicalFrameFit AguaLPhysicalPoolPost AguaLProtectedMemory AguaLStatementPost.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64FullFrame X64Ownership
  AguaLCompilerLeaf AguaLTemps AguaLCompileContext AguaLExprContract AguaLLocalTarget AguaLLocalState AguaLAssignmentCommand
  AguaLAssignmentErrorFrames AguaLAllocationFacts AguaLStackState AguaLReservedFrameRegisters
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation AguaLPhysicalFrame AguaLTemporaryFit
  AguaLPhysicalFrameFit AguaLPhysicalPoolPost AguaLProtectedMemory AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPhysicalLocalPost.
Lemma fit_local_writable G c d F x : LayoutOk G -> FrameBounds G d F -> SlotFit c F -> (x<localsCount c)%nat ->
  forall q,localRegion c x d q -> WritableAddress G (frameTop d F) q.
Proof.
  intros L Bounds Slots X q; unfold localRegion; destruct (lookupAlloc x (allocation c)) eqn:Alloc; [contradiction|].
  intros [i [I Eq]]; subst q; pose proof (Slots x X Alloc) as XF.
  unfold WritableAddress,Writable; left; rewrite local_slot_offset,offset_add.
  rewrite (@frame_offset_coordinate G d F (8*x+i)) by (try assumption; lia).
  unfold FrameBounds,frameTop in *; lia.
Qed.
Lemma assignment_frame_post G c m d u F x B : LayoutOk G -> MemRel G m (dmem d) -> AllocationGood c -> ControlAllocation c ->
  StackAddresses G B -> (forall q,B q -> WritableAddress G (frameTop d F) q) ->
  FullFrame (assignRegs c x) B d u -> Keeps d u -> MemRel G m (dmem u) /\ SPost G F d u.
Proof.
  intros L M Good Control Stack Write Fm Keep; split.
  - eapply physical_memory_full_frame; [exact L|exact M|exact Stack|exact Fm|exact Keep].
  - constructor.
    + apply (full_regs Fm); intros [R|R]; [exact (@assignment_stack_free c x R)|exact (@local_stack_free c x Good R)].
    + apply (full_regs Fm); intros [R|R]; [exact (@assignment_control_free c x RBP (or_intror eq_refl) R)|exact (@local_control_free c x RBP Control (or_intror eq_refl) R)].
    + apply (full_regs Fm); intros [R|R]; [exact (@assignment_table_free c x R)|exact (@local_table_free c x Good R)].
    + rewrite (full_regs Fm R14); [lia|]. intros [R|R]; [exact (@assignment_control_free c x R14 (or_introl eq_refl) R)|exact (@local_control_free c x R14 Control (or_introl eq_refl) R)].
    + eapply pres_of_frame; [exact Keep|exact Fm|exact Write].
Qed.
Theorem fit_assignment_post G c m d u F x e : LayoutOk G -> MemRel G m (dmem d) -> FrameBounds G d F ->
  TmpFit (localsCount c) F 0 (tempsE e) -> SlotFit c F -> (x<localsCount c)%nat -> AllocationGood c -> ControlAllocation c ->
  FullFrame (assignRegs c x) (union (footprint (exprContext c) d e 0) (localRegion c x d)) d u -> Keeps d u ->
  MemRel G m (dmem u) /\ SPost G F d u.
Proof.
  intros L M Bounds Fit Slots X Good Control Fm Keep; eapply assignment_frame_post; [exact L|exact M|exact Good|exact Control| | |exact Fm|exact Keep].
  - intros q [Temp|Local].
    + unfold footprint in Temp; eapply fit_temporary_stack; [exact L|exact Bounds|exact Fit|exact Temp].
    + eapply fit_local_stack; [exact L|exact Bounds|exact Slots|exact X|exact Local].
  - intros q [Temp|Local].
    + unfold footprint in Temp; eapply fit_temporary_writable; [exact L|exact Bounds|exact Fit|exact Temp].
    + eapply fit_local_writable; [exact L|exact Bounds|exact Slots|exact X|exact Local].
Qed.
Print Assumptions fit_local_writable.
Print Assumptions fit_assignment_post.
End AguaLPhysicalLocalPost.
