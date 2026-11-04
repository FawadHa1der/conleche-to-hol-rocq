(** The exact initialization footprint stays within actual unallocated
    frame slots. This derives protected caller memory and full MemRel,
    including the zero-frame case, from concrete initialization effects. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64MemoryFrames X64Frames X64FullFrame X64RegFrame X64Ownership
  AguaL AguaLCompileContext AguaLLocalTarget AguaLLocalState AguaLAllocationFacts AguaLReservedFrameRegisters
  AguaLZeroEntry AguaLFunctionLocals AguaLFullFunctionEntry AguaLTightFunctionLocals
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalFrameFit AguaLTemporaryFit
  AguaLPhysicalPoolPost AguaLProtectedMemory AguaLStatementPost.
Import ListNotations X64Words X64 X64MemoryFrames X64Frames X64FullFrame X64RegFrame X64Ownership
  AguaLCompileContext AguaLLocalTarget AguaLLocalState AguaLAllocationFacts AguaLReservedFrameRegisters
  AguaLZeroEntry AguaLFunctionLocals AguaLFullFunctionEntry AguaLTightFunctionLocals
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalFrameFit AguaLTemporaryFit
  AguaLPhysicalPoolPost AguaLProtectedMemory AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPhysicalInitializationPost.
Lemma initialization_control_free c fd r : AllocationGood c -> ControlAllocation c ->
  In r [RSP;RBP;R14;R15] -> ~initializationRegisters c fd r.
Proof.
  intros Good Control Reserved [RSI|[RAX|[x [_ Local]]]];
    try (unfold oneReg in *; cbn [In] in Reserved; intuition congruence).
  unfold localRegisters in Local; destruct (lookupAlloc x (allocation c)) as [q|] eqn:Alloc; [|contradiction].
  unfold oneReg in Local; subst q.
  destruct (@allocation_reserved c Good x r Alloc) as [_ [SP [Table _]]].
  destruct (Control x r Alloc) as [Fuel Caller]; cbn [In] in Reserved; intuition congruence.
Qed.
Lemma fit_local_writable G c d F x : LayoutOk G -> FrameBounds G d F -> SlotFit c F -> (x<localsCount c)%nat ->
  forall q,localRegion c x d q -> WritableAddress G (frameTop d F) q.
Proof.
  intros L Bounds Slots X q; unfold localRegion; destruct (lookupAlloc x (allocation c)) eqn:Alloc; [contradiction|].
  intros [b [Byte Eq]]; subst q; pose proof (Slots x X Alloc) as Fits.
  rewrite local_slot_offset; unfold WritableAddress; rewrite offset_add.
  rewrite (@frame_offset_coordinate G d F (8*x+b)) by (try assumption; lia).
  unfold Writable; left; unfold FrameBounds,frameTop in *; lia.
Qed.
Theorem physical_initialization_post G c fd l d u F : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  FrameBounds G d F -> localsCount c=AguaL.nlocals fd -> SlotFit c F -> AllocationGood c -> ControlAllocation c ->
  FullFrame (initializationRegisters c fd) (tightEntryMemory c fd d) d u -> Keeps d u ->
  MemRel G (AguaL.heap l) (dmem u) /\ SPost G F d u.
Proof.
  intros L Memory Bounds NL Slots Good Control Frame Keep; split.
  - eapply physical_memory_full_frame; [exact L|exact Memory| |exact Frame|exact Keep].
    intros q [x [X Region]]; apply in_seq in X; eapply fit_local_stack with (x:=x); [exact L|exact Bounds|exact Slots|rewrite NL; lia|exact Region].
  - constructor.
    + apply (full_regs Frame),initialization_control_free; [exact Good|exact Control|cbn [In]; auto].
    + apply (full_regs Frame),initialization_control_free; [exact Good|exact Control|cbn [In]; auto].
    + apply (full_regs Frame),initialization_control_free; [exact Good|exact Control|cbn [In]; auto].
    + rewrite (full_regs Frame R14); [lia|apply initialization_control_free; [exact Good|exact Control|cbn [In]; auto]].
    + eapply pres_of_frame; [exact Keep|exact Frame|].
      intros q [x [X Region]]; apply in_seq in X; eapply fit_local_writable with (x:=x); [exact L|exact Bounds|exact Slots|rewrite NL; lia|exact Region].
Qed.
Print Assumptions physical_initialization_post.
End AguaLPhysicalInitializationPost.
