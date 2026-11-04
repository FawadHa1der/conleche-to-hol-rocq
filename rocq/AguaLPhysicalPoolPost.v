(** Actual allocator scratch-pool frames imply the upstream physical memory
    and caller postconditions, including temporary writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64FullFrame X64Ownership AguaL AguaLTemps AguaLCompileContext
  AguaLCommandRegisters AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation AguaLPhysicalFrame
  AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost.
Import ListNotations X64Words X64 X64Frames X64FullFrame X64Ownership AguaLTemps AguaLCompileContext
  AguaLCommandRegisters AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation AguaLPhysicalFrame
  AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPhysicalPoolPost.
Lemma physical_memory_full_frame G m d u A B : LayoutOk G -> MemRel G m (dmem d) -> StackAddresses G B ->
  FullFrame A B d u -> Keeps d u -> MemRel G m (dmem u).
Proof.
  intros L M Stack F Keep; eapply physical_memory_frame with (d:=registerPart d u);
    [exact L|exact M|exact Stack|exact (full_memory_part F)|exact Keep].
Qed.
Theorem physical_pool_post G c m d u F first count : LayoutOk G -> MemRel G m (dmem d) -> FrameBounds G d F ->
  (localsCount c+first+count<=F)%nat ->
  FullFrame (fun r=>In r (pool c)) (tempRegion (regs d RSP) (localsCount c) first count) d u -> Keeps d u ->
  MemRel G m (dmem u) /\ SPost G F d u.
Proof.
  intros L M Bounds Fit Fm Keep.
  assert (SP : ~In RSP (pool c)) by (intro Q; exact (proj1 (@pool_no_reserved c RSP Q) eq_refl)).
  assert (BP : ~In RBP (pool c)) by (intro Q; exact (proj1 (proj2 (@pool_no_reserved c RBP Q)) eq_refl)).
  assert (Fuel : ~In R14 (pool c)) by (intro Q; exact (proj1 (proj2 (proj2 (@pool_no_reserved c R14 Q))) eq_refl)).
  assert (Table : ~In R15 (pool c)) by (intro Q; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Q))) eq_refl)).
  split.
  - eapply physical_memory_full_frame; [exact L|exact M| |exact Fm|exact Keep]; eapply temporary_stack_addresses; eauto.
  - constructor.
    + exact (full_regs Fm RSP SP).
    + exact (full_regs Fm RBP BP).
    + exact (full_regs Fm R15 Table).
    + rewrite (full_regs Fm R14 Fuel); lia.
    + eapply pres_of_frame; [exact Keep|exact Fm|]; apply temporary_writable; assumption.
Qed.
Print Assumptions physical_pool_post.
End AguaLPhysicalPoolPost.
