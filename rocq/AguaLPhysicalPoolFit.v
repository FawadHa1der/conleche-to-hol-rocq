(** Actual allocator scratch-pool frames imply the upstream physical memory
    and caller postconditions, including temporary writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64FullFrame X64Ownership AguaL AguaLTemps AguaLCompileContext
  AguaLCommandRegisters AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation AguaLPhysicalFrame
  AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost AguaLTemporaryFit AguaLPhysicalFrameFit AguaLPhysicalPoolPost.
Import ListNotations X64Words X64 X64Frames X64FullFrame X64Ownership AguaLTemps AguaLCompileContext
  AguaLCommandRegisters AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation AguaLPhysicalFrame
  AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost AguaLTemporaryFit AguaLPhysicalFrameFit AguaLPhysicalPoolPost.
Set Implicit Arguments.
Module AguaLPhysicalPoolFit.
Theorem fit_pool_post G c m d u F first count : LayoutOk G -> MemRel G m (dmem d) -> FrameBounds G d F ->
  TmpFit (localsCount c) F first count ->
  FullFrame (fun r=>In r (pool c)) (tempRegion (regs d RSP) (localsCount c) first count) d u -> Keeps d u ->
  MemRel G m (dmem u) /\ SPost G F d u.
Proof.
  intros L M Bounds Fit Fm Keep.
  assert (SP : ~In RSP (pool c)) by (intro Q; exact (proj1 (@pool_no_reserved c RSP Q) eq_refl)).
  assert (BP : ~In RBP (pool c)) by (intro Q; exact (proj1 (proj2 (@pool_no_reserved c RBP Q)) eq_refl)).
  assert (Fuel : ~In R14 (pool c)) by (intro Q; exact (proj1 (proj2 (proj2 (@pool_no_reserved c R14 Q))) eq_refl)).
  assert (Table : ~In R15 (pool c)) by (intro Q; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Q))) eq_refl)).
  split.
  - eapply physical_memory_full_frame; [exact L|exact M| |exact Fm|exact Keep]; eapply fit_temporary_stack; eauto.
  - constructor.
    + exact (full_regs Fm RSP SP).
    + exact (full_regs Fm RBP BP).
    + exact (full_regs Fm R15 Table).
    + rewrite (full_regs Fm R14 Fuel); lia.
    + eapply pres_of_frame; [exact Keep|exact Fm|]; apply fit_temporary_writable; assumption.
Qed.
Print Assumptions fit_pool_post.
End AguaLPhysicalPoolFit.
