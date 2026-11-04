(** Scratch-pool command frames protect the caller and all nonwritable
    physical bytes. Array/local footprints are supplied by layout theorems. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64FullFrame X64Ownership AguaLCompileContext AguaLCommandRegisters
  AguaLProtectedMemory AguaLStatementPost AguaLStableBases AguaLReservedFrameRegisters AguaLSteadyRegisters.
Import ListNotations X64Words X64 X64Frames X64FullFrame X64Ownership AguaLCompileContext AguaLCommandRegisters
  AguaLProtectedMemory AguaLStatementPost AguaLStableBases AguaLReservedFrameRegisters AguaLSteadyRegisters.
Set Implicit Arguments.
Module AguaLPhysicalCommandPost.
Lemma pool_writable_spost G c F A d u : FullFrame (fun r=>In r (pool c)) A d u -> Keeps d u ->
  (forall q,A q -> WritableAddress G (frameTop d F) q) -> SPost G F d u.
Proof.
  intros Fm Keep Write; constructor.
  - apply (full_regs Fm); intro Q; exact (proj1 (@pool_no_reserved c RSP Q) eq_refl).
  - apply (full_regs Fm); intro Q; exact (proj1 (proj2 (@pool_no_reserved c RBP Q)) eq_refl).
  - apply (full_regs Fm); intro Q; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Q))) eq_refl).
  - rewrite (full_regs Fm R14); [lia|intro Q; exact (proj1 (proj2 (proj2 (@pool_no_reserved c R14 Q))) eq_refl)].
  - eapply pres_of_frame; eauto.
Qed.
Lemma steady_writable_spost G c F A B d u : ControlAllocation c -> Steady c d u -> FullFrame A B d u -> Keeps d u ->
  (forall q,B q -> WritableAddress G (frameTop d F) q) -> SPost G F d u.
Proof.
  intros Control Steady Fm Keep Write; constructor.
  - exact (stable_stack (steady_bases Steady)).
  - exact (stable_caller (steady_control Steady Control)).
  - exact (stable_table (steady_bases Steady)).
  - rewrite (stable_fuel (steady_control Steady Control)); lia.
  - eapply pres_of_frame; eauto.
Qed.
Print Assumptions pool_writable_spost.
Print Assumptions steady_writable_spost.
End AguaLPhysicalCommandPost.
