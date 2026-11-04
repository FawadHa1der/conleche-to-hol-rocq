(** The frame/table base registers remain fixed within a compiled statement.
    This explicit postcondition transports physical separation invariants
    independently of the values stored in arrays or locals. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64Frames X64FullFrame AguaLCompilerLeaf AguaLHeapView AguaLCompileContext AguaLCommandRegisters AguaLAllocationFacts AguaLAssignmentCommand AguaLLocalUpdate AguaLStackState.
Import ListNotations X64 X64Frames X64FullFrame AguaLCompilerLeaf AguaLHeapView AguaLCompileContext AguaLCommandRegisters AguaLAllocationFacts AguaLAssignmentCommand AguaLLocalUpdate AguaLStackState.
Set Implicit Arguments.
Module AguaLStableBases.
Record StableBases d u : Prop := {
  stable_stack : regs u RSP=regs d RSP;
  stable_table : regs u R15=regs d R15
}.
Theorem pool_stable_bases c d u A : FullFrame (fun r=>In r (pool c)) A d u -> StableBases d u.
Proof.
  intro F; constructor; apply (full_regs F); intro Q.
  - exact (proj1 (@pool_no_reserved c RSP Q) eq_refl).
  - exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Q))) eq_refl).
Qed.
Theorem assignment_stable_bases c x e d u value : AllocationGood c -> AssignmentResult c x e d value u -> StableBases d u.
Proof.
  intros Good Update; constructor; apply (full_regs (local_update_frame Update)); intros [R|R].
  - exact (@assignment_stack_free c x R).
  - exact (@local_stack_free c x Good R).
  - exact (@assignment_table_free c x R).
  - exact (@local_table_free c x Good R).
Qed.
Lemma stable_descriptor d u off : StableBases d u -> descriptor u off=descriptor d off.
Proof. intro Bases; unfold descriptor,slot,addr; cbn [base index displacement]; rewrite (stable_table Bases); reflexivity. Qed.
Lemma stable_local_address d u off : StableBases d u -> addr u (slot RSP off)=addr d (slot RSP off).
Proof. intro Bases; unfold slot,addr; cbn [base index displacement]; rewrite (stable_stack Bases); reflexivity. Qed.
Print Assumptions pool_stable_bases.
End AguaLStableBases.
