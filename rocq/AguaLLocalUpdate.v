(** Composition rules for local assignment effects. Source expressions may
    change their scratch pool and spill region before updating the selected
    local; stack addressing is retained by the explicit RSP frame. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64Frames X64RegFrame X64FullFrame AguaLOperands AguaLCompilerLeaf
  AguaLCompileExpr AguaLGenObserve AguaLCompileContext AguaLLocalTarget.
Import ListNotations X64 X64Frames X64RegFrame X64FullFrame AguaLOperands AguaLCompilerLeaf
  AguaLCompileExpr AguaLGenObserve AguaLCompileContext AguaLLocalTarget.
Set Implicit Arguments.
Module AguaLLocalUpdate.
Record LocalUpdateResult A B c x d v t : Prop := {
  local_update_frame : FullFrame (regUnion A (localRegisters c x)) (union B (localRegion c x d)) d t;
  local_update_value : localValue c x t v
}.
Lemma localValue_regFrame A c x d t v : RegFrame A d t -> OperandFree A (RM (localRM c x)) ->
  localValue c x d v -> localValue c x t v.
Proof. unfold localValue; intros F Free Value; rewrite (operand_regFrame _ F Free); exact Value. Qed.
Lemma localRegion_fullFrame A B c x d t : FullFrame A B d t -> ~A RSP -> localRegion c x t=localRegion c x d.
Proof.
  intros F SP; unfold localRegion; destruct (lookupAlloc x (allocation c)); [reflexivity|].
  unfold localSlot,slot,addr; cbn [base index displacement]; rewrite (full_regs F RSP SP); reflexivity.
Qed.
Lemma local_store_update A B c x d v t : LocalStoreResult c x d v t -> LocalUpdateResult A B c x d v t.
Proof.
  intro Store; constructor; [|exact (local_store_value Store)].
  eapply full_weaken; [intros r R; right; exact R|intros q Q; right; exact Q|exact (local_store_frame Store)].
Qed.
Theorem local_after_fullFrame A B c x d mid t v : FullFrame A B d mid -> ~A RSP -> LocalStoreResult c x mid v t ->
  LocalUpdateResult A B c x d v t.
Proof.
  intros F SP Store; constructor; [|exact (local_store_value Store)].
  pose proof (local_store_frame Store) as SF; rewrite (localRegion_fullFrame c x F SP) in SF.
  exact (full_trans F SF).
Qed.
Theorem local_after_regFrame A c x d mid t v : RegFrame A d mid -> ~A RSP -> LocalStoreResult c x mid v t ->
  LocalUpdateResult A (fun _=>False) c x d v t.
Proof. intros F SP Store; eapply local_after_fullFrame; [apply full_from_register; exact F|exact SP|exact Store]. Qed.
End AguaLLocalUpdate.
