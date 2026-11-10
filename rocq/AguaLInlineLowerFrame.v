(** Assigning returned values below the callee's offset leaves every renamed
    callee expression unchanged, including repeated result variables. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaL AguaLInlineShift AguaLInlineState.
Import AguaL AguaLInlineShift AguaLInlineState.
Set Implicit Arguments.
Module AguaLInlineLowerFrame.
Lemma shifted_lower_set o s t x v : x<o -> Shifted o s t -> Shifted o s (setLoc t x v).
Proof.
  intros Bound [Heap Loc]; split; [exact Heap|]. intro y; cbn [setLoc locals].
  assert (Eq:Nat.eqb (y+o) x=false) by (apply Nat.eqb_neq; lia).
  rewrite Eq; apply Loc.
Qed.
Lemma shift_frame_lower_set o caller s t x v : x<o -> ShiftFrame o caller s t ->
  ShiftFrame o (setLoc caller x v) s (setLoc t x v).
Proof.
  intros Bound [Rel Frame]; split; [apply shifted_lower_set; assumption|].
  intros y Y; cbn [setLoc locals]; destruct (Nat.eqb y x); [reflexivity|apply Frame; exact Y].
Qed.
Print Assumptions shifted_lower_set.
End AguaLInlineLowerFrame.
