(** Updates preserve agreement in the caller's lower frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import AguaL AguaLInlineBounds.
Import ListNotations AguaL AguaLInlineBounds.
Set Implicit Arguments.
Module AguaLInlineLowerState.
Lemma below_set o s t x v : Below o s t -> Below o (setLoc s x v) (setLoc t x v).
Proof.
  intros [Heap Loc]; split; [exact Heap|]. intros y Bound; cbn [setLoc locals]; destruct (Nat.eqb y x); [reflexivity|apply Loc; exact Bound].
Qed.
Lemma below_heap o s t m : Below o s t -> Below o (setHeap s m) (setHeap t m).
Proof. intros [Heap Loc]; split; [reflexivity|exact Loc]. Qed.
Lemma below_sets o s t xs vs : Below o s t -> Below o (setLocs s xs vs) (setLocs t xs vs).
Proof. revert s t vs; induction xs; intros s t vs Rel; [exact Rel|cbn [setLocs]; apply IHxs,below_set; exact Rel]. Qed.
Lemma below_restore o s t m : Below o s t -> Below o (State m (locals s)) (State m (locals t)).
Proof. intros [Heap Loc]; split; [reflexivity|exact Loc]. Qed.
Print Assumptions below_sets.
End AguaLInlineLowerState.
