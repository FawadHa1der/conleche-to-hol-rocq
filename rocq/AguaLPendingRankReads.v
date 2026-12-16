(** The third word of each live PEND entry is the untruncated count
    before its declaration, exactly when the decoded views are the
    predicted ranks. No a priori bound on this count is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLPendingDecode
  AguaLPendingSourceOrder AguaLPendingSourceRank.
Import X64Words AguaL AguaLPendingDecode AguaLPendingSourceOrder AguaLPendingSourceRank.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingRankReads.
Local Opaque U decPend rank.

Definition ReadRanks m ds :=
  forall j i, nth_error (indices 0 ds) j = Some i ->
    exists v, nth_error (words m (tier0 137)) (3*j+2) = Some v /\
      U v = Z.of_nat (rank ds i).

Theorem iff_slots m ds queue :
  PendR m queue -> map pos queue = indices 0 ds ->
  (Forall (fun pc => vis pc = rank ds (pos pc)) queue <-> ReadRanks m ds).
Proof.
  intros [_ Decode _] Positions. rewrite Forall_forall. split.
  - intros All j i At. rewrite <- Positions, nth_error_map in At.
    destruct (nth_error queue j) as [pc|] eqn:Here; [|discriminate].
    cbn [option_map] in At. injection At as Eq. subst i.
    assert (Bound : j < List.length queue).
    { apply nth_error_Some. rewrite Here. discriminate. }
    pose proof (Decode j Bound) as Dec. rewrite (nth_error_nth _ _ defaultPending Here) in Dec.
    destruct (proj1 (decPend_spec _ _ _) Dec)
      as (g & x & v & _ & _ & Read & _ & _ & View).
    exists v. split; [exact Read|].
    rewrite <- (All pc (nth_error_In _ _ Here)), <- View.
    symmetry. apply Z2Nat.id. exact (proj1 (U_range v)).
  - intros Reads pc Member.
    destruct (@In_nth_error _ _ _ Member) as [j Here].
    assert (Bound : j < List.length queue).
    { apply nth_error_Some. rewrite Here. discriminate. }
    assert (At : nth_error (indices 0 ds) j = Some (pos pc)).
    { rewrite <- Positions, nth_error_map, Here. reflexivity. }
    pose proof (Decode j Bound) as Dec. rewrite (nth_error_nth _ _ defaultPending Here) in Dec.
    destruct (proj1 (decPend_spec _ _ _) Dec)
      as (g & x & v & _ & _ & Read & _ & _ & View).
    destruct (Reads _ _ At) as (w & Saved & Count).
    rewrite Read in Saved. injection Saved as Same. subst w.
    rewrite <- View, Count. apply Nat2Z.id.
Qed.

End AguaLPendingRankReads.
Print Assumptions AguaLPendingRankReads.iff_slots.
