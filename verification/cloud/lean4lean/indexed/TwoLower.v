(** Count disjoint supports on the first three coordinates. All the
    lower bounds below separate the two possible answers to total
    collapse, with arbitrary natural query coordinates. *)
From Stdlib Require Import List Arith Lia Bool.
From Joint Require Import FlatList.
From Joint Require TwinMarker TwoSide TwoMixed.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma partition qs :
  length (filter TwinMarker.absent qs) +
  length (filter (TwoSide.chosen 1 2) qs) +
  length (filter (TwoSide.chosen 2 1) qs) +
  length (filter TwoMixed.mixed qs) = length qs.
Proof.
  induction qs as [|r qs ih];[reflexivity|].
  cbn [filter]. unfold TwinMarker.absent,TwoSide.chosen,TwoMixed.mixed in *.
  destruct (nth 0 r 0),(nth 1 r 0),(nth 2 r 0);
    cbn [Nat.ltb Nat.leb Nat.eqb andb orb length] in *;lia.
Qed.

Theorem lower D qs read : 6<=D -> works 1 2 D qs read -> 29<=length qs.
Proof.
  intros deep ok.
  pose proof (@TwinMarker.four D qs read deep ok).
  pose proof (@TwoSide.five 1 2 D qs read (or_introl (conj eq_refl eq_refl)) deep ok).
  pose proof (@TwoSide.five 2 1 D qs read (or_intror (conj eq_refl eq_refl)) deep ok).
  pose proof (@TwoMixed.fifteen D qs read deep ok).
  pose proof (partition qs). lia.
Qed.

Print Assumptions partition.
Print Assumptions lower.
